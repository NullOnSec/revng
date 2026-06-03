//
// This file is distributed under the MIT License. See LICENSE.md for details.
//

#include <cstddef>

#include "llvm/Object/COFF.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/MathExtras.h"

#include "revng/ABI/DefaultFunctionPrototype.h"
#include "revng/Model/Binary.h"
#include "revng/Model/IRHelpers.h"
#include "revng/Model/Importer/Binary/BinaryDescriptor.h"
#include "revng/Model/Importer/Binary/BinaryImporterHelper.h"
#include "revng/Model/Importer/Binary/Options.h"
#include "revng/Model/Importer/DebugInfo/PDBImporter.h"
#include "revng/Model/Pass/AllPasses.h"
#include "revng/Support/Debug.h"
#include "revng/Support/Error.h"
#include "revng/Support/MetaAddress.h"

#include "FindMissingTypes.h"
#include "Importers.h"

using namespace llvm;
using namespace llvm::object;

static Logger Log("pecoff-importer");

// Force using a specific PDB.
static llvm::cl::opt<std::string> UsePDB("use-pdb",
                                         llvm::cl::desc("Path to the PDB."),
                                         llvm::cl::cat(MainCategory));

using PELDDTree = std::map<std::string, std::vector<std::string>>;

class PECOFFImporter : public BinaryImporterHelper {
private:
  TupleTree<model::Binary> &Model;
  const COFFBinary &TheBinary;
  llvm::StringRef BinaryPath;
  MetaAddress ImageBase = MetaAddress::invalid();

public:
  PECOFFImporter(TupleTree<model::Binary> &Model,
                 const COFFBinary &TheBinary,
                 uint64_t BaseAddress) :
    BinaryImporterHelper(Model, BaseAddress, Log),
    Model(Model),
    TheBinary(TheBinary) {
    revng_log(Log, "Creating binary importer helper");
  }

  Error import(const ImporterOptions &Options);

private:
  Error parseSectionsHeaders();
  /// Parse static symbols from the file.
  void parseSymbols();

  /// Parse the PE export directory.
  ///
  /// Each exported symbol that resolves to local code becomes a (named)
  /// \c model::Function whose \c ExportedNames records the export name. Exports
  /// by ordinal only (no name) get a synthesized \c Ordinal_N name; forwarder
  /// exports (which alias a symbol in another DLL and carry no local code) and
  /// data exports (whose RVA is outside any executable segment) are skipped.
  void parseExportedSymbols();

  /// Parse the TLS directory's callback table.
  ///
  /// TLS callbacks run before the image entry point, so protectors frequently
  /// hide initialization (and anti-analysis) logic in them. Each callback in
  /// the null-terminated \c AddressOfCallBacks array is registered as a named
  /// \c model::Function so it becomes a root for CFG recovery.
  void parseTLSCallbacks();

  /// Recover function entry points from the x64 exception directory (.pdata).
  ///
  /// On x86-64 every function with unwind data has a \c RUNTIME_FUNCTION entry
  /// whose \c BeginAddress is the RVA of a code region start. This is a robust
  /// source of function entries on stripped binaries, where the symbol table
  /// is empty. Entries that don't fall in an executable segment are ignored.
  void parseExceptionFunctions();

  /// Register Control Flow Guard valid call targets from the load config.
  ///
  /// A CFG-enabled image carries a GuardCFFunctionTable enumerating every
  /// address that may be the target of a guarded indirect call. These are
  /// precisely the indirect targets static analysis struggles with, so each is
  /// registered as a function entry to seed control-flow recovery.
  void parseGuardCFTargets();

  /// Parse dynamic symbols from the file.
  void parseImportedSymbols();
  using ImportedSymbolRange = iterator_range<imported_symbol_iterator>;
  void recordImportedFunctions(StringRef LibraryName,
                               ImportedSymbolRange Range,
                               uint32_t ImportAddressTableEntry);
  /// Parse delay dynamic symbols from the file.
  void parseDelayImportedSymbols();

  using DelayDirectoryRef = const DelayImportDirectoryEntryRef;
  void recordDelayImportedFunctions(StringRef LibraryName,
                                    DelayDirectoryRef &I,
                                    ImportedSymbolRange Range);
};

Error PECOFFImporter::parseSectionsHeaders() {
  using namespace model;

  revng_assert(Model->Architecture() != Architecture::Invalid);

  uint64_t PointerSize = Architecture::getPointerSize(Model->Architecture());
  bool IsLittleEndian = Architecture::isLittleEndian(Model->Architecture());

  if ((PointerSize != 4 and PointerSize != 8) or not IsLittleEndian) {
    return revng::createError("Only 32/64-bit little endian COFF files are "
                              "supported");
  }

  const object::pe32_header *PE32Header = TheBinary.ObjectFile.getPE32Header();

  // Identify ImageBase
  uint64_t ImageBaseValue = 0;
  if (PE32Header) {
    ImageBaseValue = PE32Header->ImageBase;
  } else {
    const pe32plus_header *PE32PlusHeader = TheBinary.ObjectFile
                                              .getPE32PlusHeader();
    if (not PE32PlusHeader)
      return revng::createError("Invalid PE Header");

    // PE32+ Header
    ImageBaseValue = PE32PlusHeader->ImageBase;
  }

  // The PE specification requires ImageBase to be a multiple of 64 KiB. A
  // violation typically signals a malformed or tampered header; we still
  // import the image but record the anomaly.
  if (ImageBaseValue % 0x10000 != 0)
    revng_log(Log,
              "ImageBase " << ImageBaseValue
                           << " is not 64 KiB aligned (malformed header?)");

  ImageBase = fromGeneric(ImageBaseValue);

  // Read sections
  for (const SectionRef &SecRef : TheBinary.ObjectFile.sections()) {
    unsigned Id = TheBinary.ObjectFile.getSectionID(SecRef);
    Expected<const object::coff_section *> MaybeSection = TheBinary.ObjectFile
                                                            .getSection(Id);
    if (auto Error = MaybeSection.takeError()) {
      // TODO: emit a diagnostic message for the user.
      revng_log(Log, "Error in section with ID " << Id << ": " << Error);
      consumeError(std::move(Error));
      continue;
    }
    const object::coff_section *CoffRef = *MaybeSection;

    MetaAddress Start = ImageBase + u64(CoffRef->VirtualAddress);
    Segment Segment({ Start, u64(CoffRef->VirtualSize) });

    // TODO: do the following unconditionally once the old pipeline has been
    //       dropped.
    if (TheBinary.Reference.isValid())
      Segment.Binary() = TheBinary.Reference;
    Segment.StartOffset() = CoffRef->PointerToRawData;

    // VirtualSize might be larger than SizeOfRawData (extra data at the end of
    // the section) or vice-versa (data mapped in memory but not present in
    // memory, e.g., .bss)
    Segment.FileSize() = CoffRef->SizeOfRawData;

    // Since it is possible that the file size is greater than VirtualSize
    // because SizeOfRawData is rounded, but VirtualSize is not, we work it
    // around here by using maximum of these two values for the VirtSize.
    if (Segment.FileSize() > Segment.VirtualSize())
      Segment.VirtualSize() = Segment.FileSize();

    Segment.IsReadable() = CoffRef->Characteristics & COFF::IMAGE_SCN_MEM_READ;
    Segment.IsWriteable() = CoffRef->Characteristics
                            & COFF::IMAGE_SCN_MEM_WRITE;
    Segment.IsExecutable() = CoffRef->Characteristics
                             & COFF::IMAGE_SCN_MEM_EXECUTE;

    // TODO: replace the following with `populateSegmentTypeStruct`, when
    // symbol table and dynamic symbol table parsing is finalized
    auto &&[Struct, Type] = Model->makeStructDefinition(Segment.VirtualSize());
    Struct.CanContainCode() = Segment.IsExecutable();
    Segment.Type() = std::move(Type);

    Segment.verify(true);
    Model->Segments().insert(std::move(Segment));
  }

  processSegments();

  // Identify EntryPoint
  MetaAddress EntryPoint;
  if (PE32Header) {
    if (PE32Header->AddressOfEntryPoint != 0) {
      EntryPoint = toPC(ImageBase + u64(PE32Header->AddressOfEntryPoint));
    }
  } else {
    const pe32plus_header *PE32PlusHeader = TheBinary.ObjectFile
                                              .getPE32PlusHeader();
    revng_assert(PE32PlusHeader);

    // PE32+ Header
    if (PE32PlusHeader->AddressOfEntryPoint != 0) {
      EntryPoint = toPC(ImageBase + u64(PE32PlusHeader->AddressOfEntryPoint));
    }
  }

  if (EntryPoint.isValid())
    setEntryPoint(EntryPoint);

  return Error::success();
}

void PECOFFImporter::parseSymbols() {
  for (auto Sym : TheBinary.ObjectFile.symbols()) {
    COFFSymbolRef Symbol = TheBinary.ObjectFile.getCOFFSymbol(Sym);

    if (!Symbol.isFunctionDefinition())
      continue;

    Expected<StringRef> MaybeName = TheBinary.ObjectFile.getSymbolName(Symbol);
    if (auto Error = MaybeName.takeError()) {
      revng_log(Log, "Found static symbol without a name.");
      consumeError(std::move(Error));
      continue;
    }

    // A COFF symbol's Value is an offset *within its section*, not an RVA, so
    // the section's VirtualAddress must be added to obtain the image-relative
    // address (e.g. .text typically starts at RVA 0x1000). Omitting it shifts
    // every function name to the wrong address.
    Expected<const object::coff_section *>
      MaybeSection = TheBinary.ObjectFile.getSection(Symbol.getSectionNumber());
    if (auto Error = MaybeSection.takeError()) {
      revng_log(Log, "Found a function symbol without a valid section.");
      consumeError(std::move(Error));
      continue;
    }

    // Relocate the symbol.
    MetaAddress Address = toPC(ImageBase + u64((*MaybeSection)->VirtualAddress)
                              + Symbol.getValue());
    if (Model->Functions().contains(Address))
      continue;

    if (auto *Function = registerFunctionEntry(Address))
      Function->Name() = *MaybeName;
  }
}

void PECOFFImporter::parseExportedSymbols() {
  for (const ExportDirectoryEntryRef &Export :
       TheBinary.ObjectFile.export_directories()) {
    // An export must have an ordinal; the name is optional (export by ordinal).
    uint32_t Ordinal = 0;
    if (Error E = Export.getOrdinal(Ordinal)) {
      revng_log(Log, "Found an export without an ordinal: " << E);
      consumeError(std::move(E));
      continue;
    }

    StringRef Name;
    bool HasName = true;
    if (Error E = Export.getSymbolName(Name)) {
      // Not fatal: this is an export by ordinal only.
      consumeError(std::move(E));
      HasName = false;
    }

    // Forwarder exports (e.g., "NTDLL.RtlAllocateHeap") have no local code: the
    // export RVA points inside the export directory at a "DLL.symbol" string.
    // We don't model the alias here, so record nothing and move on.
    bool IsForwarder = false;
    if (Error E = Export.isForwarder(IsForwarder)) {
      consumeError(std::move(E));
    } else if (IsForwarder) {
      StringRef ForwardedTo;
      if (Error E = Export.getForwardTo(ForwardedTo)) {
        consumeError(std::move(E));
        revng_log(Log, "Skipping forwarder export with ordinal " << Ordinal);
      } else {
        revng_log(Log,
                  "Skipping forwarder export "
                    << (HasName ? Name : StringRef("<by-ordinal>")) << " -> "
                    << ForwardedTo);
      }
      continue;
    }

    uint32_t ExportRVA = 0;
    if (Error E = Export.getExportRVA(ExportRVA)) {
      revng_log(Log, "Found an export without an RVA: " << E);
      consumeError(std::move(E));
      continue;
    }

    // Exports by ordinal only get a stable synthesized name.
    std::string ExportName = (HasName and not Name.empty()) ?
                               Name.str() :
                               ("Ordinal_" + std::to_string(Ordinal));

    MetaAddress Address = toPC(ImageBase + u64(ExportRVA));

    // registerFunctionEntry rejects addresses outside an executable segment, so
    // data exports are naturally filtered out and reported below.
    if (auto *Function = registerFunctionEntry(Address)) {
      if (Function->Name().empty())
        Function->Name() = ExportName;
      Function->ExportedNames().insert(ExportName);
    } else {
      revng_log(Log,
                "Export " << ExportName << " at " << Address.toString()
                          << " is not in an executable segment, skipping "
                             "(data export?)");
    }
  }
}

void PECOFFImporter::parseTLSCallbacks() {
  // The TLS directory differs only in pointer width between PE32 and PE32+.
  uint64_t CallbacksVA = 0;
  if (const auto *TLS = TheBinary.ObjectFile.getTLSDirectory64())
    CallbacksVA = TLS->AddressOfCallBacks;
  else if (const auto *TLS = TheBinary.ObjectFile.getTLSDirectory32())
    CallbacksVA = TLS->AddressOfCallBacks;
  else
    return; // No TLS directory.

  if (CallbacksVA == 0)
    return; // TLS directory present but no callback table.

  // AddressOfCallBacks is an absolute VA; turn it into an RVA to read it.
  uint64_t ImageBaseRaw = TheBinary.ObjectFile.getImageBase();
  if (CallbacksVA <= ImageBaseRaw) {
    revng_log(Log, "TLS AddressOfCallBacks below ImageBase, skipping.");
    return;
  }

  uint64_t PointerSize = getPointerSize(Model->Architecture());
  uint32_t CallbacksRVA = CallbacksVA - ImageBaseRaw;

  // The table is a null-terminated array of callback VAs. Read one entry at a
  // time so getRvaAndSizeAsBytes bounds-checks each access against a section.
  for (uint32_t Index = 0;; ++Index) {
    ArrayRef<uint8_t> Bytes;
    uint32_t EntryRVA = CallbacksRVA + Index * PointerSize;
    if (Error E = TheBinary.ObjectFile.getRvaAndSizeAsBytes(EntryRVA,
                                                            PointerSize,
                                                            Bytes)) {
      revng_log(Log, "TLS callback table is not null-terminated: " << E);
      consumeError(std::move(E));
      break;
    }

    uint64_t CallbackVA = (PointerSize == 8) ?
                            support::endian::read64le(Bytes.data()) :
                            support::endian::read32le(Bytes.data());
    if (CallbackVA == 0)
      break; // Null terminator.

    MetaAddress Callback = toPC(fromGeneric(CallbackVA));
    if (auto *Function = registerFunctionEntry(Callback)) {
      if (Function->Name().empty())
        Function->Name() = "tls_callback_" + std::to_string(Index);
    }
  }
}

void PECOFFImporter::parseExceptionFunctions() {
  // The RUNTIME_FUNCTION layout parsed here (BeginAddress, EndAddress,
  // UnwindInfoAddress) is x86-64 specific; other architectures use a different
  // .pdata format or none at all.
  if (Model->Architecture() != model::Architecture::x86_64)
    return;

  const data_directory *ExceptionTable = TheBinary.ObjectFile
                                           .getDataDirectory(COFF::EXCEPTION_TABLE);
  if (ExceptionTable == nullptr or ExceptionTable->Size == 0)
    return;

  // Each RUNTIME_FUNCTION is three little-endian uint32 RVAs (12 bytes).
  constexpr uint32_t EntrySize = 12;
  uint32_t Count = ExceptionTable->Size / EntrySize;

  ArrayRef<uint8_t> Bytes;
  if (Error E = TheBinary.ObjectFile
                  .getRvaAndSizeAsBytes(ExceptionTable->RelativeVirtualAddress,
                                        Count * EntrySize,
                                        Bytes)) {
    revng_log(Log, "Could not read the .pdata exception table: " << E);
    consumeError(std::move(E));
    return;
  }

  for (uint32_t I = 0; I < Count; ++I) {
    // BeginAddress is the first field of the entry. Note that a function split
    // into fragments has one entry per fragment, so some entries point at a
    // continuation rather than the function start; revng's analysis reconciles
    // these later, so registering them as candidate entries is safe.
    uint32_t BeginRVA = support::endian::read32le(Bytes.data() + I * EntrySize);
    if (BeginRVA == 0)
      continue;

    registerFunctionEntry(toPC(ImageBase + u64(BeginRVA)));
  }
}

void PECOFFImporter::parseGuardCFTargets() {
  uint64_t TableVA = 0;
  uint64_t Count = 0;
  uint32_t GuardFlags = 0;

  // getLoadConfig{32,64} assert on the image bitness, so pick by PE class. The
  // Size field tells us how much of the (versioned) structure is present; the
  // guard fields only exist in load configs large enough to include them.
  if (TheBinary.ObjectFile.getPE32PlusHeader() != nullptr) {
    const auto *LC = TheBinary.ObjectFile.getLoadConfig64();
    if (LC == nullptr
        or LC->Size <= offsetof(object::coff_load_configuration64, GuardFlags))
      return;
    TableVA = LC->GuardCFFunctionTable;
    Count = LC->GuardCFFunctionCount;
    GuardFlags = LC->GuardFlags;
  } else {
    const auto *LC = TheBinary.ObjectFile.getLoadConfig32();
    if (LC == nullptr
        or LC->Size <= offsetof(object::coff_load_configuration32, GuardFlags))
      return;
    TableVA = LC->GuardCFFunctionTable;
    Count = LC->GuardCFFunctionCount;
    GuardFlags = LC->GuardFlags;
  }

  if (TableVA == 0 or Count == 0)
    return;

  // Each entry is a 4-byte RVA optionally followed by Stride metadata bytes;
  // the stride is encoded in the high nibble of GuardFlags.
  auto SizeMask = static_cast<uint32_t>(
    COFF::GuardFlags::CF_FUNCTION_TABLE_SIZE_MASK);
  uint32_t Stride = (GuardFlags & SizeMask) >> 28;
  uint64_t EntrySize = sizeof(uint32_t) + uint64_t(Stride);
  uint64_t TotalSize = Count * EntrySize;
  if (TotalSize > UINT32_MAX) {
    revng_log(Log, "Guard CF function table is implausibly large, skipping.");
    return;
  }

  // GuardCFFunctionTable is an absolute VA; turn it into an RVA to read it.
  uint64_t ImageBaseRaw = TheBinary.ObjectFile.getImageBase();
  if (TableVA <= ImageBaseRaw) {
    revng_log(Log, "Guard CF function table below ImageBase, skipping.");
    return;
  }
  uint32_t TableRVA = TableVA - ImageBaseRaw;

  ArrayRef<uint8_t> Bytes;
  if (Error E = TheBinary.ObjectFile.getRvaAndSizeAsBytes(TableRVA,
                                                          TotalSize,
                                                          Bytes)) {
    revng_log(Log, "Could not read the Guard CF function table: " << E);
    consumeError(std::move(E));
    return;
  }

  for (uint64_t I = 0; I < Count; ++I) {
    uint32_t TargetRVA = support::endian::read32le(Bytes.data() + I * EntrySize);
    registerFunctionEntry(toPC(ImageBase + u64(TargetRVA)));
  }
}

void PECOFFImporter::recordImportedFunctions(StringRef LibraryName,
                                             ImportedSymbolRange Range,
                                             uint32_t ImportAddressTableEntry) {
  uint64_t PointerSize = getPointerSize(Model->Architecture());

  // Index of the entry within the import address table. It must advance once
  // per table slot, including for entries we skip, otherwise the relocation
  // addresses computed for later imports would be off by the number skipped.
  uint32_t Index = 0;
  for (const ImportedSymbolRef &I : Range) {
    uint32_t SlotIndex = Index++;

    StringRef Sym;
    if (Error E = I.getSymbolName(Sym)) {
      revng_log(Log, "Found an imported symbol without a name.");
      consumeError(std::move(E));
      continue;
    }

    uint16_t Ordinal;
    if (Error E = I.getOrdinal(Ordinal)) {
      revng_log(Log, "Found an imported symbol without an ordinal.");
      consumeError(std::move(E));
      continue;
    }

    // An empty name means the function is imported by ordinal only. Synthesize
    // a name that is unique per (library, ordinal) so the import is recorded
    // rather than dropped.
    std::string SymbolName = Sym.empty() ?
                               (LibraryName.str() + "_Ordinal_"
                                + std::to_string(Ordinal)) :
                               Sym.str();

    if (Model->ImportedDynamicFunctions().contains(SymbolName))
      continue;

    // NOTE: This address will occur in the .text section as a target of a jump.
    // Once we have the address of the entry within .idata, we can access
    // the information about symbol.
    MetaAddress AddressOfImportEntry = ImageBase + u64(ImportAddressTableEntry)
                                       + u64(SlotIndex * PointerSize);

    // Lets make a Relocation.
    using namespace model::RelocationType;
    auto RelocationType = formCOFFRelocation(Model->Architecture());
    model::Relocation NewRelocation(AddressOfImportEntry, RelocationType);

    auto It = Model->ImportedDynamicFunctions().insert(SymbolName).first;
    revng_assert(NewRelocation.verify(true));
    It->Relocations().insert(NewRelocation);
  }
}

void PECOFFImporter::parseImportedSymbols() {
  for (const ImportDirectoryEntryRef &I :
       TheBinary.ObjectFile.import_directories()) {
    StringRef Name;
    if (Error E = I.getName(Name)) {
      revng_log(Log, "Found an imported library without a name.");
      continue;
    }

    // Let's find symbols of the dll associated with Name.

    // In PE/COFF you can have two tables for imported functions: the
    // ImportLookupTable (aka ILT) and the ImportAddressTable (aka IAT). On disk
    // they are supposed to be the same. At run-time the IAT will be patched
    // with the actual addresses.
    //
    // Exception: the IAT might be "bound", i.e., pre-filled. The loader checks
    // at run-time if the bound IAT is valid via a timestamp. If it isn't uses
    // the ILT. One could debate which one is more reliable, we choose to first
    // use the ILT, if absent, we use the IAT.

    uint32_t ImportLookupTableEntry = 0;
    bool HasImportLookupTableEntry = true;
    if (Error E = I.getImportLookupTableRVA(ImportLookupTableEntry)) {
      revng_log(Log, "No ImportLookupTableRVA found for an import");
      HasImportLookupTableEntry = false;
    }

    uint32_t ImportAddressTableEntry;
    if (Error E = I.getImportAddressTableRVA(ImportAddressTableEntry)) {
      revng_log(Log, "No ImportAddressTableRVA found for an import");
      continue;
    }

    if (not Model->ImportedLibraries().insert(Name.str()).second) {
      revng_log(Log, "Library " << Name.str() << " already imported, skipping");
      continue;
    }

    // The import lookup table can be missing with certain older linkers, so
    // fall back to the import address table in that case.
    if (HasImportLookupTableEntry) {
      recordImportedFunctions(Name,
                              I.lookup_table_symbols(),
                              ImportAddressTableEntry);
    } else {
      recordImportedFunctions(Name,
                              I.imported_symbols(),
                              ImportAddressTableEntry);
    }
  }
}

void PECOFFImporter::recordDelayImportedFunctions(StringRef LibraryName,
                                                  DelayDirectoryRef &I,
                                                  ImportedSymbolRange Range) {
  // Index of entries within import table.
  uint32_t Index = 0;
  for (const ImportedSymbolRef &S : Range) {
    StringRef Sym;
    if (Error E = S.getSymbolName(Sym)) {
      revng_log(Log, "Found a delay imported symbol without a name.");
      consumeError(std::move(E));
      continue;
    }

    uint16_t Ordinal;
    if (Error E = S.getOrdinal(Ordinal)) {
      revng_log(Log, "Found a delay imported symbol without an ordinal.");
      consumeError(std::move(E));
      continue;
    }

    uint64_t Addr;
    if (Error E = I.getImportAddress(Index++, Addr)) {
      revng_log(Log, "Found a delay imported symbol without an address.");
      consumeError(std::move(E));
      continue;
    }

    // An empty name means the function is imported by ordinal only. Synthesize
    // a name that is unique per (library, ordinal) so the import is recorded
    // rather than dropped.
    std::string SymbolName = Sym.empty() ?
                               (LibraryName.str() + "_Ordinal_"
                                + std::to_string(Ordinal)) :
                               Sym.str();

    if (Model->ImportedDynamicFunctions().contains(SymbolName))
      continue;

    MetaAddress AddressOfDelayImportEntry = ImageBase + u64(Addr);

    // Lets make Relocation.
    using namespace model::RelocationType;
    auto RelocationType = formCOFFRelocation(Model->Architecture());
    model::Relocation NewRelocation(AddressOfDelayImportEntry, RelocationType);
    auto NewIt = Model->ImportedDynamicFunctions().insert(SymbolName).first;
    revng_assert(NewRelocation.verify(true));
    NewIt->Relocations().insert(NewRelocation);
  }
}

void PECOFFImporter::parseDelayImportedSymbols() {
  for (DelayDirectoryRef &I : TheBinary.ObjectFile.delay_import_directories()) {
    StringRef Name;
    if (Error E = I.getName(Name)) {
      revng_log(Log, "No name of a delay imported dll.");
      continue;
    }

    const delay_import_directory_table_entry *Table;
    if (Error E = I.getDelayImportTable(Table)) {
      revng_log(Log, "No delay import table found for a dll.");
      continue;
    }

    if (not Model->ImportedLibraries().insert(Name.str()).second)
      continue;

    recordDelayImportedFunctions(Name, I, I.imported_symbols());
  }
}

Error PECOFFImporter::import(const ImporterOptions &Options) {
  if (Error E = parseSectionsHeaders())
    return E;

  // Parse the symbol table.
  parseSymbols();

  // Parse the export directory (functions this image makes available).
  parseExportedSymbols();

  // Parse TLS callbacks (code that runs before the entry point).
  parseTLSCallbacks();

  // Recover function entries from the x64 exception directory (.pdata).
  parseExceptionFunctions();

  // Register Control Flow Guard valid indirect-call targets.
  parseGuardCFTargets();

  // Parse dynamic symbol table.
  parseImportedSymbols();

  // Parse delay dynamic symbol table (similar to ELF's symbols used for lazy
  // linking).
  parseDelayImportedSymbols();

  // Set default ABI
  if (Model->DefaultABI() == model::ABI::Invalid) {
    revng_assert(Model->Architecture() != model::Architecture::Invalid);
    if (auto ABI = model::ABI::getDefaultForPECOFF(Model->Architecture())) {
      Model->DefaultABI() = ABI.value();
    } else {
      auto ArchName = model::Architecture::getName(Model->Architecture()).str();
      return revng::createError("Unsupported architecture for PECOFF: "
                                + ArchName);
    }
  }

  // Create a default prototype.
  Model->DefaultPrototype() = abi::registerDefaultFunctionPrototype(*Model);

  if (Options.DebugInfo != DebugInfoLevel::No) {
    revng_log(Log, "Importing PDB");
    LoggerIndent Indent(Log);

    // Consider the --use-pdb argument
    if (not UsePDB.empty()) {
      auto ImportLogger = importLogger(TheBinary.canonicalPath());
      PDBImporter PDBI(Model, ImageBase, std::nullopt);
      PDBI.importPDB(UsePDB, Options);
    }

    // Identify dependencies
    std::optional<LDDTree>
      MaybeDependencies = identifyDependencies(TheBinary.ObjectFile,
                                               TheBinary.canonicalPath());

    if (MaybeDependencies.has_value()) {
      // Import debug info
      {
        auto ImportLogger = importLogger(TheBinary.canonicalPath());
        PDBImporter PDBI(Model, ImageBase, std::nullopt);
        revng_assert(MaybeDependencies->Root != nullptr);
        PDBI.import(MaybeDependencies->Root, TheBinary, Options);
      }

      // Now we try to find missing types in the dependencies
      findMissingTypes<COFFBinary, PDBImporter>(*MaybeDependencies,
                                                Options,
                                                Logger,
                                                Model);
    } else {
      revng_log(Log, "Couldn't find an appropriate rootfs");
    }
  }

  model::flattenPrimitiveTypedefs(Model);
  model::deduplicateCollidingNames(Model);
  return Error::success();
}

Error importPECOFF(TupleTree<model::Binary> &Model,
                   const COFFBinary &TheBinary,
                   const ImporterOptions &Options) {
  PECOFFImporter Importer(Model, TheBinary, Options.BaseAddress);
  return Importer.import(Options);
}
