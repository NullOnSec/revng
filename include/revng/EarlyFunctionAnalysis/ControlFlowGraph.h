#pragma once

//
// This file is distributed under the MIT License. See LICENSE.md for details.
//

#include "revng/EarlyFunctionAnalysis/BasicBlock.h"
#include "revng/Support/MetaAddress.h"
#include "revng/Support/MetaAddress/YAMLTraits.h"
#include "revng/Support/YAMLTraits.h"
#include "revng/TupleTree/TupleTree.h"

namespace llvm {
class BasicBlock;
}
class GeneratedCodeBasicInfo;

#include "revng/EarlyFunctionAnalysis/Generated/Early/ControlFlowGraph.h"

namespace model {
class VerifyHelper;
}

class efa::ControlFlowGraph : public efa::generated::ControlFlowGraph {
public:
  using generated::ControlFlowGraph::ControlFlowGraph;

public:
  const efa::BasicBlock *findBlock(GeneratedCodeBasicInfo &GCBI,
                                   llvm::BasicBlock *BB) const;

  void serialize(GeneratedCodeBasicInfo &GCBI) const;

public:
  bool verify(const model::Binary &Binary) const debug_function;
  bool verify(const model::Binary &Binary, bool Assert) const debug_function;
  bool verify(const model::Binary &Binary, model::VerifyHelper &VH) const;
  void dumpCFG(const model::Binary &Binary) const debug_function;

public:
  void simplify(const model::Binary &Binary);

  /// \brief Replace unresolved indirect successors with the targets recovered
  ///        by dynamic analysis and recorded in the model.
  ///
  /// For the owning function's `model::Function::ResolvedIndirectEdges`, this
  /// rewrites the indirect (invalid-destination) jump/call successors of the
  /// relevant block into concrete edges: a local `DirectBranch` when the target
  /// is a basic block of this function, or a tail `CallEdge` when the target is
  /// a known function entry. Targets that cannot yet be represented safely are
  /// left untouched. Idempotent and re-derivation-stable: it re-applies on every
  /// CFG rebuild.
  void applyResolvedIndirectEdges(const model::Binary &Binary);
};

#include "revng/EarlyFunctionAnalysis/Generated/Late/ControlFlowGraph.h"
