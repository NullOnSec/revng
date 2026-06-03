#pragma once

//
// This file is distributed under the MIT License. See LICENSE.md for details.
//

#include "revng/Model/ResolvedEdgeKind.h"
#include "revng/Support/MetaAddress.h"
#include "revng/Support/MetaAddress/YAMLTraits.h"

#include "revng/Model/Generated/Early/ResolvedIndirectEdge.h"

class model::ResolvedIndirectEdge
  : public model::generated::ResolvedIndirectEdge {
public:
  using generated::ResolvedIndirectEdge::ResolvedIndirectEdge;
};

#include "revng/Model/Generated/Late/ResolvedIndirectEdge.h"
