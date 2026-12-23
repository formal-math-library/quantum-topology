/-
The disjoint union of two polarised manifolds.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# Disjoint unions of polarised manifolds

The disjoint union of two polarised manifolds has the disjoint union of their boundaries as
boundary, polarised by the union of the two parts.

## Main definition

* `BVBFV.PolarisedManifold.disjointUnion`: the disjoint union.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The **disjoint union** `P₁ ⊔ P₂` of two polarised manifolds: the disjoint union of the two
manifolds with both orientations, with that of the two boundaries as boundary; a boundary point is
in the `A`-representation if it is in its own manifold.

See more: cmr-perturbative-quantum-gauge p.14
See more: standard textbooks -/
def PolarisedManifold.disjointUnion (P₁ P₂ : PolarisedManifold n) : PolarisedManifold n where
  M := P₁.M ⊕ P₂.M
  orientation := P₁.orientation.sum P₂.orientation
  N := P₁.N ⊕ P₂.N
  boundaryOrientation := P₁.boundaryOrientation.sum P₂.boundaryOrientation
  incl := Sum.map P₁.incl P₂.incl
  smooth_incl := P₁.smooth_incl.sumMap P₂.smooth_incl
  isBoundary := P₁.isBoundary.sumMap P₂.isBoundary
  aPart := Sum.inl '' P₁.aPart ∪ Sum.inr '' P₂.aPart
  isClopen_aPart := IsClopen.union
    ⟨Topology.IsClosedEmbedding.inl.isClosedMap _ P₁.isClopen_aPart.1,
      isOpenMap_inl _ P₁.isClopen_aPart.2⟩
    ⟨Topology.IsClosedEmbedding.inr.isClosedMap _ P₂.isClopen_aPart.1,
      isOpenMap_inr _ P₂.isClopen_aPart.2⟩

end BVBFV
