/-
A closed oriented manifold added to a bordism between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# A bordism between bordisms with a closed manifold added

The disjoint union of a bordism `W` from `S` to `T` and a compact oriented manifold `C` without
boundary is again a bordism from `S` to `T`, with the collars of `W`.  It has a point as soon as
`C` has one, whatever `W` is, and it is never connected when both have points; so it differs
from `W`.

## Main definitions

* `BordismB.TwoBordism.addClosed W C o`: the disjoint union of `W` and `C`, the latter with the
  orientation `o`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The disjoint union of a bordism `W` from `S` to `T` and a compact manifold `C` without
boundary, with an orientation `o`, a bordism from `S` to `T`: the four collars are those of `W`,
followed by the inclusion of `W`. -/
def addClosed (W : TwoBordism S T) (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) C]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C) : TwoBordism S T where
  carrier := W.carrier ⊕ C
  orientation := W.orientation.sum o
  sourceCollar p := Sum.inl (W.sourceCollar p)
  targetCollar p := Sum.inl (W.targetCollar p)
  inCollar p := Sum.inl (W.inCollar p)
  outCollar p := Sum.inl (W.outCollar p)
  isLocalDiffeomorph_sourceCollar p :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (W.isLocalDiffeomorph_sourceCollar p)
  injective_sourceCollar := Sum.inl_injective.comp W.injective_sourceCollar
  preserves_sourceCollar :=
    (Manifold.Orientation.preserves_inl_comp_iff W.orientation o _ W.sourceCollar).2
      W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar p :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (W.isLocalDiffeomorph_targetCollar p)
  injective_targetCollar := Sum.inl_injective.comp W.injective_targetCollar
  reverses_targetCollar := by
    have h := W.reverses_targetCollar
    unfold Manifold.Orientation.Reverses at *
    rw [Manifold.Orientation.neg_sum]
    exact (Manifold.Orientation.preserves_inl_comp_iff (-W.orientation) (-o) _
      W.targetCollar).2 h
  isLocalDiffeomorph_inCollar p :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (W.isLocalDiffeomorph_inCollar p)
  injective_inCollar := Sum.inl_injective.comp W.injective_inCollar
  isLocalDiffeomorph_outCollar p :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (W.isLocalDiffeomorph_outCollar p)
  injective_outCollar := Sum.inl_injective.comp W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, h⟩
    exact Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨p, rfl⟩
      ⟨q, Sum.inl_injective h⟩
  disjoint_range_inCollar_outCollar := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, h⟩
    exact Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar ⟨p, rfl⟩
      ⟨q, Sum.inl_injective h⟩
  exists_sourceCollar_inCollar :=
    let ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    ⟨ε, hε, fun s t x hs ht => congrArg Sum.inl (h s t x hs ht)⟩
  exists_sourceCollar_outCollar :=
    let ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    ⟨ε, hε, fun s t x hs ht => congrArg Sum.inl (h s t x hs ht)⟩
  exists_targetCollar_inCollar :=
    let ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    ⟨ε, hε, fun s t x hs ht => congrArg Sum.inl (h s t x hs ht)⟩
  exists_targetCollar_outCollar :=
    let ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    ⟨ε, hε, fun s t x hs ht => congrArg Sum.inl (h s t x hs ht)⟩
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, W.boundary_eq,
      ModelWithCorners.Boundaryless.boundary_eq_empty, Set.image_empty, Set.union_empty,
      Set.image_union, Set.image_union, Set.image_union, Set.image_image, Set.image_image,
      Set.image_image, Set.image_image]

end TwoBordism

end BordismB
