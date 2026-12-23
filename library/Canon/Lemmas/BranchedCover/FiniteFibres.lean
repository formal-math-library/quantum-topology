/-
Branched coverings of the 3-sphere by maps with finite fibres.
-/
import Canon.Lemmas.BranchedCover.ComponentBasis
import Canon.Topology.Knot.BranchedCover.Basic

/-!
# Branched coverings of the 3-sphere with finite fibres

A continuous map with finite fibres from a compact, locally connected Hausdorff space onto the
3-sphere is a branched covering over a link if it is a covering off the link and the points over the
link have small neighbourhoods that stay connected when the preimage of the link is removed.

## Main results

* `BranchedCover.isClassicalLink_empty`: the empty set is the link without components.
* `BranchedCover.isBranchedCoveringOverLink_of_finite`: the criterion for branched coverings.
-/

open Set Topology Metric

namespace BranchedCover

/-- The empty set is the link without components. -/
theorem isClassicalLink_empty :
    IsClassicalLink (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨0, { toFun := fun i => i.elim0
        contMDiff' := fun i => i.elim0
        periodic' := fun i => i.elim0
        mfderiv_ne_zero' := fun i => i.elim0
        injective' := fun i => i.elim0 }, iUnion_of_empty _⟩

/-- A continuous map with finite fibres from a compact, locally connected Hausdorff space onto the
3-sphere is a branched covering over the link `L` if it is a covering off `L` and the points over
`L` have arbitrarily small open neighbourhoods that are connected, and not empty, off the preimage
of `L`. -/
theorem isBranchedCoveringOverLink_of_finite {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [LocallyConnectedSpace M] {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hL : IsClassicalLink L)
    (hp : Continuous p) (hs : Function.Surjective p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    (hcov : IsCoveringMapOn p Lᶜ)
    (hb : ∀ x ∈ p ⁻¹' L,
      (𝓝 x).HasBasis (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ p ⁻¹' Lᶜ)) id) :
    IsBranchedCoveringOverLink L p := by
  have hd := dense_preimage_compl hb
  have hspread := fun x => hasBasis_connectedComponentIn_preimage hp hp.isClosedMap x (hfin (p x))
  constructor <;> assumption

end BranchedCover
