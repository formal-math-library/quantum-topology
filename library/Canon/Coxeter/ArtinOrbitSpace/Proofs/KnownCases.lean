import Canon.Coxeter.ArtinOrbitSpace.Proofs.Affine
import Canon.Coxeter.ArtinOrbitSpace.Proofs.FCType
import Canon.Coxeter.ArtinOrbitSpace.Proofs.TwoDimensional
import Canon.Lemmas.GarsideBaxter.SquareDomain.Basic

/-!
# Known cases of the `K(π, 1)` conjecture

The conjecture `CoxeterMatrix.isEilenbergMacLane_orbitSpace` forms the complement in the square
`I × I` of the interior `I` of the Tits cone, the theorems in `I × V*`. The two orbit spaces are
homotopy equivalent, so the theorems give cases of the conjecture.

## Main statement

* `GarsideBaxter.isEilenbergMacLane_orbitSpace_of_known`: the conjecture for FC type,
  two-dimensional type, irreducible affine type and at most three generators.
-/

open CoxeterMatrix

namespace GarsideBaxter

/-- A Coxeter matrix with at most three indices is of FC type or of two-dimensional type. -/
theorem isOfFCType_or_isTwoDimensional_of_card_le {B : Type*} [Finite B] (M : CoxeterMatrix B)
    (hB : Nat.card B ≤ 3) : M.IsOfFCType ∨ M.IsTwoDimensional := by
  refine or_iff_not_imp_right.2 fun h T _ => ?_
  simp only [CoxeterMatrix.IsTwoDimensional, not_forall, not_infinite_iff_finite] at h
  obtain ⟨S, hS, hfin⟩ := h
  obtain rfl : S = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by rw [Set.ncard_univ]; omega)
  exact Finite.of_injective _ (Subgroup.inclusion_injective
    (M.parabolicSubgroup_mono (Set.subset_univ T)))

/-- **Known cases of the `K(π, 1)` conjecture**
`CoxeterMatrix.isEilenbergMacLane_orbitSpace`: FC type (so finite groups), two-dimensional type,
irreducible affine type, and at most three generators.

Route: the theorems for these types, moved to the square by pushing imaginary parts along real
parts (`GarsideBaxter.isEilenbergMacLane_square`). -/
theorem isEilenbergMacLane_orbitSpace_of_known {B : Type*} [Finite B] (M : CoxeterMatrix B)
    (hM : M.IsOfFCType ∨ M.IsTwoDimensional ∨ M.IsIrreducibleAffine ∨ Nat.card B ≤ 3) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.squareArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.squareArrangementComplement) := by
  classical
  have := Fintype.ofFinite B
  refine isEilenbergMacLane_square M ?_
  rcases hM with h | h | h | h
  · exact M.isEilenbergMacLane_orbitSpace_of_isOfFCType_proved h
  · exact M.isEilenbergMacLane_orbitSpace_of_isTwoDimensional_proved h
  · exact M.isEilenbergMacLane_orbitSpace_of_isIrreducibleAffine_proved h
  · rcases isOfFCType_or_isTwoDimensional_of_card_le M h with h | h
    · exact M.isEilenbergMacLane_orbitSpace_of_isOfFCType_proved h
    · exact M.isEilenbergMacLane_orbitSpace_of_isTwoDimensional_proved h

end GarsideBaxter
