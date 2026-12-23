/-
The exponent of the pairing of two states in coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Frames
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ExponentForm

/-!
# The exponent of the pairing of two states in coordinates

The exponent of the pairing along a seam of the states of two pieces is a bilinear form in their
residual coordinates.  Fields of one piece are coupled by the free action of this piece, and the
`A`-fields of the first piece are coupled to the `B`-fields of the second by the integral over the
seam.

## Main definitions

* `FieldTheoryResults.BVBFV.seamForm`: the bilinear form.

## Main results

* `FieldTheoryResults.BVBFV.isExponentForm_seamForm`: it is the form of the exponent.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M) (ι : Type)
  [Fintype ι] [DecidableEq ι] (W₂ : ResidualSpace M₂) (W₁ : ResidualSpace M₁)

/-- The exponent of the pairing of two states at two residual coordinates. -/
def seamCoefficient : Bool × ι × (W₂.Res ⊕ W₁.Res) → Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ
  | (a, i, Sum.inl r), (b, j, Sum.inl s) => W₂.actionCoefficient (a, i, r) (b, j, s)
  | (a, i, Sum.inr r), (b, j, Sum.inr s) => W₁.actionCoefficient (a, i, r) (b, j, s)
  | (a, i, Sum.inl r), (b, j, Sum.inr s) => crossCoefficient G W₂ W₁ (a, i, r) (b, j, s)
  | (a, i, Sum.inr r), (b, j, Sum.inl s) =>
      koszulSign ℝ (coordinateDegree W₁.deg (a, i, r)) (coordinateDegree W₂.deg (b, j, s)) *
        crossCoefficient G W₂ W₁ (b, j, s) (a, i, r)

/-- The exponent of the pairing of two states as a bilinear form. -/
def seamForm : LinearMap.BilinForm ℝ (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) := by
  classical exact Matrix.toBilin' (Matrix.of (seamCoefficient G ι W₂ W₁))

variable {G ι W₂ W₁}

theorem seamForm_apply (v w : Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) :
    seamForm G ι W₂ W₁ v w = ∑ x, ∑ y, v x * seamCoefficient G ι W₂ W₁ x y * w y := by
  classical exact Matrix.toBilin'_apply _ v w

omit [Fintype ι] in
/-- The exponent at two residual coordinates. -/
theorem seamExponent_pair (x y : Bool × ι × (W₂.Res ⊕ W₁.Res)) :
    seamExponent G ι W₂ W₁ [⟨Sum.inl x, (1 : ℝ)⟩, ⟨Sum.inl y, (1 : ℝ)⟩] =
      actionCoeff (seamCoefficient G ι W₂ W₁ x y) := by
  have h₂ : ∀ a i r, (variableOnFirst G W₂.deg W₁.deg ι).apply
      ⟨Sum.inl (a, i, Sum.inl r), (1 : ℝ)⟩ = [⟨Sum.inl (a, i, r), (1 : ℝ)⟩] := fun _ _ _ => rfl
  have h₂' : ∀ a i r, (variableOnFirst G W₂.deg W₁.deg ι).apply
      ⟨Sum.inl (a, i, Sum.inr r), (1 : ℝ)⟩ = [] := fun _ _ _ => rfl
  have h₁ : ∀ a i r, (variableOnSecond G W₂.deg W₁.deg ι).apply
      ⟨Sum.inl (a, i, Sum.inr r), (1 : ℝ)⟩ = [⟨Sum.inl (a, i, r), (1 : ℝ)⟩] := fun _ _ _ => rfl
  have h₁' : ∀ a i r, (variableOnSecond G W₂.deg W₁.deg ι).apply
      ⟨Sum.inl (a, i, Sum.inl r), (1 : ℝ)⟩ = [] := fun _ _ _ => rfl
  obtain ⟨a, i, r | r⟩ := x <;> obtain ⟨b, j, s | s⟩ := y <;>
    simp only [seamExponent, Pi.add_apply, comap_pair, pairSum_cons, pairSum_nil, h₂, h₂', h₁, h₁',
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  · refine (add_zero _).trans ((residualAction_pair W₂ _ _ 1 1).trans ?_)
    rw [one_mul, one_mul, seamCoefficient]
  · refine (congrArg₂ (· * ·) (koszulSign_zero_right ..) (actionCoeff_apply _).symm).trans ?_
    rw [one_mul, one_mul, one_mul, seamCoefficient]
  · rw [seamCoefficient, koszulSign_smul_actionCoeff]
    refine congrArg₂ (· * ·) (congrArg _ (add_zero _)) ((actionCoeff_apply _).symm.trans ?_)
    rw [one_mul, one_mul]
  · refine (congrArg (_ + ·) ((congrArg _ (mul_zero _)).trans (mul_zero _))).trans
      ((add_zero _).trans ((residualAction_pair W₁ _ _ 1 1).trans ?_))
    rw [one_mul, one_mul, seamCoefficient]

/-- **The form of the exponent of the pairing of two states.** -/
theorem isExponentForm_seamForm : IsExponentForm (seamExponent G ι W₂ W₁) (seamForm G ι W₂ W₁) := by
  intro v w
  rw [residualDerivative_residualDerivative, seamForm_apply, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [seamExponent_pair, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul]
  exact congrArg _ (by ring)

/-- Vectors without coupled coordinates are not coupled. -/
theorem seamForm_eq_zero {v w : Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ}
    (h : ∀ x y, v x ≠ 0 → w y ≠ 0 → seamCoefficient G ι W₂ W₁ x y = 0) :
    seamForm G ι W₂ W₁ v w = 0 := by
  rw [seamForm_apply]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : v x = 0
  · rw [hx, zero_mul, zero_mul]
  by_cases hy : w y = 0
  · rw [hy, mul_zero]
  rw [h x y hx hy, mul_zero, zero_mul]

/-- **Fields of the first piece are coupled by its free action.** -/
theorem seamForm_extendVector_refl (v w : Bool × ι × W₂.Res → ℝ) :
    seamForm G ι W₂ W₁ (extendVector (.refl _) v) (extendVector (.refl _) w) =
      actionValue W₂ v w := by
  rw [seamForm_apply, ← (splitCoordinates (Equiv.refl _) ι).sum_comp, Fintype.sum_sum_type]
  simp only [extendVector_inr, zero_mul, Finset.sum_const_zero, add_zero, extendVector_inl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (splitCoordinates (Equiv.refl _) ι).sum_comp, Fintype.sum_sum_type]
  simp only [extendVector_inr, mul_zero, Finset.sum_const_zero, add_zero, extendVector_inl]
  exact Finset.sum_congr rfl fun y _ => mul_right_comm _ _ _

/-- **Fields of the second piece are coupled by its free action.** -/
theorem seamForm_extendVector_sumComm (v w : Bool × ι × W₁.Res → ℝ) :
    seamForm G ι W₂ W₁ (extendVector (.sumComm _ _) v) (extendVector (.sumComm _ _) w) =
      actionValue W₁ v w := by
  rw [seamForm_apply, ← (splitCoordinates (Equiv.sumComm _ _) ι).sum_comp, Fintype.sum_sum_type]
  simp only [extendVector_inr, zero_mul, Finset.sum_const_zero, add_zero, extendVector_inl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (splitCoordinates (Equiv.sumComm _ _) ι).sum_comp, Fintype.sum_sum_type]
  simp only [extendVector_inr, mul_zero, Finset.sum_const_zero, add_zero, extendVector_inl]
  exact Finset.sum_congr rfl fun y _ => mul_right_comm _ _ _

end FieldTheoryResults.BVBFV
