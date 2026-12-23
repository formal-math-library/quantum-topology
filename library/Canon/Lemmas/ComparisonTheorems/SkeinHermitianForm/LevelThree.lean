/-
The SO(3) invariant at p = 3.
-/
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Lemmas.QuantumRep.SixthRoot
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.WRT.SkeinHermitianForm.SurgeryValue

/-!
# The `SO(3)` invariant at `p = 3`

At a primitive sixth root of unity all framed links have the Kauffman bracket `1`, the only colour
is `e_0 = 1`, and the global dimensions are `1` and `-1`.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.isGlobalDimension_three_iff`: the global dimensions.
* `ComparisonTheorems.SkeinHermitianForm.surgeryNumber_three`: the number of a diagram.
-/

open scoped Manifold ContDiff
open WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {A : ℂˣ} {D : ℂ}

/-- At a primitive sixth root of unity the squares are `A² = A - 1`. -/
theorem sq_eq_sub_one (hA : IsPrimitiveRoot A (2 * 3)) : (A : ℂ) ^ 2 = A - 1 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA
  have h3 : (A : ℂ) ^ 3 = -1 :=
    (hA'.pow (by norm_num) (show 2 * 3 = 3 * 2 by norm_num)).eq_neg_one_of_two_right
  have h1 : (A : ℂ) + 1 ≠ 0 := fun h => by
    refine hA'.pow_ne_one_of_pos_of_lt (show (2 : ℕ) ≠ 0 by norm_num) (by norm_num) ?_
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  exact mul_left_cancel₀ h1 (by linear_combination h3)

/-- At `p = 3` the global dimensions are `1` and `-1`. -/
theorem isGlobalDimension_three_iff (hA : IsPrimitiveRoot A (2 * 3)) :
    IsGlobalDimension 3 A D ↔ D = 1 ∨ D = -1 := by
  have hA2 := sq_eq_sub_one hA
  have hi : ((A⁻¹ : ℂˣ) : ℂ) = 1 - A := by
    rw [Units.val_inv_eq_inv_val, QuantumRep.inv_eq_one_sub_of_sq_eq_sub_one hA2]
  have h3 : -((3 : ℕ) : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1 := by
    rw [hi, show ((A : ℂ) ^ 2 - (1 - (A : ℂ)) ^ 2) ^ 2 = -3 by linear_combination 4 * hA2]
    norm_num
  rw [IsGlobalDimension, h3, sq_eq_one_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨by decide, le_rfl, hA, h⟩⟩

/-- At `p = 3` every diagram has, for the global dimension `1`, the number `1`. -/
theorem surgeryNumber_three (hA : IsPrimitiveRoot A (2 * 3)) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) : surgeryNumber 3 A 1 P o f c = 1 := by
  have hA2 := sq_eq_sub_one hA
  have h3 := Skein.SkeinModule.pow_three_eq_neg_one_of_sq_eq_sub_one hA2
  have htw : twistFactor A 1 = 1 := Units.ext (by simp [twistFactor, h3])
  rw [surgeryNumber, LinkPoly.multiBracketAt_eq_prod_eval_one A
    (Skein.SkeinModule.add_inv_eq_one_of_sq_eq_sub_one A hA2), Finset.prod_eq_one fun a _ => ?_]
  · simp [colouredStabilizer, twistedColor_levelColours_three]
  · split <;> simp [twistedColor_levelColours_three, htw]

end ComparisonTheorems.SkeinHermitianForm
