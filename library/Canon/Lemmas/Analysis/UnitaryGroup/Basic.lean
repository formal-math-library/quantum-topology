import Canon.Analysis.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Strongly continuous one-parameter unitary groups

Elementary properties of a strongly continuous one-parameter group of isometries of a complex
Hilbert space, and of vectors smeared along it.

## Main results

* `UnitaryGroup.inner_map`, `UnitaryGroup.inner_apply_apply`: the matrix coefficients.
* `UnitaryGroup.adjoint_map`: the adjoint of `U t` is `U (-t)`.
* `UnitaryGroup.integrable_smul`: smeared vectors exist.
-/

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace UnitaryGroup

variable {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U)

include hU

/-- The group law applied to a vector. -/
theorem apply_apply (s t : ℝ) (x : H) : U s (U t x) = U (s + t) x := by
  rw [hU.map_add]; rfl

/-- `U 0` fixes every vector. -/
theorem zero_apply (x : H) : U 0 x = x := by
  rw [hU.map_zero]; rfl

/-- `U (-t)` undoes `U t`. -/
theorem neg_apply_apply (t : ℝ) (x : H) : U (-t) (U t x) = x := by
  rw [hU.apply_apply, neg_add_cancel, hU.zero_apply]

/-- Each `U t` preserves the inner product. -/
theorem inner_map (t : ℝ) (x y : H) : ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (U t)).1 (hU.norm_map t) x y

/-- A matrix coefficient between two times depends on their difference. -/
theorem inner_apply_apply (s t : ℝ) (x y : H) : ⟪U s x, U t y⟫_ℂ = ⟪x, U (t - s) y⟫_ℂ := by
  rw [← hU.inner_map s x (U (t - s) y), hU.apply_apply, add_sub_cancel]

/-- The adjoint of `U t` is `U (-t)`. -/
theorem adjoint_map [CompleteSpace H] (t : ℝ) : ContinuousLinearMap.adjoint (U t) = U (-t) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [← hU.inner_map t (U (-t) x) y, hU.apply_apply, add_neg_cancel, hU.zero_apply]

/-- The diagonal matrix coefficient is bounded by the squared norm of the vector. -/
theorem norm_inner_le (t : ℝ) (x : H) : ‖⟪x, U t x⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hU.norm_map, pow_two]

/-- The matrix coefficients are continuous. -/
theorem continuous_inner (x y : H) : Continuous fun t => ⟪x, U t y⟫_ℂ :=
  continuous_const.inner (hU.continuous y)

/-- A smeared vector is given by an integrable function. -/
theorem integrable_smul {g : ℝ → ℂ} (hg : Integrable g) (x : H) :
    Integrable fun t => g t • U t x := by
  refine (hg.norm.mul_const ‖x‖).mono' (hg.1.smul (hU.continuous x).aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul, hU.norm_map]

/-- The norm of a smeared vector is at most the `L¹` norm of the weight times that of the
vector. -/
theorem norm_integral_smul_le (g : ℝ → ℂ) (x : H) :
    ‖∫ t, g t • U t x‖ ≤ (∫ t, ‖g t‖) * ‖x‖ := by
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, hU.norm_map]

/-- The group `t ↦ exp (i c t) U (a t)`. -/
theorem affine (a c : ℝ) :
    UnitaryGroup fun t : ℝ => Complex.exp ((c * t : ℝ) * Complex.I) • U (a * t) where
  map_zero := by simp [hU.map_zero]
  map_add s t := by
    rw [smul_mul_smul_comm, ← hU.map_add, ← Complex.exp_add, mul_add, mul_add, ← add_mul,
      Complex.ofReal_add]
  norm_map t x := by
    rw [smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hU.norm_map]
  continuous x := by
    simp only [smul_apply]
    exact (by fun_prop : Continuous fun t : ℝ => Complex.exp ((c * t : ℝ) * Complex.I)).smul
      ((hU.continuous x).comp (continuous_const.mul continuous_id))

end UnitaryGroup
