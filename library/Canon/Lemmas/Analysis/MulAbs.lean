/-
The function `x ↦ x * |x|` on the real line: continuously differentiable, not twice
differentiable.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The function `x * |x|`

The function `x ↦ x * |x|` on the real line has derivative `2 * |x|` at every point.  It is
therefore continuously differentiable, and it is not twice continuously differentiable: a
standard example separating the orders of differentiability.
-/

open Filter Asymptotics Topology
open scoped ContDiff

namespace Real

/-- The derivative of `x * |x|` at `x` is `2 * |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => |h|) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using (continuous_abs (G := ℝ)).tendsto 0
    have h2 := (isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO h1
    refine h2.congr (fun h => ?_) fun h => ?_
    · simp
    · simp
  · have h := (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    have h3 : (1 : ℝ) * |x| + id x * (SignType.sign x : ℝ) = 2 * |x| := by
      rcases lt_or_gt_of_ne hx with h0 | h0
      · rw [sign_neg h0, abs_of_neg h0, SignType.coe_neg_one, id]
        ring
      · rw [sign_pos h0, abs_of_pos h0, SignType.coe_one, id]
        ring
    rw [h3] at h
    exact h

/-- The function `x * |x|` is continuously differentiable. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 fun x : ℝ => x * |x| := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_mul_abs x).differentiableAt, ?_⟩
  have h : deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  rw [h]
  fun_prop

/-- The function `x * |x|` is not twice continuously differentiable. -/
theorem not_contDiff_two_mul_abs : ¬ ContDiff ℝ 2 fun x : ℝ => x * |x| := by
  intro h2
  have h : deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  have h1 : ContDiff ℝ 1 (deriv fun x : ℝ => x * |x|) :=
    (contDiff_succ_iff_deriv (n := 1)).1 h2 |>.2.2
  rw [h] at h1
  have h3 : DifferentiableAt ℝ (fun x : ℝ => 2 * |x|) 0 :=
    (h1.differentiable one_ne_zero).differentiableAt
  have h4 : DifferentiableAt ℝ (fun x : ℝ => (2 : ℝ)⁻¹ * (2 * |x|)) 0 := h3.const_mul _
  refine not_differentiableAt_abs_zero (h4.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
  simp

end Real
