import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The function `x ↦ x |x|`

The function `x ↦ x |x|` on the real line is continuously differentiable, with derivative
`2 |x|`, but it is not twice differentiable at the origin.
-/

open scoped ContDiff Topology

/-- The function `x ↦ x |x|` has derivative `2 |t|` at every real number `t`. -/
theorem hasDerivAt_mul_abs_self (t : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * t)) t := h0.neg
    have h2 : (fun x : ℝ => x * |x|) =ᶠ[𝓝 t] fun x => -(x ^ 2) := by
      filter_upwards [eventually_lt_nhds ht] with x hx
      rw [abs_of_neg hx]; ring
    rw [abs_of_neg ht, mul_neg]
    exact h1.congr_of_eventuallyEq h2
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => h * |h|) =o[𝓝 0] fun h : ℝ => h * (1 : ℝ) :=
      (Asymptotics.isBigO_refl _ _).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using (continuous_abs.tendsto (0 : ℝ))))
    simpa using h1
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : (fun x : ℝ => x * |x|) =ᶠ[𝓝 t] fun x => x ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      rw [abs_of_pos hx]; ring
    rw [abs_of_pos ht]
    exact h1.congr_of_eventuallyEq h2

/-- The function `x ↦ x |x|` is continuously differentiable. -/
theorem contDiff_one_mul_abs_self : ContDiff ℝ 1 fun x : ℝ => x * |x| := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_mul_abs_self t).differentiableAt, ?_⟩
  have h : deriv (fun x : ℝ => x * |x|) = fun t => 2 * |t| :=
    funext fun t => (hasDerivAt_mul_abs_self t).deriv
  rw [h]
  exact continuous_const.mul continuous_abs

/-- The function `x ↦ x |x|` is not twice continuously differentiable. -/
theorem not_contDiff_two_mul_abs_self : ¬ ContDiff ℝ 2 fun x : ℝ => x * |x| := by
  intro h
  have h1 : ContDiff ℝ 1 (deriv fun x : ℝ => x * |x|) := by
    have h0 : ContDiff ℝ (1 + 1) fun x : ℝ => x * |x| := by
      rw [one_add_one_eq_two]; exact h
    exact (contDiff_succ_iff_deriv.1 h0).2.2
  have h2 : deriv (fun x : ℝ => x * |x|) = fun t => 2 * |t| :=
    funext fun t => (hasDerivAt_mul_abs_self t).deriv
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t|) 0 :=
    (h1.differentiable (by norm_num)).differentiableAt
  have h4 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h5 := h3.const_mul (1 / 2 : ℝ)
    have h6 : (fun t : ℝ => |t|) = fun t => 1 / 2 * (2 * |t|) := by
      funext t; ring
    rw [h6]
    exact h5
  exact not_differentiableAt_abs_zero h4
