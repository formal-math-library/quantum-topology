/-
A kink function: the absolute value, cut off by a smooth bump.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The kink that rounds a corner

For `r > 0` there is a continuous function `κ` on the real line, with values between `0` and
`r` and vanishing outside `(-r, r)`, such that `x ↦ |x| - κ x` is smooth: near `0` the function
`κ` is the absolute value itself.  Subtracting `κ` from the height of the graph of the absolute
value rounds its corner.

* `Real.exists_kink`: the existence of `κ`.
-/

open scoped ContDiff

namespace Real

/-- For `r > 0` there is a continuous function `κ : ℝ → ℝ` with `0 ≤ κ ≤ r`, vanishing at the
points `x` with `r ≤ |x|`, such that `x ↦ |x| - κ x` is smooth. -/
theorem exists_kink {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ (∀ x, 0 ≤ κ x) ∧ (∀ x, κ x ≤ r) ∧ (∀ x, r ≤ |x| → κ x = 0) ∧
      ContDiff ℝ ∞ fun x => |x| - κ x := by
  let f : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hzero : ∀ x : ℝ, r ≤ |x| → f x = 0 := fun x hx =>
    f.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  refine ⟨fun x => |x| * f x, continuous_abs.mul f.continuous,
    fun x => mul_nonneg (abs_nonneg x) f.nonneg, fun x => ?_, fun x hx => ?_, ?_⟩
  · rcases lt_or_ge |x| r with h | h
    · calc |x| * f x ≤ |x| * 1 := mul_le_mul_of_nonneg_left f.le_one (abs_nonneg x)
        _ ≤ r := by linarith
    · simp only [hzero x h, mul_zero]
      exact hr.le
  · simp only [hzero x hx, mul_zero]
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h : (fun x : ℝ => |x| - |x| * f x) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
        have hball : Metric.closedBall (0 : ℝ) (r / 2) ∈ nhds (0 : ℝ) :=
          Metric.closedBall_mem_nhds 0 (by positivity)
        filter_upwards [hball] with y hy
        rw [f.one_of_mem_closedBall hy, mul_one, sub_self]
      exact contDiffAt_const.congr_of_eventuallyEq h
    · exact (contDiffAt_abs hx).sub ((contDiffAt_abs hx).mul f.contDiffAt)

end Real
