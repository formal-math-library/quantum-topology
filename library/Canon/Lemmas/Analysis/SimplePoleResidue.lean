/-
The integral around a simple pole.
-/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The integral around a simple pole

Around `p` the integral of a function that is `(z - p)⁻¹` times one regular on a ball is, divided by
`2πi`, the value of the latter at `p`, for all small radii.
-/

open Filter Topology

namespace Complex

/-- The integral around a simple pole of a function that is regular there. -/
theorem eventually_residue_eq {p : ℂ} {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball p R))
    (hg : ∀ z ∈ Metric.ball p R, z ≠ p → g z = (z - p)⁻¹ * f z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * Real.pi * I)⁻¹ * (∮ z in C(p, ε), g z) = f p := by
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  have h : ∀ z ∈ Metric.sphere p ε, g z = (z - p)⁻¹ • f z := fun z hz =>
    hg z (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hε.2) hz)
      (Metric.ne_of_mem_sphere hz hε.1.ne')
  rw [circleIntegral.integral_congr hε.1.le h,
    (hf.mono (Metric.closedBall_subset_ball hε.2)).circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hε.1), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

end Complex
