/-
Points over a direction of the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Radial layers of `ℝ⁴`

The layers of a domain of `ℝ⁴` at a radius are read through the directions of their points.

## Main results

* `FarFloer.HaydenSundberg.norm_smul_mem_sphere`.
-/

open Metric

namespace FarFloer.HaydenSundberg

/-- The point of radius `r` over a point of the sphere has this radius and direction. -/
theorem norm_smul_mem_sphere {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ sphere 0 1) {r : ℝ}
    (hr : 0 < r) : ‖r • x‖ = r ∧ ‖r • x‖⁻¹ • r • x = x := by
  have h : ‖r • x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.1 hx, mul_one]
  exact ⟨h, by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩

end FarFloer.HaydenSundberg
