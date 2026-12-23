/-
The inverse stereographic projection from Euclidean 3-space onto the 3-sphere minus a point.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Euclidean 3-space inside the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴` and `ℝ³` sits in it as the complement of the pole
`(0, 0, 0, 1)`, through the inverse of the stereographic projection from that pole.

## Main definitions

* `Knot.stereoInv`: the inverse stereographic projection `ℝ³ → S³`.

The lemmas about it (closed formula, smoothness, injectivity, its range, the comparison with
Mathlib's `stereographic`) are in `Canon/Lemmas/Knot/Stereographic.lean`.
-/

open Metric

namespace Knot

/-- The vector `(2x₀, 2x₁, 2x₂, ‖x‖² - 1)` of `ℝ⁴` attached to a point `x` of `ℝ³`.  The line
through the pole `(0, 0, 0, 1)` and the point `(x₀, x₁, x₂, 0)` meets the unit sphere again at
the unit vector with this direction. -/
noncomputable def stereoVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1]

/-- The vector `stereoVec x` is never zero. -/
theorem stereoVec_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : stereoVec x ≠ 0 := by
  intro h
  have h0 : stereoVec x 0 = 0 := by rw [h]; rfl
  have h1 : stereoVec x 1 = 0 := by rw [h]; rfl
  have h2 : stereoVec x 2 = 0 := by rw [h]; rfl
  have h3 : stereoVec x 3 = 0 := by rw [h]; rfl
  simp [stereoVec] at h0 h1 h2 h3
  have hx : x = 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  subst hx
  simp at h3

/-- The inverse stereographic projection from `ℝ³` to the unit sphere `S³` of `ℝ⁴`: the point `x`
goes to the unit vector in the direction of `(2x₀, 2x₁, 2x₂, ‖x‖² - 1)`, which is the point
`(2x₀, 2x₁, 2x₂, ‖x‖² - 1) / (‖x‖² + 1)`.  It is a diffeomorphism of `ℝ³` onto the complement of
the pole `(0, 0, 0, 1)`.

See more: standard textbooks
Convention: the pole is `(0, 0, 0, 1)` and `ℝ³` is the equatorial hyperplane `x₃ = 0`, so that the unit sphere of `ℝ³` is fixed and `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
noncomputable def stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖stereoVec x‖⁻¹ • stereoVec x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (stereoVec_ne_zero x))]⟩

end Knot
