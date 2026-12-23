/-
A curve that runs several times round a boundary circle is no positive boundary circle.
-/
import Canon.Surface.StandardGenerators

/-!
# Boundary circles are run through once

A parametrised boundary circle of a surface goes round its component of the boundary once in a unit
of time: the same curve run through `n` times, for `n` at least two, is not one.

* `Checks.BoundaryCircle.not_isPositiveBoundaryCircle_mul`.
-/

open scoped Manifold ContDiff

namespace Checks.BoundaryCircle

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S}

/-- The circle run through `n` times is not a positive boundary circle for `n` at least two. -/
theorem not_isPositiveBoundaryCircle_mul (hγ : Surface.IsPositiveBoundaryCircle o γ) {n : ℕ}
    (hn : 2 ≤ n) : ¬ Surface.IsPositiveBoundaryCircle o fun t => γ (n * t) := by
  intro h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : γ (n * (n : ℝ)⁻¹) = γ (n * 0) := by
    rw [mul_inv_cancel₀ h0, mul_zero, ← hγ.2.1 0, zero_add]
  have h3 := h.2.2.1 ⟨by positivity, h1⟩ ⟨le_rfl, one_pos⟩ h2
  exact h0 (inv_eq_zero.1 h3)

end Checks.BoundaryCircle
