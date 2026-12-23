/-
Conformal triangles in the strip that covers a band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandLift

/-!
# Lifted triangles

A lifted triangle of a band fills a closed region of the strip that covers it: its vertices are at
`-i`, `-1`, `i`, its sides lie on three given sets, it is holomorphic read in the surface, and it
is the only such map into the region.

## Main definitions

* `FloerAnalysis.Isotopy.IsLiftedTriangle`: a lifted triangle.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `Ψ` is the conformal triangle of the closed region `T` of the strip over the band
`G`, with the right half of the circle on `a`, the lower left quarter on `b`, the upper left one
on `c` and the vertices `x`, `y`, `v` at `-i`, `-1`, `i`. -/
structure IsLiftedTriangle (G : ℝ × ℝ → S) (T a b c : Set (ℝ × ℝ)) (Ψ : ℂ → ℝ × ℝ)
    (x y v : ℝ × ℝ) : Prop where
  subset_strip : T ⊆ bandStrip
  continuousOn : ContinuousOn Ψ (closedBall 0 1)
  bijOn : BijOn Ψ (closedBall 0 1) T
  bijOn_interior : BijOn Ψ (ball 0 1) (interior T)
  mdifferentiableAt : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ Ψ) z
  deriv_ne_zero : ∀ z ∈ ball (0 : ℂ) 1,
    deriv (fun w => chartAt ℂ (G (Ψ z)) (G (Ψ w))) z ≠ 0
  apply_x : Ψ (-Complex.I) = x
  apply_y : Ψ (-1) = y
  apply_v : Ψ Complex.I = v
  mem_a : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ a
  mem_b : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ b
  mem_c : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ c
  eqOn : ∀ w : ℂ → ℝ × ℝ, ContinuousOn w (closedBall 0 1) → MapsTo w (closedBall 0 1) T →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z) →
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → w z ∈ a) → (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → w z ∈ b ∪ c) →
    (∀ z : ℂ, z = -Complex.I ∨ z = -1 ∨ z = Complex.I → w z = Ψ z) →
    EqOn w Ψ (closedBall 0 1)

end FloerAnalysis.Isotopy
