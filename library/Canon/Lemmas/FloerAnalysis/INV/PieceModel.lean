/-
Plane models of the pieces of a surface off a pointed family of circles.
-/
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.MOV.PlaneExchange

/-!
# Plane models of pieces

The piece of a basepoint off a pointed family of circles is read in the plane with punctures at
the first points `0, 12, 12 ^ 2, …` of the axis: the punctures are the sides of the circles
bounding the piece and the basepoint is at infinity.

## Main definitions

* `FloerAnalysis.INV.IsPieceModel w γ j N f idx`: such a model.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.INV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {k d : ℕ}

/-- The map `f` is a plane model of the piece of `w j` off the circles `γ`: its domain is the
plane without the points `axisPoint l`, `l ≤ N`, the circle `γ (idx l)` is the end at the `l`th
of them, and the round circles about infinity are those of a disc about `w j`. -/
structure IsPieceModel (w : Fin k → X) (γ : Fin d → Circle → X) (j : Fin k) (N : ℕ) (f : ℂ → X)
    (idx : ℕ → Fin d) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (axisPoint '' Iic N)ᶜ
  injective_mfderiv : ∀ z ∈ (axisPoint '' Iic N)ᶜ,
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
  injOn : InjOn f (axisPoint '' Iic N)ᶜ
  image_eq : f '' (axisPoint '' Iic N)ᶜ = connectedComponentIn (⋃ i, range (γ i))ᶜ (w j) \ {w j}
  exists_end : ∀ l ≤ N, ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint l) 0 A ε ∧
    A '' sphere 0 1 = range (γ (idx l))
  exists_disc : ∃ ψ O, BP.IsDisc ψ O ∧ 0 ∈ O ∧ ψ 0 = w j ∧
    ∀ᶠ R in atTop, f '' sphere 0 R = ψ '' sphere 0 R⁻¹

end FloerAnalysis.INV
