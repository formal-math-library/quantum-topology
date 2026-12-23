/-
The linking form and the change from the half-space model.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Manifold.LinkingForm

/-!
# The linking form and the change from the half-space model

The linking form of a closed manifold over the half-space is that of the same manifold over
`ℝ^m`: the two have the same singular chains and the same fundamental cycles.

## Main results

* `Manifold.OverEuclidean.isLinkingValue_iff`
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold.OverEuclidean

variable {m : ℕ} [NeZero m] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M] [IsManifold (𝓡∂ m) 1 M]

/-- The two models have the same values of the linking form. -/
theorem isLinkingValue_iff (o : Orientation (𝓡∂ m) M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) :
    IsLinkingValue (OverEuclidean.orientation m o)
      (show ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (OverEuclidean m M)) from y) z q ↔
      IsLinkingValue o y z q := by
  constructor
  · rintro ⟨h₁, h₂, -, hy, hz, μ, α, α', γ, γ', c, c', hμ, h⟩
    exact ⟨h₁, h₂, inferInstance, hy, hz, μ, α, α', γ, γ', c, c',
      (isFundamentalCycle_iff o μ).1 hμ, h⟩
  · rintro ⟨h₁, h₂, -, hy, hz, μ, α, α', γ, γ', c, c', hμ, h⟩
    exact ⟨h₁, h₂, inferInstance, hy, hz, μ, α, α', γ, γ', c, c',
      (isFundamentalCycle_iff o μ).2 hμ, h⟩

end Manifold.OverEuclidean

end
