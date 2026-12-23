import Canon.AlgebraicTopology.InstantonFloer.Singular.Category

/-!
# Coordinates near a disc in the boundary of a cobordism

The coordinates near the arc of a cobordism of based links start from coordinates near the two discs
at its ends.

## Main definitions

* `AdditionalLemmas.IsEndFrame`: coordinates near a disc in the boundary.
-/

open Set Topology InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

/-- The components of `f` are coordinates near the disc of radius `r` that `δ` parametrises in the
boundary of the cobordism `c`.  The first is zero on the boundary and positive elsewhere, and on the
disc the last two are the real and the imaginary part of the parameter. -/
structure IsEndFrame {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) (δ : ℂ → c.W) (r : ℝ)
    (f : c.W → EuclideanSpace ℝ (Fin (3 + 1))) : Prop where
  contMDiffAt : ∀ᶠ w in 𝓝ˢ (δ '' Metric.closedBall 0 r),
    ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f w
  boundary : ∀ᶠ w in 𝓝ˢ (δ '' Metric.closedBall 0 r),
    0 ≤ f w 0 ∧ (f w 0 = 0 ↔ w ∈ range c.incl)
  apply : ∀ z, ‖z‖ ≤ r → f (δ z) = !₂[0, 0, z.re, z.im]
  injective : ∀ z, ‖z‖ ≤ r → Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (δ z))

end AdditionalLemmas
