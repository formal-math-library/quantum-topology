import Canon.AlgebraicTopology.InstantonFloer.Singular.Category

/-!
# Coordinates near the arc of a cobordism of based links

The tube along the arc of a cobordism of based links ends in discs that are given before the
cobordism.  It is read off four functions near the arc and the two discs, in which the surface, the
arc, the normal field and the discs are linear.

## Main definitions

* `AdditionalLemmas.arcSkeleton`: the arc together with the two discs.
* `AdditionalLemmas.IsArcFrame`: the four functions.
-/

open Set Topology InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {X₁ X₀ : BasedLink}

/-- The arc of a cobordism of based links, together with the discs of radius `r₁` and `r₀` at its
ends that `δ₁` and `δ₀` parametrise. -/
def arcSkeleton (c : BasedLinkCobordism X₁ X₀) (δ₁ : ℂ → X₁.Y) (δ₀ : ℂ → X₀.Y) (r₁ r₀ : ℝ) :
    Set c.W :=
  range c.arc ∪ ((fun z => c.incl (.inl (δ₁ z))) '' Metric.closedBall 0 r₁ ∪
    (fun z => c.incl (.inr (δ₀ z))) '' Metric.closedBall 0 r₀)

/-- The components of `f` are coordinates near the arc and the discs at its ends.  The first runs
from `-1` to `1` along the arc and takes these values on the boundary only, the last two cut out the
surface, and the last three vanish on the arc.  On the two discs the last two are the real and the
imaginary part of the parameter, where the second disc may be reflected. -/
structure IsArcFrame (c : BasedLinkCobordism X₁ X₀) (δ₁ : ℂ → X₁.Y) (δ₀ : ℂ → X₀.Y) (r₁ r₀ : ℝ)
    (f : c.W → EuclideanSpace ℝ (Fin (3 + 1))) : Prop where
  contMDiffAt : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y
  injective_mfderiv : ∀ x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀,
    Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x)
  mem_surface_iff : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀),
    y ∈ c.surface ↔ f y 2 = 0 ∧ f y 3 = 0
  mem_range_incl_iff : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀),
    |f y 0| ≤ 1 ∧ (|f y 0| = 1 ↔ y ∈ range c.incl)
  apply_zero : δ₁ 0 = X₁.basepoint ∧ δ₀ 0 = X₀.basepoint
  injective_arc : Function.Injective fun t => f (c.arc t) 0
  arc_one : ∀ t, f (c.arc t) 1 = 0
  mfderiv_normal : ∀ t, mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (c.arc t) (c.normal t) =
    EuclideanSpace.single (2 : Fin (3 + 1)) (1 : ℝ)
  bottom : ∀ z, ‖z‖ ≤ r₁ → f (c.incl (.inl (δ₁ z))) = !₂[-1, 0, z.re, z.im]
  top : (∀ z, ‖z‖ ≤ r₀ → f (c.incl (.inr (δ₀ z))) = !₂[1, 0, z.re, z.im]) ∨
    ∀ z, ‖z‖ ≤ r₀ → f (c.incl (.inr (δ₀ z))) = !₂[1, 0, z.re, -z.im]

end AdditionalLemmas
