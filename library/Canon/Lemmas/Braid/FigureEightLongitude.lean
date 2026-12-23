import Canon.Lemmas.Braid.ArtinWord
import Mathlib.GroupTheory.PresentedGroup

/-!
# The longitude of the figure-eight knot in the Artin presentation

The figure-eight knot is the closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. Its group
has the Artin presentation with generators `x₀, x₁, x₂` and relators `x_k⁻¹ * w(x_k)`. In the free
group the word acts by `w(x₀) = A₀ x₁ A₀⁻¹`, `w(x₁) = A₁ x₂ A₁⁻¹`, `w(x₂) = A₂ x₀ A₂⁻¹` with
`A₀ = x₀ x₂ x₀⁻¹ x₂⁻¹`, `A₁ = x₀` and `A₂ = x₂⁻¹ x₁⁻¹ x₂`; the product `A₀ A₁ A₂` commutes with
`x₀` in the group and has exponent sum zero.

* `Braid.figureEightWord`: the word.
* `Braid.figureEightLongitude`: the element `A₀ A₁ A₂` of the presented group.
-/

namespace Braid

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose closed braid is the figure-eight
knot. -/
def figureEightWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false)]

/-- The element `x₀ x₂ x₀⁻¹ x₂⁻¹ x₀ x₂⁻¹ x₁⁻¹ x₂` of the group presented by the Artin relators
of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`: the product of the three words that conjugate `x₁`, `x₂`, `x₀` to
the images of `x₀`, `x₁`, `x₂` under the word. -/
def figureEightLongitude : PresentedGroup (Set.range (artinRelator figureEightWord)) :=
  PresentedGroup.of 0 * PresentedGroup.of 2 * (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 2)⁻¹ *
    PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹ * (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 2

end Braid
