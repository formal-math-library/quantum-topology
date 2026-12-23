/-
The coloured Jones polynomials of a diagram of the closure of a braid.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.KnotPolynomial.BraidJones

/-!
# The coloured Jones polynomials of a closure

Any diagram of a knot that is the closure of a braid word has the coloured Jones polynomials of
the word: they do not depend on the diagram, and the closure of the word has a diagram with these
polynomials.

## Main results

* `ColoredJones.coloredJones_eq_invert_unnormalized_of_isClosure`: in a natural colour.
* `ColoredJones.coloredJones_eq_wordFunction_of_isClosure`: in every integral colour.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace ColoredJones

variable {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : Canon.LinkDiagram}

/-- A diagram of a closure of a braid word, when this is a knot, has the coloured Jones
polynomials of the word with `T` inverted. -/
theorem coloredJones_eq_invert_unnormalized_of_isClosure {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hD : D.Represents K₀.toPeriodOne) (n : ℕ) :
    D.coloredJones n = invert (unnormalized n m w) := by
  have hw := h.closureDiagram_represents
  rw [← coloredJones_closureDiagram w hw.numComponents_eq n]
  exact Canon.LinkDiagram.coloredJones_eq_of_isIsotopic hD hw
    (Canon.Link.isIsotopic_refl _) hD.numComponents_eq n

/-- A diagram of a closure of a braid word, when this is a knot, has in every integral colour
the function of the word. -/
theorem coloredJones_eq_wordFunction_of_isClosure {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hD : D.Represents K₀.toPeriodOne) :
    D.coloredJones = wordFunction ℤ m w := by
  have hw := h.closureDiagram_represents
  rw [← coloredJones_closureDiagram_eq_wordFunction w hw.numComponents_eq]
  exact funext fun z => Canon.LinkDiagram.coloredJones_eq_of_isIsotopic hD hw
    (Canon.Link.isIsotopic_refl _) hD.numComponents_eq z

end ColoredJones

end
