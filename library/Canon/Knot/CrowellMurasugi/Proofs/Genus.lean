/-
The genus of an alternating link: proof.
-/
import Canon.Knot.CrowellMurasugi.Proofs.Basic

/-!
# The genus of an alternating link

Seifert's algorithm attains the genus of a non-split alternating link.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Knot

/-- **Seifert's algorithm attains the genus.**

Route: the source gets the upper bound from the surface of Seifert's algorithm
(`Knot.exists_isOrientedSurface_seifertCircles`), and the lower bound from the breadth of the
Alexander polynomial, as here; every Seifert matrix of the link gives the same polynomial up to a
unit (`Knot.IsSeifertMatrix.mapDomain_seifertAlexander`), and the breadth is at most the size of a
Seifert matrix (`Knot.CrowellMurasugi.coeff_seifertAlexander_eq_zero`).  Departure: that it is
`c - s + 1` is read off Crowell's tree sum
(`Knot.CrowellMurasugi.exists_coeff_seifertAlexander`).  The source's lemmas
on checkerboard surfaces and on Murasugi sums, by which the Seifert matrix of the surface is
invertible, and its proposition on the breadth for such a matrix are not used.  Connectedness of the
diagram is `Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`.  The diagram need not be
reduced. -/
theorem isConnected_and_two_mul_genus_eq_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : D.IsReduced) :
    D.IsConnected ∧
      2 * (L.genus : ℤ) =
        (D.numCrossings : ℤ) - Fintype.card (D.Circle (D.seifertResolution o)) - n + 2 := by
  obtain ⟨h1, h2, -⟩ := two_mul_genus_add_card_circle_eq hn hs hD ha
  exact ⟨h1, by omega⟩

end Knot
