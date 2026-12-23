/-
Connected reduced alternating diagrams give non-split links: proof.
-/
import Canon.Bridge.Proofs.Knot.Menasco.AlternatingColourings
import Canon.Knot.Menasco.Statements
import Canon.Lemmas.Knot.EquivalentColourings
import Canon.Lemmas.Knot.Menasco.SplitColourings

/-!
# Non-split alternating links

The proof of the first of Menasco's theorems, by counting Fox colourings.
-/

open scoped Manifold

attribute [local instance 10] TopCat.of.chartedSpace

namespace Knot

/-- **Connected reduced alternating diagrams give non-split links.**

Route: by the determinant, as on the cited page; Menasco's own proof, which puts a separating
sphere in normal position with respect to bubbles at the crossings, is not followed.  The page
bounds the determinant of a reduced alternating diagram below by its number of crossings.  Here it
is only not zero, by Crowell and Murasugi
(`Knot.IsSeifertMatrix.det_add_transpose_ne_zero_of_isAlternating`), so the diagram has only the
`p` constant Fox colourings modulo some prime `p`
(`Knot.exists_prime_numFoxColourings_eq_of_isAlternating`).  For the vanishing determinant of a
split link stands that it has a diagram in two pieces with at least `p²` of them
(`Knot.Link.IsSplitLink.exists_sq_le_numFoxColourings`).  Diagrams of one link have equally many
(`Knot.Link.Equivalent.numFoxColourings_eq`).  That the diagram is reduced is not used. -/
theorem not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (_hr : D.IsReduced) (ha : D.IsAlternating) :
    ¬L.IsSplitLink := by
  intro hs
  obtain ⟨P, oP, hP, hcol⟩ := hs.exists_sq_le_numFoxColourings
  have hn : 0 < n := by
    obtain ⟨-, -, -, S, -, ⟨i, -⟩, -⟩ := hs
    exact i.pos
  obtain ⟨p, hp, hDp⟩ := exists_prime_numFoxColourings_eq_of_isAlternating hn hD ha hc
  have h := hcol p hp.ne_zero
  rw [← (Link.Equivalent.refl L).numFoxColourings_eq hD hP p, hDp] at h
  nlinarith [hp.two_le]

end Knot
