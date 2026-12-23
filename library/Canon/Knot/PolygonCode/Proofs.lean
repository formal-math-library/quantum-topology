/-
Link homotopy of links is decidable: proof.
-/
import Canon.Knot.PolygonCode.Statements
import Canon.Lemmas.LinkHomotopy.Decide.Decidable

/-!
# Decidability of link homotopy, proved

* `Knot.PolygonCode.exists_computable_linkHomotopic_proved`: link homotopy of polygonal links with
  rational vertices is decidable.
-/

namespace Knot.PolygonCode

/-- **Link homotopy of links is decidable** (Habegger and Lin).  One computable function, given
`n ≥ 1` and the vertex lists of two `n`-component polygonal links in `ℝ³` with rational vertices,
always answers, and answers yes exactly when the links are link-homotopic as ordered oriented
links.

Route: a link homotopy is certified on a grid, `LinkHomotopy.linkHomotopic_components_iff`.
Otherwise both links are link-homotopic to closures of words in the generators of the group of
string links over rational points of a circle, `LinkHomotopy.exists_word`, and by the Markov-type
theorem the two classes lie in different orbits of the conjugations and partial conjugations,
`LinkHomotopy.linkHomotopic_closure_iff_moveGroup`.  These orbits are separated in a finite
quotient, `LinkHomotopy.exists_separating_congruence`, whose tables are checked against relation
words that are computable in the indices, `LinkHomotopy.conjWord_spec`.  All certificates are
checked by primitive recursive tests, so the search for one of them always ends,
`LinkHomotopy.exists_computable_decides`.
Departure: Habegger and Lin classify links up to link homotopy by an algorithm on normal forms of
string links; here the decision is an unbounded search for certificates, with no bound on time,
and the relation words over few points are taken from their existence rather than written out. -/
theorem exists_computable_linkHomotopic_proved :
    ∃ f : ℕ × List RationalVertexList × List RationalVertexList → Bool, Computable f ∧
      ∀ (n : ℕ) (L L' : List RationalVertexList), 1 ≤ n → IsLink n L → IsLink n L' →
        (f (n, L, L') = true ↔ Knot.LinkHomotopic (components n L) (components n L')) :=
  LinkHomotopy.exists_computable_decides

end Knot.PolygonCode
