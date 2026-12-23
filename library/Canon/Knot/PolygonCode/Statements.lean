/-
Link homotopy of links is decidable: statement.
-/
import Canon.Knot.PolygonCode
import Canon.Knot.LinkHomotopy
import Mathlib.Computability.Partrec

/-!
# Decidability of link homotopy

* `Knot.PolygonCode.exists_computable_linkHomotopic`: link homotopy of polygonal links with
  rational vertices is decidable.
-/

namespace Knot.PolygonCode

/-- **Link homotopy of links is decidable** (Habegger and Lin).  One computable function, given
`n ≥ 1` and the vertex lists of two `n`-component polygonal links in `ℝ³` with rational vertices,
always answers, and answers yes exactly when the links are link-homotopic as ordered oriented
links.

Catalogue: qt-thm-w-link-homotopy-of-links-is-decidable
First proved or stated (we believe): Habegger, Lin (1990), The classification of links up to link-homotopy. -/
theorem exists_computable_linkHomotopic :
    ∃ f : ℕ × List RationalVertexList × List RationalVertexList → Bool, Computable f ∧
      ∀ (n : ℕ) (L L' : List RationalVertexList), 1 ≤ n → IsLink n L → IsLink n L' →
        (f (n, L, L') = true ↔ Knot.LinkHomotopic (components n L) (components n L')) :=
  sorry

end Knot.PolygonCode
