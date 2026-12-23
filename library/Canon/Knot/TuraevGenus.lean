/-
The Turaev genus of a link.
-/
import Canon.Diagram.Presents
import Canon.Diagram.TuraevGenus.Genus

/-!
# The Turaev genus of a link

Every diagram of a link has a Turaev genus (`Diagram.PD.turaevGenus`).  The least of these numbers
is an invariant of the link.

## Main definitions

* `Knot.Link.turaevGenus`: the Turaev genus of a link in `ℝ³`.
-/

open scoped Manifold

namespace Knot

/-- The Turaev genus `g_L` of a link `L` in `ℝ³`: the smallest number that is the genus `g(D(A))`
of the all-`A` ribbon graph, equally the genus of the Turaev surface, of some diagram of `L`.

See more: dfkls-jones-polynomial-graphs p.6
Convention: the diagrams are the oriented codes of vertical projections of links isotopic to the link, connected or not; the number of an empty set would be `0`, and every link has a diagram. -/
noncomputable def Link.turaevGenus {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : ℕ :=
  sInf {g : ℕ | ∃ (P : Diagram.PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)}

end Knot
