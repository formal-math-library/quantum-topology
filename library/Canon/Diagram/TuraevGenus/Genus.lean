/-
The Turaev genus of a link diagram.
-/
import Canon.Diagram.Basic

/-!
# The Turaev genus of a link diagram

The Turaev surface of a link diagram is the cobordism between the circles of the all-`A` and of
the all-`B` state that has one saddle at each crossing, with all boundary circles capped.  Its
genus is determined by the numbers of crossings, of pieces and of these circles.

## Main definitions

* `Diagram.PD.turaevGenus`: the Turaev genus of a diagram.
-/

namespace Diagram

namespace PD

/-- The Turaev genus `g_T(D)` of a link diagram: the genus of the Turaev surface of the diagram,
half of `2 k + c - s_A - s_B`, where `k` is the number of pieces of the picture, `c` the number of
crossings, and `s_A`, `s_B` are the numbers of circles of the states with the `A`-, respectively
the `B`-smoothing at every crossing.  For a connected diagram this is `(2 + c - s_A - s_B) / 2`.
The surface has a vertex for each crossing, an edge for each arc and a disc for each of these
circles, so that its Euler characteristic is `s_A + s_B - c`; its genus is that of the all-`A`
ribbon graph.  (`Knot.Link.turaevGenus` is the least of these numbers over the diagrams of a
link.)

See more: dfkls-jones-polynomial-graphs p.5
See more: dfkls-jones-polynomial-graphs p.8
Convention: `g_T(D)` is the number of one diagram, the genus of its Turaev surface, equal to `g(D(A))`; for a diagram in several pieces the genera of the pieces are added, and every component without crossings is a piece. -/
def turaevGenus (D : PD) : ℤ :=
  (2 * (D.numPieces + D.loops) + D.numCrossings -
    D.numCircles (fun _ => false) - D.numCircles (fun _ => true)) / 2

end PD

end Diagram
