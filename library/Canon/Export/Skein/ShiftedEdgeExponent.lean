import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Int.Defs

/-!
# The exponent of an edge pushed off the marked points

An edge of a triangulated marked surface has its ends at marked points.  Sliding both ends off
these points along the boundary gives an arc in general position, and its numbers of crossings
with the edges make up the exponent of the monomial of that edge in the balanced Chekhov–Fock
algebra.

## Main definition

* `Export.shiftedEdgeExponent`: this exponent, read from the corners of the triangles.
-/

noncomputable section

namespace Export

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

open Classical in
/-- The **exponent of the edge `e` pushed off the marked points** of an ideal triangulation: for
each edge `j`, the number of points that the pushed edge has in common with `j`.

The pushed edge is obtained by sliding each end of `e` off its marked point into the boundary, by
left turns through the triangles at that point, so anticlockwise about it.  It meets `e` itself
once, at a crossing or, for a boundary edge, at its end on `e`.  Besides that, when `e` is the
side starting at a corner `c`, it meets the side ending at `c` and, by left turns, the side
ending at each corner glued anticlockwise after `c`, the last of them being the boundary edge
that receives the end.  So the exponent at `j` is one if `j = e`, plus the number of pairs of
corners `c`, `c'`, the second following the first anticlockwise through zero or more glued
corners, with `e` the side starting at `c` and `j` the side ending at `c'`.

See more: le-triangular p.29
See more: le-yu-quantum-traces-sl p.67
See more: le-triangular p.28
Convention: sources differ on the slide (Lê: along the positive boundary; Lê–Yu: left turns); left turns are taken, matching counterclockwise sides and the torus at v, not its opposite. Sources put every marked point on the boundary; outside that domain the value is that of the same corner count. -/
def shiftedEdgeExponent (T : Surface.IdealTriangulation S F E) (e : E) : E → ℤ := fun j =>
  (if e = j then 1 else 0) +
    (Set.ncard {p : (F × Fin 3) × (F × Fin 3) |
      Relation.ReflTransGen (fun a b => Surface.CornerGlued T.side b a) p.1 p.2 ∧
        T.side p.1.1 p.1.2 = e ∧ T.side p.2.1 (p.2.2 + 2) = j} : ℤ)

end Export
