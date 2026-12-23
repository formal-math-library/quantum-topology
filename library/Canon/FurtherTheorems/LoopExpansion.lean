/-
The theta graph as a marked open diagram.
-/
import Canon.Jacobi.MarkedOpenDiagram

/-!
# The theta graph

The theta graph has two trivalent vertices joined by three edges.  With a power series on each edge
it is a marked open diagram, which stands for a series of open Jacobi diagrams with two loops.

## Main definition

* `FurtherTheorems.LoopExpansion.thetaGraph f`: the theta graph with the marks `f 0`, `f 1` and `f 2`.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Jacobi

variable {k : Type*} [CommRing k]

/-- The **theta graph** whose edges are marked by the three power series `f 0`, `f 1` and `f 2`: two
trivalent vertices joined by three edges.  It is drawn in the plane, with the vertex `0` on the left,
the vertex `1` on the right and the edges `0`, `1`, `2` between them, one above the other from the
bottom to the top, and the half-edges at each vertex are in counterclockwise order.  So the edges
are in opposite cyclic orders at the two vertices.  All edges run from the vertex `0` to the vertex
`1`, and every mark is on the right of its edge, that is, below it.

See more: cdm-vassiliev-book p.343
Convention: the three marks are on the same side of their edges, below them; turned upside down the picture has them above, with the edges in the opposite order. -/
def thetaGraph (f : Fin 3 → PowerSeries k) : MarkedOpenDiagram k where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => Sum.inr (if x.1 = 0 then x.2 else -x.2, x.1))
    fun y => Sum.inl (y.2, if y.2 = 0 then y.1 else -y.1)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

end FurtherTheorems.LoopExpansion

end
