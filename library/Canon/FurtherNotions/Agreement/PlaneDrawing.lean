/-
Drawings of a graph in the plane without crossings.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Graph.Basic

/-!
# Drawings of a graph in the plane

A graph is planar when it can be drawn in the plane so that no edges cross.  Here a graph is a
multigraph, Mathlib's `Graph α β`, with loops and parallel edges, the plane is `ℂ`, and the edges
are drawn as arbitrary continuous curves.  For finite graphs this notion agrees with the
combinatorial one, `Graph.IsPlanar`; see `FurtherNotions.isPlanar_iff_hasPlaneDrawing`.

## Main definitions

* `FurtherNotions.PlaneDrawing`: a drawing of a graph in the plane without crossings.
* `FurtherNotions.HasPlaneDrawing`: the graph can be drawn in the plane without crossings.
-/

namespace FurtherNotions

open Set

variable {α β : Type*}

/-- A drawing of the multigraph `G` in the plane without crossings.  Different vertices are drawn at
different points, and every edge is drawn as a continuous curve on `[0, 1]` from the point of one of
its ends to the point of the other.  A point of such a curve other than its two ends is passed only
once, by this edge alone, and it is not the point of a vertex.  So the curve of a loop is a simple
closed curve, that of any other edge is a simple arc, and two edges meet at most in common ends.

See more: ellis-monaghan-merino-tutte p.3
Convention: the plane is `ℂ`; only the points of the vertices of `G` and the curves of its edges on `[0, 1]` count, and `G` may be infinite. -/
structure PlaneDrawing (G : Graph α β) where
  /-- The point at which a vertex is drawn. -/
  point : α → ℂ
  /-- The curve along which an edge is drawn. -/
  arc : β → ℝ → ℂ
  /-- Different vertices are drawn at different points. -/
  injOn_point : InjOn point G.vertexSet
  /-- The curves are continuous on `[0, 1]`. -/
  continuousOn_arc : ∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Icc 0 1)
  /-- The curve of an edge joins the points of the two ends of the edge. -/
  exists_isLink : ∀ e ∈ G.edgeSet, ∃ x y, G.IsLink e x y ∧ arc e 0 = point x ∧ arc e 1 = point y
  /-- An inner point of a curve is passed once, and by one edge alone. -/
  eq_of_arc_eq : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    arc e s = arc f t → e = f ∧ s = t
  /-- An inner point of a curve is not a vertex. -/
  arc_ne_point : ∀ e ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ G.vertexSet, arc e s ≠ point x

/-- The multigraph `G` can be drawn in the plane without crossings, that is, `G` is planar.

See more: ellis-monaghan-merino-tutte p.3 -/
def HasPlaneDrawing (G : Graph α β) : Prop :=
  Nonempty (PlaneDrawing G)

end FurtherNotions
