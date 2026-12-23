/-
Operations on knotted trivalent graphs.
-/
import Canon.Knot.TrivalentGraph
import Mathlib.Topology.Maps.Basic

/-!
# Operations on knotted trivalent graphs

The four operations on knotted trivalent graphs: connected sum, unzip, bubbling and unknot.
Each replaces the ribbon of a graph inside a ball of the 3-sphere, and is given here as a
relation between the graph before and the graph after.  The ball is the image of the box
`[0, 1] × [0, 1] × [-1, 1]` under a chart of the 3-sphere; the ribbons of the two graphs meet it
in two figures drawn in the square `[0, 1] × [0, 1]` at the height `0`, and outside the ball the
two graphs have the same ribbon and the same vertex discs.

## Main definitions

* `KnottedTrivalentGraph.IsConnectedSum`: two edges on the two sides of a separating plane
  get a new vertex each, and a new edge joins the two new vertices.
* `KnottedTrivalentGraph.IsUnzip`: an edge with its two end vertices is replaced by two
  parallel strands.
* `KnottedTrivalentGraph.IsBubbling`: a short arc of an edge is replaced by a bigon.
* `KnottedTrivalentGraph.IsUnknot`: a flat annulus is put where there was nothing.

`Knot.KnottedTrivalentGraph.ReplacesIn` says what a replacement inside a ball is; the figures are
made of rectangles with corners at multiples of `1/16`.

## Implementation notes

The four operations are declared in the namespace `KnottedTrivalentGraph`.  The ribbon, the
figures and `ReplacesIn`, from which they are built, are in the namespace
`Knot.KnottedTrivalentGraph` of the structure.
-/

open Set Metric Topology

namespace Knot.KnottedTrivalentGraph

/-- The union of the vertex discs of a knotted trivalent graph. -/
def discs (Γ : KnottedTrivalentGraph) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⋃ v, range (Γ.disc v)

/-- The ribbon of a knotted trivalent graph: the union of its vertex discs, of the bands of its
edges and of its closed bands. -/
def ribbon (Γ : KnottedTrivalentGraph) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Γ.discs ∪ (⋃ i, range (Γ.band i)) ∪ ⋃ j, range (Γ.ring j)

/-- The box `[0, 1] × [0, 1] × [-1, 1]` of space. -/
def box : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1

/-- A figure of the plane, put into space at the height `0`. -/
def flat (S : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := S ×ˢ {0}

/-- The two strips `[1/8, 3/8] × [0, 1]` and `[5/8, 7/8] × [0, 1]`, which run side by side
through the unit square from its lower side to its upper side. -/
def strips : Set (ℝ × ℝ) := (Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc 0 1

/-- The four stubs: the parts of the two strips below the height `1/4` and above the height
`3/4`. -/
def stubs : Set (ℝ × ℝ) :=
  (Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ (Icc 0 (1 / 4) ∪ Icc (3 / 4) 1)

/-- The two bars `[1/8, 7/8] × [1/4, 3/8]` and `[1/8, 7/8] × [5/8, 3/4]`, which lie across the
unit square: the lower bar closes off the two lower stubs, the upper bar the two upper stubs. -/
def bars : Set (ℝ × ℝ) := Icc (1 / 8) (7 / 8) ×ˢ (Icc (1 / 4) (3 / 8) ∪ Icc (5 / 8) (3 / 4))

/-- The graph `Γ'` arises from the graph `Γ` by a replacement inside a ball.  The map `e` is a
chart of the 3-sphere, an open embedding of space, and the ball is the image `e '' box` of the
box.  In the ball the ribbon of `Γ` is the figure `P`, of which the figure `D` is the part made
of vertex discs, and the ribbon of `Γ'` is the figure `P'`, of which the figure `D'` is the part
made of vertex discs.  Outside the ball the two graphs have the same ribbon and the same vertex
discs. -/
def ReplacesIn (e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (P D P' D' : Set (ℝ × ℝ)) (Γ Γ' : KnottedTrivalentGraph) : Prop :=
  IsOpenEmbedding e ∧ Γ.ribbon ∩ e '' box = e '' flat P ∧ Γ.discs ∩ e '' box = e '' flat D ∧
    Γ'.ribbon ∩ e '' box = e '' flat P' ∧ Γ'.discs ∩ e '' box = e '' flat D' ∧
    Γ.ribbon \ e '' box = Γ'.ribbon \ e '' box ∧ Γ.discs \ e '' box = Γ'.discs \ e '' box

end Knot.KnottedTrivalentGraph

namespace KnottedTrivalentGraph

open Knot.KnottedTrivalentGraph

/-- The graph `Γ'` is a **connected sum** of the graph `Γ`, which is a disjoint union of two
separate graphs, along an edge of the one and an edge of the other.

There is a chart `e` of the 3-sphere in which the plane `x = 1/2` separates the two graphs: the
ribbon of `Γ` lies in the image of the chart and misses the image of this plane, so that its
parts on the two sides lie in two disjoint balls, the images of the two open half spaces.  In
the box the ribbon of `Γ` consists of two strips without vertices, a piece of an edge on either
side of the plane.  In `Γ'` the middle square of each strip is the disc of a new vertex, and the
band `[3/8, 5/8] × [7/16, 9/16]` of a new edge joins the two squares; this band is straight,
crosses the separating plane once and lies in the plane of the two strips, so that the new edge
is unknotted and has framing `0`.  Outside the box nothing changes.

See more: ohtsuki-problems-invariants p.161
See more: ohtsuki-problems-invariants p.162
See more: ohtsuki-problems-invariants p.162
Convention: a relation between the graph before and the graph after, in position: the source's graphs are taken up to isotopy, and the two edges are first brought into a chart as described; the edges are not named, they are the ones that pass through the box. -/
def IsConnectedSum (Γ Γ' : Knot.KnottedTrivalentGraph) : Prop :=
  ∃ e, Γ.ribbon ⊆ e '' {p | p.1.1 ≠ 1 / 2} ∧
    ReplacesIn e strips ∅ (strips ∪ Icc (3 / 8) (5 / 8) ×ˢ Icc (7 / 16) (9 / 16))
      ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8) (5 / 8)) Γ Γ'

/-- The graph `Γ'` arises from the graph `Γ` by the **unzip** of an edge whose two ends are
distinct vertices.

There is a chart `e` of the 3-sphere in whose box the ribbon of `Γ` is this figure: the two
bars are the discs of the two end vertices of the edge, the square `[3/8, 5/8] × [3/8, 5/8]`
between them is the band of the edge, and the four stubs are pieces of the two other edges at
the one vertex and of the two other edges at the other.  In `Γ'` the edge and its two end
vertices are gone, and the box holds the two strips instead: two strands parallel to the
removed band and in its plane, each of which joins a stub at the one vertex to the stub on the
same side at the other vertex.  Outside the box nothing changes.

See more: ohtsuki-problems-invariants p.161
See more: ohtsuki-problems-invariants p.162
See more: ohtsuki-problems-invariants p.162
Convention: a relation between the graph before and the graph after, in position: the source's graphs are taken up to isotopy, and the edge is first made short and brought into a chart as described; the edge is not named, it is the one whose band lies in the box. -/
def IsUnzip (Γ Γ' : Knot.KnottedTrivalentGraph) : Prop :=
  ∃ e, ReplacesIn e (stubs ∪ bars ∪ Icc (3 / 8) (5 / 8) ×ˢ Icc (3 / 8) (5 / 8)) bars strips ∅ Γ Γ'

/-- The graph `Γ'` arises from the graph `Γ` by **bubbling** an edge.

There is a chart `e` of the 3-sphere in whose box the ribbon of `Γ` is the strip
`[3/8, 5/8] × [0, 1]` without vertices, a short arc of an edge.  In `Γ'` the middle part of the
strip is replaced by a bubble: the two bars are the discs of two new vertices, the lower and
the upper part of the strip end on them, and the two squares `[1/8, 3/8] × [3/8, 5/8]` and
`[5/8, 7/8] × [3/8, 5/8]` are the bands of two parallel short edges that join the two new
vertices, a bigon.  Outside the box nothing changes.

See more: ohtsuki-problems-invariants p.161
See more: ohtsuki-problems-invariants p.162
See more: ohtsuki-problems-invariants p.162
Convention: a relation between the graph before and the graph after, in position: the source's graphs are taken up to isotopy, and a short arc of the edge is first brought into a chart as described; the edge is not named, it is the one that passes through the box. -/
def IsBubbling (Γ Γ' : Knot.KnottedTrivalentGraph) : Prop :=
  ∃ e, ReplacesIn e (Icc (3 / 8) (5 / 8) ×ˢ Icc 0 1) ∅
    (Icc (3 / 8) (5 / 8) ×ˢ (Icc 0 (1 / 4) ∪ Icc (3 / 4) 1) ∪ bars ∪
      (Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8) (5 / 8)) bars Γ Γ'

/-- The graph `Γ'` arises from the graph `Γ` by the operation **unknot**: `Γ` is the empty
graph, and `Γ'` is an unknotted circle with framing `0`.

The ribbon of `Γ` is empty, and there is a chart `e` of the 3-sphere in whose box the ribbon of
`Γ'` is a flat annulus without vertices, the square `[1/8, 7/8] × [1/8, 7/8]` without the open
square `(1/4, 3/4) × (1/4, 3/4)`, and nothing else.

See more: ohtsuki-problems-invariants p.161
See more: ohtsuki-problems-invariants p.162
See more: ohtsuki-problems-invariants p.162
Convention: a relation between the empty graph and the graph after; the unknotted circle with framing `0` is taken in position, as a flat annulus in a chart. -/
def IsUnknot (Γ Γ' : Knot.KnottedTrivalentGraph) : Prop :=
  Γ.ribbon = ∅ ∧ ∃ e, ReplacesIn e ∅ ∅
    (Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \ Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)) ∅ Γ Γ'

end KnottedTrivalentGraph
