/-
Marked trivalent graphs on a surface with marked boundary points.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Marked trivalent graphs

Let `S` be a compact oriented surface with boundary and `x_1, …, x_k` marked points on its
boundary.  A marked trivalent graph on `S` is a graph `Γ` drawn on `S` whose vertices have
valence three or one, whose vertices of valence one are exactly the marked points, and onto which
`S` can be shrunk.  Such graphs are dual to the ideal triangulations of the marked surface.

A graph drawn on a space is given here by a finite set of vertices and a family of edges, each
edge a path whose two ends are vertices; a point of an edge other than its two ends lies on no
other edge and is passed only once.  The valence of a vertex is the number of edge ends at it,
so a loop counts twice.  That `S` can be shrunk onto `Γ` is taken to mean that `Γ` is a strong
deformation retract of `S`.

## Main definitions

* `FockGoncharov.IsMarkedTrivalentGraph X V edge`: the graph with vertices `V` and edges `edge`
  is a marked trivalent graph on the space with marked points `X`.

Its helpers, in the namespace `FockGoncharov.IsMarkedTrivalentGraph`:

* `edgeEnd edge d`: the end `d = (i, b)` of the edge `i`, its start for `b = false` and its
  finish for `b = true`.
* `valence edge v`: the number of edge ends at the point `v`.
* `support V edge`: the set of points of the graph.
* `IsGraphOn V edge`: the vertices and edges form a graph drawn on the space.
-/

open scoped unitInterval

namespace FockGoncharov

variable {S : Type*} [TopologicalSpace S] {ι : Type*}

namespace IsMarkedTrivalentGraph

/-- The end `d = (i, b)` of the edge `i` of a family of paths: the point where the path starts if
`b` is `false`, the point where it finishes if `b` is `true`. -/
def edgeEnd (edge : ι → C(I, S)) (d : ι × Bool) : S :=
  edge d.1 (cond d.2 1 0)

/-- The valence of the point `v` in a family of edges: the number of edge ends at `v`.  An edge
that starts and finishes at `v` has two ends there and counts twice. -/
noncomputable def valence (edge : ι → C(I, S)) (v : S) : ℕ :=
  {d : ι × Bool | edgeEnd edge d = v}.ncard

/-- The set of points of the graph with vertices `V` and edges `edge`: the vertices and the points
of the edges. -/
def support (V : Finset S) (edge : ι → C(I, S)) : Set S :=
  ↑V ∪ ⋃ i, Set.range (edge i)

/-- The vertices `V` and the paths `edge i` form a graph drawn on the space `S`: both ends of
every edge are vertices, and a point of an edge other than its two ends lies on no other edge,
is not an end of an edge and is passed only once.  An edge may be a loop, with both ends at the
same vertex, and two edges may have the same ends. -/
def IsGraphOn (V : Finset S) (edge : ι → C(I, S)) : Prop :=
  (∀ d, edgeEnd edge d ∈ V) ∧
    ∀ i j s t, s ≠ 0 → s ≠ 1 → edge i s = edge j t → i = j ∧ s = t

end IsMarkedTrivalentGraph

open IsMarkedTrivalentGraph in
/-- The graph `Γ` with vertices `V` and edges `edge`, drawn on the space `S`, is a **marked
trivalent graph** on `S` for the set `X` of marked points:

* `Γ` is a graph drawn on `S` (`FockGoncharov.IsMarkedTrivalentGraph.IsGraphOn`): the edges are
  paths between vertices, and a point of an edge other than its two ends lies on no other edge,
  is not an end of an edge and is passed only once;
* every vertex of `Γ` has valence one or three, the valence being the number of edge ends at the
  vertex;
* the vertices of valence one are exactly the marked points;
* `S` can be shrunk onto `Γ`: the identity of `S` is homotopic, relative to `Γ`, to a map from
  `S` into `Γ`, so that `Γ` is a strong deformation retract of `S`.

In the source `S` is a compact oriented surface with boundary, the marked points are finitely
many points of the boundary, and the marked surface `(S, X)` is hyperbolic.  For the disc with
three marked boundary points, three segments from an inner point to the marked points form such
a graph.

See more: fock-goncharov-moduli-local-systems p.46
See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.46
Convention: S may be any topological space and X any set of its points; the source takes a compact oriented surface, marked points on its boundary, and a hyperbolic marked surface. Edges are paths; a loop adds two to the valence of its vertex; shrinking means a strong deformation retraction. -/
def IsMarkedTrivalentGraph (X : Set S) (V : Finset S) (edge : ι → C(I, S)) : Prop :=
  IsGraphOn V edge ∧
    (∀ v ∈ V, valence edge v = 1 ∨ valence edge v = 3) ∧
    {v | v ∈ V ∧ valence edge v = 1} = X ∧
    ∃ r : C(S, S), (∀ x, r x ∈ support V edge) ∧
      (ContinuousMap.id S).HomotopicRel r (support V edge)

end FockGoncharov
