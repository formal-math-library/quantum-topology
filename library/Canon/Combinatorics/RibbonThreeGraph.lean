/-
3-graphs: connected trivalent graphs with a cyclic order of the half-edges at each vertex.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.Data.Finite.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# 3-graphs

A 3-graph is a connected graph all of whose vertices have valence three, with a cyclic order of
the three half-edges at each vertex; the circle without vertices is counted as a 3-graph too.
The 3-graphs span the algebra of 3-graphs of the theory of Vassiliev knot invariants.

A graph with a cyclic order of the half-edges at each vertex is a ribbon graph, so a 3-graph is
a finite connected trivalent ribbon graph, and it is defined here on
`FockGoncharov.TrivalentRibbonGraph`: the edges are indexed by a type `E`, the edge `e` has the
two half-edges `(e, false)` and `(e, true)`, and the permutation `rot` of the half-edges sends
a half-edge to the next one at the same vertex.

## Main definitions

* `RibbonThreeGraph E`: a 3-graph with edges indexed by the finite type `E`.
* `RibbonThreeGraph.Vertex`: its vertices.
* `RibbonThreeGraph.degree`: its degree, half the number of its vertices.
* `RibbonThreeGraph.IsIso`: two 3-graphs are isomorphic.
-/

open FockGoncharov

/-- A 3-graph with edges indexed by the finite type `E`: a finite connected graph all of whose
vertices have valence three, with a cyclic order of the three half-edges at each vertex. The
half-edges are the pairs `(e, b)` of an edge `e` and a Boolean `b`, each edge having the two
half-edges `(e, false)` and `(e, true)`; the permutation `rot` sends a half-edge to the next one
at the same vertex in the cyclic order, has order three and has no fixed point, so that its
cycles, the vertices, consist of three half-edges each. Loops and multiple edges are allowed.

The graph is connected, except that `E` may be empty: the graph without edges and without
vertices stands for the circle without vertices, which is counted as a 3-graph.

See more: cdm-vassiliev-book p.208
See more: cdm-vassiliev-book p.208
Convention: graphs are finite, with loops and multiple edges allowed; half-edges are the pairs (e, b) of an edge e and a Boolean b; the permutation rot of the half-edges gives the cyclic orders, its cycles being the vertices; the circle without vertices is the graph with no edge. -/
structure RibbonThreeGraph (E : Type*) [Finite E] extends TrivalentRibbonGraph E where
  /-- The graph is connected, unless it has no edge; then it stands for the circle. -/
  isConnected_of_nonempty : Nonempty E → toTrivalentRibbonGraph.IsConnected

namespace RibbonThreeGraph

variable {E E' : Type*} [Finite E] [Finite E']

/-- The vertices of a 3-graph: the cycles of the rotation. The vertex of a half-edge is the set
of the three half-edges that meet there. -/
def Vertex (G : RibbonThreeGraph E) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid G.rot)

/-- The degree, or order, of a 3-graph: half the number of its vertices. The circle without
vertices has degree `0`.

See more: cdm-vassiliev-book p.208
Convention: the number of vertices of a 3-graph is even, so the half is a natural number; it is computed by division of natural numbers. -/
noncomputable def degree (G : RibbonThreeGraph E) : ℕ :=
  Nat.card G.Vertex / 2

/-- Two 3-graphs are isomorphic when there is an isomorphism of their graphs that preserves the
cyclic order of the half-edges at every vertex: a bijection between their half-edges that sends
the two half-edges of an edge to the two half-edges of an edge, and the next half-edge at a
vertex to the next half-edge at a vertex.

See more: cdm-vassiliev-book p.208
Convention: an isomorphism of graphs is given by its bijection of half-edges; compatibility with the rotations makes it carry the three half-edges at a vertex to the three half-edges at a vertex. -/
def IsIso (G : RibbonThreeGraph E) (G' : RibbonThreeGraph E') : Prop :=
  ∃ f : E × Bool ≃ E' × Bool,
    (∀ d, f (otherEnd d) = otherEnd (f d)) ∧ ∀ d, f (G.rot d) = G'.rot (f d)

end RibbonThreeGraph
