import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vertex-oriented trivalent vertices of a graph

In the graphs of the theory of finite type invariants (Jacobi diagrams, claspers, ribbon graphs)
a trivalent vertex is often given a vertex-orientation: a cyclic ordering of the three edges that
arrive at it. Such graphs may have loops and multiple edges, so it is the three edge-ends at the
vertex that are ordered. This file holds graphs presented by their edge-ends and the notion of a
vertex-oriented trivalent vertex of such a graph.

## Main definitions

* `EdgeEndGraph V H`: a graph with vertices `V` presented by its edge-ends `H`.
* `EdgeEndGraph.EndsAt`: the edge-ends that meet at a vertex.
* `EdgeEndGraph.VertexOrientedTrivalentVertex`: a vertex of degree three with a cyclic ordering
  of the three edge-ends at it.
-/

universe u v

/-- A graph with vertices `V`, presented by its edge-ends: every edge has two ends, `H` is the
set of all ends of edges, the end `h` lies at the vertex `vert h`, and `flip h` is the other end
of the edge of `h`. An edge is a pair `{h, flip h}`; loops and multiple edges are allowed, and a
vertex may have no edge-end at all. -/
structure EdgeEndGraph (V : Type u) (H : Type v) where
  /-- The vertex at which an edge-end lies. -/
  vert : H → V
  /-- The other end of the same edge. -/
  flip : H → H
  /-- The other end of the other end is the edge-end itself. -/
  flip_flip : ∀ h, flip (flip h) = h
  /-- The two ends of an edge are different. -/
  flip_ne : ∀ h, flip h ≠ h

namespace EdgeEndGraph

variable {V : Type u} {H : Type v} (G : EdgeEndGraph V H)

/-- The edge-ends of the graph that meet at the vertex `v`. -/
def EndsAt (v : V) : Type v :=
  {h : H // G.vert h = v}

/-- A vertex-oriented trivalent vertex of the graph `G`: a vertex of degree three, that is, a
vertex at which exactly three edge-ends meet, together with a cyclic ordering of these three
edge-ends. The cyclic ordering is recorded by its successor map `next`, the permutation of the
three edge-ends at the vertex that sends each of them to the one that follows it; a permutation
of three things is the successor map of a cyclic ordering exactly when it fixes none of them.

See more: ohtsuki-problems-invariants p.26
Convention: the cyclic ordering is of the three edge-ends at the vertex; these are the three edges incident to the vertex when none of them is a loop, and a loop at the vertex contributes its two ends; the ordering is recorded by its successor map. -/
structure VertexOrientedTrivalentVertex where
  /-- The vertex. -/
  vertex : V
  /-- The vertex has degree three: exactly three edge-ends meet at it. -/
  card_endsAt : Nat.card (G.EndsAt vertex) = 3
  /-- The successor map of the cyclic ordering of the edge-ends at the vertex. -/
  next : Equiv.Perm (G.EndsAt vertex)
  /-- No edge-end is its own successor. -/
  next_ne : ∀ h, next h ≠ h

end EdgeEndGraph
