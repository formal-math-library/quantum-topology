import Canon.Combinatorics.LabeledGraph.Abstract
import Mathlib.Logic.Function.Iterate

/-!
# Crossings of labeled graphs

To treat link diagrams as graphs drawn on a surface, Sikora and Westbury mark some vertices of
valency four of a labeled graph as crossings: at such a vertex two strands pass, one over the
other. The drawing enters only through the cyclic order in which the edge directions leave each
vertex. Here this order is recorded by a map `next` of the edge directions, which sends an edge
direction to the one that follows it around its tail.

## Main definitions

* `AbstractLabeledGraph.IsCyclicOrderAt`: the map `next` is a cyclic order of the edge directions
  around a vertex.
* `AbstractLabeledGraph.AreOpposite`: two edge directions around a vertex that are not adjacent.
* `AbstractLabeledGraph.Crossing`: a vertex of valency four marked with the opposite pair of edge
  directions that forms the strand in front.
-/

universe u v

namespace AbstractLabeledGraph

variable {Λ : Type u} {ν : Λ → Λ} (Γ : AbstractLabeledGraph.{u, v} Λ ν)

/-- The map `next` is a cyclic order of the edge directions around the vertex `v`: it sends every
edge direction with tail `v` to an edge direction with tail `v`, the one that follows it around
`v`, and following it repeatedly leads from each edge direction with tail `v` to every edge
direction with tail `v`. Nothing is asked of `next` at the other vertices. -/
def IsCyclicOrderAt (next : Γ.E → Γ.E) (v : Γ.V) : Prop :=
  (∀ e, Γ.tail e = v → Γ.tail (next e) = v) ∧
    ∀ e e', Γ.tail e = v → Γ.tail e' = v → ∃ k : ℕ, next^[k] e = e'

/-- The edge directions `e` and `e'` with tail `v` are opposite at `v` for the cyclic order `next`:
they are distinct and not adjacent, that is, neither of them follows the other. -/
def AreOpposite (next : Γ.E → Γ.E) (v : Γ.V) (e e' : Γ.E) : Prop :=
  Γ.tail e = v ∧ Γ.tail e' = v ∧ e ≠ e' ∧ next e ≠ e' ∧ next e' ≠ e

/-- A crossing of a labeled graph `Γ` whose edge directions are cyclically ordered around the
vertices by `next`: a vertex of valency four with a marking. The four edge directions with tail
at the vertex, in their cyclic order, split into two pairs of opposite ones, the two strands
through the vertex; the marking `over` is one of these two pairs, the strand in front, and the
other pair is the strand behind. Opposite edge directions `e` and `e'` carry equal labels when
taken with coinciding orientations through the vertex: the label of `e` is the label of the
reverse of `e'`.

See more: sikora-westbury-confluence p.16
See more: sikora-westbury-confluence p.16
Convention: the cyclic order of the edge directions around the vertices is the map `next` to the following edge direction, of which only the values around the vertex of the crossing matter; the marking is the set of the two edge directions of the strand in front. -/
structure Crossing (next : Γ.E → Γ.E) where
  /-- The vertex of the crossing. -/
  vertex : Γ.V
  /-- Exactly four edge directions have their tail at the vertex. -/
  valency_eq_four : ExternalVertexChoice.valency Γ.tail vertex = 4
  /-- The map `next` is a cyclic order of the edge directions around the vertex. -/
  isCyclicOrderAt : Γ.IsCyclicOrderAt next vertex
  /-- The marking: the edge directions of the strand in front. -/
  over : Set Γ.E
  /-- The strand in front is a pair of opposite edge directions at the vertex. -/
  exists_over_eq : ∃ e e', Γ.AreOpposite next vertex e e' ∧ over = {e, e'}
  /-- Opposite edge directions carry equal labels when they are taken with coinciding
  orientations. -/
  label_eq_label_rev : ∀ e e', Γ.AreOpposite next vertex e e' → Γ.label e = Γ.label (Γ.rev e')

end AbstractLabeledGraph
