import Mathlib.Data.Set.Card

/-!
# External and internal vertices of a graph

A graph is given here by its tail map `t : E → V` from edge directions to vertices. A choice of
external vertices is a set of vertices of valency one; the other vertices are internal.
-/

universe u v

/-- The valency of the vertex `v` of a graph with tail map `tail : E → V`: the number of edge
directions `e` with `tail e = v`, infinite if there are infinitely many. -/
noncomputable def ExternalVertexChoice.valency {V : Type u} {E : Type v} (tail : E → V) (v : V) :
    ℕ∞ :=
  {e | tail e = v}.encard

/-- A choice of external vertices for a graph with vertex set `V`, set of edge directions `E`
and tail map `tail : E → V`: a set `ext` of vertices each of which has valency exactly one, that
is, is the tail of exactly one edge direction. The chosen set is part of the structure of the
graph; its elements are the external vertices. The source takes a labeled graph, which has
moreover a direction-reversing involution without fixed points on `E` and labels.
See more: sikora-westbury-confluence p.7
Convention: the graph is given by its tail map alone, as the valency involves neither the involution nor the labels; a vertex of infinite valency is not external. -/
structure ExternalVertexChoice {V : Type u} {E : Type v} (tail : E → V) where
  /-- The set of external vertices. -/
  ext : Set V
  /-- Every external vertex has valency exactly one. -/
  valency_eq_one : ∀ v ∈ ext, ExternalVertexChoice.valency tail v = 1

/-- The external and internal vertices of a graph: for a choice `c` of external vertices, a set
`c.ext` of vertices of valency exactly one, the internal vertices are the vertices not chosen as
external.
See more: sikora-westbury-confluence p.7
See more: sikora-westbury-confluence p.7
Convention: the page's choice of external vertices is the argument, an `ExternalVertexChoice`: a set of vertices of valency exactly one, part of the structure of the graph; the set defined is that of the internal vertices of this choice. The graph is given by its tail map alone. -/
def ExternalVertexChoice.internal {V : Type u} {E : Type v} {tail : E → V}
    (c : ExternalVertexChoice tail) : Set V :=
  c.extᶜ
