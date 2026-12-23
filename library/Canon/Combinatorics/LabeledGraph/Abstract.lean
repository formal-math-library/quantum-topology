import Canon.Combinatorics.LabeledGraph.ExternalVertices

/-!
# Labeled graphs

A labeled graph in the sense of Sikora and Westbury is given by its vertices, its edge directions
with their tails, the involution that reverses directions, and a label on every edge direction;
a fixed involution of the labels exchanges the labels of the two directions of an edge. A set of
vertices of valency one is chosen as external.

## Main definitions

* `AbstractLabeledGraph Λ ν`: the labeled graphs with labels in `Λ` and label involution `ν`.
* `AbstractLabeledGraph.head`: the head map.
* `AbstractLabeledGraph.edgeSet`: the set of edges.
-/

universe u v

/-- A labeled graph with set of labels `Λ` and label involution `ν : Λ → Λ`: a vertex set `V`, a
set `E` of edge directions, a tail map `tail : E → V`, a change of direction `rev : E → E` that is
an involution without fixed points, and a labeling `label : E → Λ` such that `ν` is an involution
and the label of the reversed direction `rev e` is `ν (label e)`. The graph carries moreover a set
`ext` of external vertices, each of valency one: the tail of exactly one edge direction. The sets
`V` and `E` are arbitrary, and the valency counts edge directions, so a loop counts twice.

See more: sikora-westbury-confluence p.7
See more: sikora-westbury-confluence p.7
Convention: a set of external vertices is always part of the graph, the empty set when none is designated. -/
structure AbstractLabeledGraph (Λ : Type u) (ν : Λ → Λ) where
  /-- The set of vertices. -/
  V : Type v
  /-- The set of edge directions. -/
  E : Type v
  /-- The tail map: the vertex at which an edge direction starts. -/
  tail : E → V
  /-- The change of direction. -/
  rev : E → E
  /-- Changing the direction twice gives the direction back. -/
  rev_involutive : Function.Involutive rev
  /-- No edge direction is its own reverse. -/
  rev_ne : ∀ e, rev e ≠ e
  /-- The labeling function. -/
  label : E → Λ
  /-- The map `ν` of the labels is an involution. -/
  involutive : Function.Involutive ν
  /-- The label of the reversed direction is the image of the label under `ν`. -/
  label_rev : ∀ e, label (rev e) = ν (label e)
  /-- The set of external vertices. -/
  ext : Set V
  /-- Every external vertex has valency one. -/
  valency_eq_one : ∀ v ∈ ext, ExternalVertexChoice.valency tail v = 1

namespace AbstractLabeledGraph

variable {Λ : Type u} {ν : Λ → Λ} (Γ : AbstractLabeledGraph.{u, v} Λ ν)

/-- The head map of a labeled graph: the tail of the reversed edge direction.
See more: sikora-westbury-confluence p.7 -/
def head (e : Γ.E) : Γ.V :=
  Γ.tail (Γ.rev e)

/-- The edges of a labeled graph: the sets `{e, rev e}` formed by an edge direction `e` and its
reverse.
See more: sikora-westbury-confluence p.7 -/
def edgeSet : Set (Set Γ.E) :=
  Set.range fun e => {e, Γ.rev e}

end AbstractLabeledGraph
