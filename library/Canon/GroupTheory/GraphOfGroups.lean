import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Relation

/-!
# Graphs of groups

A graph of groups is a connected oriented graph with a group at every vertex, a group at every
edge, and two injective homomorphisms from each edge group to the groups at the two ends of the
edge.
-/

universe u

namespace BassSerre

/-- A graph of groups: a connected oriented graph `Γ`, with vertices `V` and edges `E`, every
edge `e` running from its tail `tail e` to its head `head e` (loops and several edges between
the same two vertices are allowed); a group `vertexGroup x` for every vertex `x`; a group
`edgeGroup e` for every edge `e`; and two injective group homomorphisms
`α e : edgeGroup e →* vertexGroup (tail e)` and `ω e : edgeGroup e →* vertexGroup (head e)`.
No finiteness is imposed on the graph or on the groups.
Convention: a connected graph has at least one vertex, and any two vertices are joined by a
chain of edges, each traversed in either direction.
See more: standard textbooks -/
structure GraphOfGroups where
  /-- The vertices of the graph. -/
  V : Type u
  /-- The edges of the graph. -/
  E : Type u
  /-- The tail of an edge. -/
  tail : E → V
  /-- The head of an edge. -/
  head : E → V
  /-- The graph has a vertex. -/
  nonempty : Nonempty V
  /-- Any two vertices are joined by a chain of edges, each traversed in either direction. -/
  connected : ∀ x y : V, Relation.ReflTransGen
    (fun a b => ∃ e, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)) x y
  /-- The group of a vertex. -/
  vertexGroup : V → Type u
  /-- The group of an edge. -/
  edgeGroup : E → Type u
  /-- The group structure of the group of a vertex. -/
  [vertexGroupGroup : ∀ x, Group (vertexGroup x)]
  /-- The group structure of the group of an edge. -/
  [edgeGroupGroup : ∀ e, Group (edgeGroup e)]
  /-- The homomorphism from the group of an edge to the group of its tail. -/
  α : ∀ e, edgeGroup e →* vertexGroup (tail e)
  /-- The homomorphism from the group of an edge to the group of its head. -/
  ω : ∀ e, edgeGroup e →* vertexGroup (head e)
  /-- The homomorphism to the group of the tail is injective. -/
  α_injective : ∀ e, Function.Injective (α e)
  /-- The homomorphism to the group of the head is injective. -/
  ω_injective : ∀ e, Function.Injective (ω e)

namespace GraphOfGroups

instance (Γ : GraphOfGroups.{u}) (x : Γ.V) : Group (Γ.vertexGroup x) :=
  Γ.vertexGroupGroup x

instance (Γ : GraphOfGroups.{u}) (e : Γ.E) : Group (Γ.edgeGroup e) :=
  Γ.edgeGroupGroup e

end GraphOfGroups

end BassSerre
