/-
The edge product of 3-graphs.
-/
import Canon.Combinatorics.RibbonThreeGraph

/-!
# The edge product of 3-graphs

An edge product of two 3-graphs `G₁` and `G₂` is obtained by cutting an edge of `G₁` and an
edge of `G₂` in the middle and joining each of the two loose ends of `G₁` to one of the two
loose ends of `G₂`, the cyclic orders at the vertices being kept. It is a connected sum of the
two graphs along the two edges, or the insertion of `G₁` into an edge of `G₂`. The result
depends on the two edges and on the way of joining the loose ends, and it is determined by them
up to isomorphism only, so the edge product is given here as a relation between three 3-graphs.

## Main definition

* `RibbonThreeGraph.IsEdgeProduct G₁ G₂ G`: the 3-graph `G` is an edge product of the 3-graphs
  `G₁` and `G₂`.
-/

open FockGoncharov

namespace RibbonThreeGraph

variable {E₁ E₂ E : Type*} [Finite E₁] [Finite E₂] [Finite E]

/-- The 3-graph `G` is an edge product of the 3-graphs `G₁` and `G₂`: it is obtained by cutting
an edge `e₁` of `G₁` and an edge `e₂` of `G₂` in the middle and joining each of the two loose
ends of `G₁` to one of the two loose ends of `G₂`, the cyclic orders at all vertices being kept.

Precisely, there are a bijection `f` from the half-edges of `G₁` and of `G₂` together onto the
half-edges of `G` and a Boolean `c` such that `f` carries the rotations of `G₁` and `G₂` to the
rotation of `G`, carries the two half-edges of every edge other than `e₁` and `e₂` to the two
half-edges of an edge of `G`, and the half-edge `(e₁, b)` of the cut edge of `G₁` forms an edge
of `G` with the half-edge `(e₂, b xor c)` of the cut edge of `G₂`. The two values of `c` are the
two ways of joining the loose ends.

The circle without vertices has no half-edge; cutting it gives an arc, and inserting an arc into
an edge changes nothing. So if `G₁` is the circle, the edge products of `G₁` and `G₂` are the
3-graphs isomorphic to `G₂`, and likewise with the two exchanged.

See more: cdm-vassiliev-book p.208
See more: cdm-vassiliev-book p.209
See more: cdm-vassiliev-book p.208
See more: cdm-vassiliev-book p.209
Convention: the result depends on the two edges and on the way of joining and is fixed by them up to isomorphism, so this is a relation, G being any 3-graph isomorphic to a result; if a factor is the circle, which has no half-edge here, the edge products are the 3-graphs isomorphic to the other. -/
def IsEdgeProduct (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂)
    (G : RibbonThreeGraph E) : Prop :=
  (IsEmpty E₁ ∧ G₂.IsIso G) ∨ (IsEmpty E₂ ∧ G₁.IsIso G) ∨
    ∃ (e₁ : E₁) (e₂ : E₂) (c : Bool) (f : (E₁ × Bool) ⊕ (E₂ × Bool) ≃ E × Bool),
      (∀ d, f (.inl (G₁.rot d)) = G.rot (f (.inl d))) ∧
      (∀ d, f (.inr (G₂.rot d)) = G.rot (f (.inr d))) ∧
      (∀ d : E₁ × Bool, d.1 ≠ e₁ → f (.inl (otherEnd d)) = otherEnd (f (.inl d))) ∧
      (∀ d : E₂ × Bool, d.1 ≠ e₂ → f (.inr (otherEnd d)) = otherEnd (f (.inr d))) ∧
      ∀ b, otherEnd (f (.inl (e₁, b))) = f (.inr (e₂, xor b c))

end RibbonThreeGraph
