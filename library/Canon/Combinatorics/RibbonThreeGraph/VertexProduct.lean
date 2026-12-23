/-
The vertex product of 3-graphs.
-/
import Canon.Combinatorics.RibbonThreeGraph.Space
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# The vertex product of 3-graphs

The vertex product of two 3-graphs `G₁` and `G₂` of positive degree is an element of the space
of 3-graphs. A vertex is deleted from each graph, which leaves three free ends on each side;
the free ends of `G₁` are joined to the free ends of `G₂` in the six possible ways, and the six
resulting 3-graphs are averaged with signs. If one of the two graphs has a bridge, the vertex
product is zero.

The graphs obtained by joining are determined up to isomorphism only, and the two vertices are
arbitrary, so the vertex product is given here as a relation between two 3-graphs and an element
of the space of 3-graphs: the element is the signed average for every choice of the two
vertices.

## Main definitions

* `RibbonThreeGraph.HasBridge`: the 3-graph has a bridge.
* `RibbonThreeGraph.IsVertexGluing`: a 3-graph is obtained by deleting a vertex from each of two
  3-graphs and joining the free ends through a permutation.
* `RibbonThreeGraph.vertexGluingSign`: the sign of a way of joining.
* `RibbonThreeGraph.IsVertexProduct`: an element of the space of 3-graphs is the vertex
  product of two 3-graphs.
-/

open FockGoncharov

namespace RibbonThreeGraph

variable {E₁ E₂ E : Type*} [Finite E₁] [Finite E₂] [Finite E]

/-- The 3-graph has a bridge: an edge `e` whose removal disconnects the graph, so that some
half-edge cannot be reached from some other by passing to the next half-edge at a vertex and to
the other half-edge of an edge other than `e`. -/
def HasBridge (G : RibbonThreeGraph E) : Prop :=
  ∃ e : E, ¬∀ d d' : E × Bool,
    Relation.ReflTransGen (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d d'

/-- The 3-graph `G` is obtained from the 3-graphs `G₁` and `G₂` by deleting the vertex of the
half-edge `d₁` of `G₁` and the vertex of the half-edge `d₂` of `G₂` and joining the free ends
through the permutation `σ`. The deleted vertex of `G₁` has the half-edges `d₁`, `G₁.rot d₁`,
`G₁.rot (G₁.rot d₁)`, in their cyclic order, and the free end number `i` of `G₁` is the other
half-edge of the edge of the half-edge number `i`; likewise for `G₂`. The free end number `i`
of `G₁` is joined to the free end number `σ i` of `G₂`.

Precisely, there is an injective map `g` from the half-edges of `G` to the half-edges of `G₁`
and of `G₂`, whose values are the half-edges that do not lie at the two deleted vertices, which
carries the rotation of `G` to the rotations of `G₁` and `G₂`, and such that the two half-edges
of an edge of `G` are sent to the two half-edges of an edge of `G₁`, or of an edge of `G₂`, or
to the free end number `i` of `G₁` and the free end number `σ i` of `G₂` for some `i`.

This is meant for vertices without loops: then all six free ends are kept and each free end of
`G₁` is joined to a free end of `G₂`. -/
def IsVertexGluing (G₁ : RibbonThreeGraph E₁) (d₁ : E₁ × Bool) (G₂ : RibbonThreeGraph E₂)
    (d₂ : E₂ × Bool) (σ : Equiv.Perm (Fin 3)) (G : RibbonThreeGraph E) : Prop :=
  ∃ g : E × Bool → (E₁ × Bool) ⊕ (E₂ × Bool), Function.Injective g ∧
    (∀ a, .inl a ∈ Set.range g ↔ ¬G₁.rot.SameCycle d₁ a) ∧
    (∀ b, .inr b ∈ Set.range g ↔ ¬G₂.rot.SameCycle d₂ b) ∧
    (∀ h, g (G.rot h) = Sum.map G₁.rot G₂.rot (g h)) ∧
    ∀ h, (∃ a, g h = .inl a ∧ g (otherEnd h) = .inl (otherEnd a)) ∨
      (∃ b, g h = .inr b ∧ g (otherEnd h) = .inr (otherEnd b)) ∨
      (∃ i : Fin 3, g h = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁)) ∧
        g (otherEnd h) = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂))) ∨
      ∃ i : Fin 3, g h = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂)) ∧
        g (otherEnd h) = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁))

/-- The sign of a way of joining the free ends: `-1` if the permutation `σ` carries the cyclic
order of the three free ends of the first graph to the cyclic order of the three free ends of
the second graph, that is, if `σ` is a cyclic shift `i ↦ i + j`, and `1` otherwise. -/
def vertexGluingSign (σ : Equiv.Perm (Fin 3)) : ℤ :=
  if ∃ j : Fin 3, ∀ i, σ i = i + j then -1 else 1

/-- The element `x` of the space of 3-graphs over the field `𝕜` of characteristic zero is the
vertex product `G₁ ∨ G₂` of the 3-graphs `G₁` and `G₂` of positive degree.

If `G₁` or `G₂` has a bridge, the vertex product is `0`. Otherwise a vertex `v₁` of `G₁` and a
vertex `v₂` of `G₂` are deleted, which leaves three free ends of `G₁` and three free ends of
`G₂`, with the cyclic orders induced from `v₁` and `v₂`. Each of the six bijections `σ` from the
free ends of `G₁` to the free ends of `G₂` gives a 3-graph `Γ σ`, by joining every free end of
`G₁` to its image, and has the sign `ε(σ) = -1` if it carries the one cyclic order to the other
and `ε(σ) = 1` otherwise. The vertex product is `(1/6) ∑ σ, ε(σ) [Γ σ]`.

The vertices are given by a half-edge `d₁` at `v₁` and a half-edge `d₂` at `v₂`, and the
bijections by the permutations of `Fin 3` through the numbering of the free ends from `d₁` and
`d₂`. The two vertices are arbitrary: `x` is the vertex product when the six 3-graphs exist for
some two vertices, and `x` is the signed average for every two vertices and every six 3-graphs
obtained by joining at them. So `G₁` and `G₂` have at most one vertex product.

See more: standard textbooks
See more: cdm-vassiliev-book p.213
See more: cdm-vassiliev-book p.214
Convention: a relation between two 3-graphs and an element x of the space of 3-graphs, x being the signed average at every choice of the two vertices, of which one at least allows the joining; the field has characteristic zero so that 1/6 makes sense; the circle, of degree zero, has no vertex product. -/
def IsVertexProduct (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (G₁ : RibbonThreeGraph E₁)
    (G₂ : RibbonThreeGraph E₂) (x : Space 𝕜) : Prop :=
  0 < G₁.degree ∧ 0 < G₂.degree ∧
    ((G₁.HasBridge ∨ G₂.HasBridge) → x = 0) ∧
    (¬(G₁.HasBridge ∨ G₂.HasBridge) →
      (∃ (d₁ : E₁ × Bool) (d₂ : E₂ × Bool)
        (Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
        ∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2) ∧
      ∀ (d₁ : E₁ × Bool) (d₂ : E₂ × Bool)
        (Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
        (∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2) →
        x = (1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2)

end RibbonThreeGraph
