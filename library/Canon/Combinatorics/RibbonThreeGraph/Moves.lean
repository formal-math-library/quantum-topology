/-
Moves of trivalent ribbon graphs: reattaching half-edges, reversing the cyclic order at a vertex
and the two graphs of the IHX relation.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic

/-!
# Moves of trivalent ribbon graphs

The antisymmetry relation and the IHX relation of the theory of Vassiliev knot invariants
compare a graph with graphs that have the same edges, attached to the vertices in another way.
For a trivalent ribbon graph, given by the rotation of its half-edges, such a graph is obtained
by conjugating the rotation with a permutation of the half-edges.

## Main definitions

* `FockGoncharov.TrivalentRibbonGraph.reattach`: the graph with the same edges in which the
  half-edges are attached to the vertices through a permutation.
* `FockGoncharov.TrivalentRibbonGraph.reverseAt`: the cyclic order at one vertex is reversed.
* `FockGoncharov.TrivalentRibbonGraph.ihxH`, `ihxX`: the graphs `H` and `X` of the IHX relation
  at an edge.
-/

namespace FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The trivalent ribbon graph with the same edges as `Γ` in which the half-edge `τ d` takes the
place that the half-edge `d` has in `Γ`: the rotation sends `τ d` to `τ (Γ.rot d)`. So the
half-edges `τ d`, `τ (Γ.rot d)`, `τ (Γ.rot (Γ.rot d))` meet at a vertex, in this cyclic order,
while the two half-edges of every edge stay the same. -/
def reattach (Γ : TrivalentRibbonGraph E) (τ : Equiv.Perm (E × Bool)) : TrivalentRibbonGraph E where
  rot := τ.symm.trans (Γ.rot.trans τ)
  rot_rot_rot d := by
    change τ (Γ.rot (τ.symm (τ (Γ.rot (τ.symm (τ (Γ.rot (τ.symm d)))))))) = d
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Γ.rot_rot_rot, Equiv.apply_symm_apply]
  rot_ne d h := by
    refine Γ.rot_ne (τ.symm d) ?_
    exact (Equiv.eq_symm_apply τ).2 h

variable [DecidableEq E]

/-- The trivalent ribbon graph `Γ` with the cyclic order reversed at the vertex of the half-edge
`d`: the two other half-edges at that vertex are exchanged, so that the half-edges
`d`, `Γ.rot (Γ.rot d)`, `Γ.rot d` meet there in this cyclic order. Nothing else changes. -/
def reverseAt (Γ : TrivalentRibbonGraph E) (d : E × Bool) : TrivalentRibbonGraph E :=
  Γ.reattach (Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d)))

/-- The graph `H` of the IHX relation at the edge of the half-edge `d` of `Γ`. Write `u = d` and
`v = otherEnd d` for the two half-edges of the edge, `u, a, b` for the half-edges at the vertex
of `u` and `v, c, e` for the half-edges at the vertex of `v`, in their cyclic orders. In
`Γ.ihxH d` the edge joins a vertex with the half-edges `u, b, c` to a vertex with the half-edges
`v, e, a`, in these cyclic orders: the four half-edges `a, b, c, e` around the edge move on by
one place. Nothing else changes. This is meant for an edge whose two ends lie at different
vertices. -/
def ihxH (Γ : TrivalentRibbonGraph E) (d : E × Bool) : TrivalentRibbonGraph E :=
  Γ.reattach (Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d)) *
    Equiv.swap (Γ.rot (Γ.rot d)) (Γ.rot (otherEnd d)) *
    Equiv.swap (Γ.rot (otherEnd d)) (Γ.rot (Γ.rot (otherEnd d))))

/-- The graph `X` of the IHX relation at the edge of the half-edge `d` of `Γ`. With `u = d`,
`v = otherEnd d`, the half-edges `u, a, b` at the vertex of `u` and `v, c, e` at the vertex of
`v`, in their cyclic orders, the edge joins in `Γ.ihxX d` a vertex with the half-edges `u, a, c`
to a vertex with the half-edges `v, e, b`, in these cyclic orders: the half-edges `b` and `c` on
the two sides of the edge are exchanged. Nothing else changes. This is meant for an edge whose
two ends lie at different vertices. -/
def ihxX (Γ : TrivalentRibbonGraph E) (d : E × Bool) : TrivalentRibbonGraph E :=
  Γ.reattach (Equiv.swap (Γ.rot (Γ.rot d)) (Γ.rot (otherEnd d)) *
    Equiv.swap (Γ.rot (otherEnd d)) (Γ.rot (Γ.rot (otherEnd d))))

end FockGoncharov.TrivalentRibbonGraph
