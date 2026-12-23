import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Graph.Basic

/-!
# Drawings of a multigraph in the plane

A drawing puts the vertices of a multigraph at different points of the plane and joins the ends of
each edge by a curve without double points, so that edges do not cross and do not pass through
vertices.  Loops and parallel edges are allowed.

## Main definitions

* `Checks.PlaneMap.IsDrawing`: drawings of a multigraph in the plane.
-/

open Set Graph

namespace Checks.PlaneMap

/-- A drawing of the multigraph `G` in the plane without crossings: the vertex `x` is put at the
point `p x`, and the edge `e` is the curve `γ e` on the interval from `0` to `1`.  Different
vertices are different points, a curve runs between the ends of its edge, and the open curves have
no double points and meet neither each other nor the vertices. -/
structure IsDrawing {α β : Type*} (G : Graph α β) (p : α → ℂ) (γ : β → ℝ → ℂ) : Prop where
  injOn : InjOn p V(G)
  continuousOn : ∀ e ∈ E(G), ContinuousOn (γ e) (Icc 0 1)
  exists_isLink : ∀ e ∈ E(G), ∃ x y, G.IsLink e x y ∧ γ e 0 = p x ∧ γ e 1 = p y
  vertex_ne : ∀ e ∈ E(G), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ V(G), γ e t ≠ p x
  eq_of_eq : ∀ e ∈ E(G), ∀ f ∈ E(G), ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    γ e s = γ f t → e = f ∧ s = t

end Checks.PlaneMap
