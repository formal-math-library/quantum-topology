/-
Weights of the edges of a graph with two-cells.
-/
import Canon.Combinatorics.WalkHomotopy
import Mathlib.Algebra.Group.Basic

/-!
# Weights of walks

Let each edge of a graph with two-cells have a weight in a commutative group, opposite for the two
directions.  If the weights round each two-cell add up to zero, homotopic walks have the same
weight.

## Main results

* `SimpleGraph.Walk.weight`: the sum of the weights of the edges of a walk.
* `SimpleGraph.WalkHomotopic.weight_eq`
-/

namespace SimpleGraph

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- The sum of the weights of the edges of a walk. -/
def Walk.weight (w : V → V → A) : ∀ {u v : V}, G.Walk u v → A
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ a _ _ p => w u a + p.weight w

theorem Walk.weight_append (w : V → V → A) : ∀ {u v x : V} (p : G.Walk u v) (q : G.Walk v x),
    (p.append q).weight w = p.weight w + q.weight w
  | _, _, _, .nil, q => (zero_add _).symm
  | _, _, _, .cons h p, q => by
    rw [cons_append, weight, weight, weight_append w p q, add_assoc]

/-- The weight of a walk in terms of its vertices. -/
theorem Walk.weight_eq_sum (w : V → V → A) : ∀ {u v : V} (p : G.Walk u v),
    p.weight w = (List.zipWith w p.support p.support.tail).sum
  | _, _, .nil => rfl
  | _, _, .cons h p => by
    rw [weight, weight_eq_sum w p, support_cons, List.tail_cons]
    conv_rhs => rw [← p.cons_tail_support, List.zipWith_cons_cons, List.sum_cons, cons_tail_support]

/-- Homotopic walks have the same weight, if the two-cells have weight zero. -/
theorem WalkHomotopic.weight_eq {F : ∀ u, Set (G.Walk u u)} {w : V → V → A}
    (hw : ∀ u v, w u v + w v u = 0) (hF : ∀ u, ∀ p ∈ F u, p.weight w = 0) {u v : V}
    {p q : G.Walk u v} (h : WalkHomotopic F p q) : p.weight w = q.weight w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    rw [Walk.weight_append, Walk.weight_append, Walk.weight, Walk.weight, ← add_assoc (w _ _), hw,
      zero_add]
  | cell p hc q =>
    rw [Walk.weight_append, Walk.weight_append, Walk.weight_append, hF _ _ hc, zero_add]

end SimpleGraph
