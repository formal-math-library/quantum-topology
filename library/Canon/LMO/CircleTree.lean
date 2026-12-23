import Canon.LMO.Tree
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# The trees that replace a solid circle, over the complex numbers

In the space `A(m)` of uni-trivalent graphs with the legs `0, …, m - 1`, taken modulo the relations
AS and IHX with complex coefficients, Le, Murakami and Ohtsuki single out three families of
elements: the trees `T_τ`, which span the trees of `A(m)`; their combination `T_m`, which behaves
like a solid circle carrying the `m` legs; and the sums `T_m^n` of disjoint unions of `n` such
combinations, by which the map `ι_n` replaces a solid circle.

## Main definitions

* `LMO.spineTree τ`: the element `T_τ` of `A(k + 2)` for a permutation `τ` of `k` points. The
  tree is given by its edges: `LMO.spineTree.ends τ` lists the two ends of every edge, and
  `LMO.spineTree.graph τ` is the graph with these edges.
* `LMO.circleTree k`: the element `T_m` of `A(m)` for `m = k + 2`.
* `LMO.circleForest n m`: the element `T_m^n` of `A(m)`. It is `LMO.circleForest.on n` on the legs
  `0, …, m - 1`, where `LMO.circleForest.on n α` divides any finite ordered set `α` of legs into
  `n` groups, and `LMO.circleForest.treeOn β` is the element `T` on the legs of one group `β`.
-/

noncomputable section

namespace LMO

open Jacobi

namespace spineTree

/-- The two ends of the edges of the tree `T_τ` with the trivalent vertices `0, …, k - 1` and the
legs `0, …, k + 1`. The tree has the `k + 1` edges `Sum.inl i` of its spine, counted along the
spine from the leg `0`, and the `k` hanging edges `Sum.inr j`, one at each trivalent vertex;
`false` names the first end of an edge and `true` its second end.

The edge `i` of the spine begins at the leg `0` when `i = 0`, and otherwise at the third
half-edge of the vertex `i - 1`; it ends at the first half-edge of the vertex `i` when `i < k`,
and at the leg `k + 1` when `i = k`. The hanging edge `j` joins the second half-edge of the
vertex `j` to the leg `τ j + 1`. So the three half-edges of a vertex are, in their cyclic order:
the spine towards the leg `0`, the hanging leg, the spine towards the leg `k + 1`. -/
def ends {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (Fin (k + 1) ⊕ Fin k) × Bool → HalfEdge (Fin k) (Fin (k + 2))
  | (Sum.inl i, false) => if h : (i : ℕ) = 0 then Sum.inr 0 else Sum.inl (⟨i - 1, by omega⟩, 2)
  | (Sum.inl i, true) =>
    if h : (i : ℕ) < k then Sum.inl (⟨i, h⟩, 0) else Sum.inr (Fin.last (k + 1))
  | (Sum.inr j, false) => Sum.inl (j, 1)
  | (Sum.inr j, true) => Sum.inr (τ j).castSucc.succ

/-- Every half-edge of the tree `T_τ` is an end of exactly one of its edges. -/
theorem ends_bijective {k : ℕ} (τ : Equiv.Perm (Fin k)) : Function.Bijective (ends τ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i | j, _ | _⟩ ⟨i' | j', _ | _⟩ h <;> simp only [ends] at h <;>
      (try split_ifs at h) <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.val_castSucc, and_true, Fin.isValue] at h <;>
      first
      | exact absurd h (by omega)
      | (refine Prod.ext (congrArg Sum.inl (Fin.ext ?_)) rfl; omega)
      | (refine Prod.ext (congrArg Sum.inr ?_) rfl
         first
         | exact Fin.ext (by omega)
         | exact τ.injective (Fin.ext (by omega)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega

/-- The tree `T_τ` as a graph, for a permutation `τ` of `k` points: the uni-trivalent graph with
`k` trivalent vertices and the legs `0, …, k + 1` whose edges are those listed by
`LMO.spineTree.ends τ`, each half-edge being paired with the other end of its edge. -/
def graph {k : ℕ} (τ : Equiv.Perm (Fin k)) : Diagram (Fin k) (Fin (k + 2)) where
  pair := (Equiv.ofBijective (ends τ) (ends_bijective τ)).permCongr
    (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
  pair_pair x := by
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h : ∀ p : (Fin (k + 1) ⊕ Fin k) × Bool,
        Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
          (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot p) = p :=
      fun p => Prod.ext rfl (Bool.not_not p.2)
    rw [h, Equiv.apply_symm_apply]
  pair_ne x h := by
    rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply] at h
    exact Bool.not_ne_self _ (congrArg Prod.snd h)

/-- In the tree `T_τ` the two ends of an edge are paired. -/
theorem graph_pair_ends {k : ℕ} (τ : Equiv.Perm (Fin k)) (e : Fin (k + 1) ⊕ Fin k) (b : Bool) :
    (graph τ).pair (ends τ (e, b)) = ends τ (e, !b) := by
  change (Equiv.ofBijective (ends τ) (ends_bijective τ)).permCongr
    (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot) (ends τ (e, b)) = _
  rw [Equiv.permCongr_apply, Equiv.ofBijective_symm_apply_apply]
  rfl

end spineTree

/-- The element `T_τ` of the space `A(m)` of uni-trivalent graphs with the legs `0, …, m - 1`
modulo AS and IHX, with complex coefficients, for `m = k + 2` and a permutation `τ` of `k` points:
the class of the tree whose spine is a path from the leg `0` to the leg `m - 1` through all the
`k` trivalent vertices, numbered from the end at the leg `0`, with one more leg hanging from each
of them, the leg `τ j + 1` from the `j`-th vertex. At each vertex the cyclic order is: the spine
towards the leg `0`, the hanging leg, the spine towards the leg `m - 1`. This is the
anticlockwise order in the picture with the spine horizontal, the leg `0` on the left, and the
other legs hanging below it.

See more: le-murakami-ohtsuki p.12
Convention: indexed by `k = m - 2`; the source's `τ` permutes `1, …, m - 2` and its vertices are `v_1, …, v_{m-2}`, here `τ` permutes `0, …, k - 1`, the vertices are counted from `0`, and the leg hanging from the `j`-th vertex is `τ j + 1`. -/
def spineTree {k : ℕ} (τ : Equiv.Perm (Fin k)) : Space ℂ (Fin (k + 2)) :=
  (spineTree.graph τ).cls ℂ

/-- The element `T_m` of the space `A(m)` of uni-trivalent graphs with the legs `0, …, m - 1`
modulo AS and IHX, with complex coefficients, for `m = k + 2`: the combination of the trees
`T_τ`, over all permutations `τ` of `k = m - 2` points, in which `T_τ` has the coefficient
`(-1)^r / ((m - 1) * binom(m - 2, r))`, where `r` is the number of descents of `τ`, the places
`j` with `τ (j + 1) < τ j`. So `T_2` is the edge joining its two legs and `T_3` is half the tree
with one trivalent vertex. All its terms are trees.

See more: le-murakami-ohtsuki p.13
Convention: indexed by `k = m - 2`, the source taking `m ≥ 2`, so that the coefficient reads `(-1)^r / ((k + 1) * binom(k, r))`; the permutations act on `0, …, k - 1` and a descent of `τ` is a `j` with `τ (j + 1) < τ j`. -/
def circleTree (k : ℕ) : Space ℂ (Fin (k + 2)) :=
  ∑ τ : Equiv.Perm (Fin k),
    ((-1 : ℂ) ^ tree.descents τ / (((k : ℂ) + 1) * (k.choose (tree.descents τ) : ℂ))) •
      spineTree τ

namespace circleForest

/-- The element `T_j` on a group `β` of `j` legs, a finite ordered set: the element `T_j` whose
legs `0, …, j - 1` are the points of `β` in increasing order. A group of fewer than two legs
carries no such element, and the value is zero. -/
def treeOn (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β] : Space ℂ β :=
  if h : 2 ≤ Fintype.card β then
    Space.relabelLegs ℂ (Fintype.orderIsoFinOfCardEq β (Nat.sub_add_cancel h).symm).toEquiv
      (circleTree (Fintype.card β - 2))
  else 0

/-- The element `T^n` on a finite ordered set `α` of legs: the sum, over all ways of dividing
the points of `α` into `n` groups of at least two points each, of the disjoint union of the
elements `T` on the groups. The groups are not ordered among themselves, and each division is
counted once, by taking first the group `B` of the least point of `α`: the element `T^(n+1)` on
`α` is the sum, over the sets `B` of at least two points that contain the least point, of the
union of the element `T` on `B` with the element `T^n` on the points outside `B`. The element
`T^0` is the empty graph when `α` has no point, and zero otherwise. -/
def on : (n : ℕ) → (α : Type) → [Fintype α] → [LinearOrder α] → [DecidableEq α] → Space ℂ α
  | 0, α, _, _, _ =>
    if h : Fintype.card α = 0 then
      haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
      (Diagram.nil (Fin 0) α).cls ℂ
    else 0
  | n + 1, α, _, _, _ =>
    ∑ B : Finset α with 2 ≤ B.card ∧ ∃ y ∈ B, ∀ x, y ≤ x,
      Space.relabelLegs ℂ (Equiv.sumCompl (· ∈ B))
        (Space.union ℂ (treeOn {a // a ∈ B}) (on n {a // a ∉ B}))

end circleForest

/-- The element `T_m^n` of the space `A(m)` of uni-trivalent graphs with the legs `0, …, m - 1`
modulo AS and IHX, with complex coefficients: the sum, over all ways of dividing the `m` legs into
`n` groups of at least two legs each, of the disjoint union of the elements `T` of the groups,
the element `T_j` of a group of `j` legs being placed on its legs in increasing order. The
groups are not ordered among themselves, so each configuration is counted once. There is no such
division when `m < 2n`, and then `T_m^n = 0`; and `T_m^1 = T_m`.

See more: le-murakami-ohtsuki p.18
See more: le-murakami-ohtsuki p.19
Convention: `m` is a natural number; for `n = 0`, which the source excludes, the value is the empty graph when `m = 0` and zero otherwise; the legs of a group are taken in increasing order, which fixes their cyclic order. -/
def circleForest (n m : ℕ) : Space ℂ (Fin m) :=
  circleForest.on n (Fin m)

end LMO

end
