import Canon.Jacobi.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The trees of Le, Murakami and Ohtsuki

The uni-trivalent trees `T_τ`, their combination `T_m` which behaves like a solid circle with `m`
points, and the sums `T_m^n` of disjoint unions of `n` such trees, which replace a solid circle in
the construction of the invariant of 3-manifolds.

## Main definitions

* `LMO.tree.comb τ`: the tree `T_τ`, a path between two legs with a leg hanging from each vertex.
* `LMO.tree R k`: the element `T_{k+2}` of the space of diagrams with `k + 2` legs.
* `LMO.forest.treeOn R α`: the same on any finite linearly ordered set of legs.
* `LMO.forest R n α`: the element `T_m^n` on a linearly ordered set `α` of `m` legs.
-/

noncomputable section

namespace LMO

open Jacobi

/-- The pairing of the half-edges of the tree `T_τ`: the spine runs from the leg `0` through the
vertices `0, …, k - 1` to the leg `k + 1`, entering each vertex at its half-edge `0` and leaving
it at its half-edge `2`; the half-edge `1` of the vertex `j` is joined to the leg `τ j + 1`. -/
def tree.combFun {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    HalfEdge (Fin k) (Fin (k + 2)) → HalfEdge (Fin k) (Fin (k + 2))
  | Sum.inl (j, 0) => if h : (j : ℕ) = 0 then Sum.inr 0 else Sum.inl (⟨j - 1, by omega⟩, 2)
  | Sum.inl (j, 1) => Sum.inr (τ j).castSucc.succ
  | Sum.inl (j, 2) =>
    if h : (j : ℕ) + 1 < k then Sum.inl (⟨j + 1, h⟩, 0) else Sum.inr (Fin.last (k + 1))
  | Sum.inr l =>
    if h0 : (l : ℕ) = 0 then
      if hk : 0 < k then Sum.inl (⟨0, hk⟩, 0) else Sum.inr (Fin.last (k + 1))
    else if hl : (l : ℕ) = k + 1 then
      if hk : 0 < k then Sum.inl (⟨k - 1, by omega⟩, 2) else Sum.inr 0
    else Sum.inl (τ.symm ⟨l - 1, by omega⟩, 1)

open tree

theorem combFun_inl_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    combFun τ (Sum.inl (j, 0)) =
      if h : (j : ℕ) = 0 then Sum.inr 0 else Sum.inl (⟨j - 1, by omega⟩, 2) := rfl

theorem combFun_inl_one {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    combFun τ (Sum.inl (j, 1)) = Sum.inr (τ j).castSucc.succ := rfl

theorem combFun_inl_two {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    combFun τ (Sum.inl (j, 2)) =
      if h : (j : ℕ) + 1 < k then Sum.inl (⟨j + 1, h⟩, 0) else Sum.inr (Fin.last (k + 1)) := rfl

theorem combFun_inr {k : ℕ} (τ : Equiv.Perm (Fin k)) (l : Fin (k + 2)) :
    combFun τ (Sum.inr l) =
    if h0 : (l : ℕ) = 0 then
      if hk : 0 < k then Sum.inl (⟨0, hk⟩, 0) else Sum.inr (Fin.last (k + 1))
    else if hl : (l : ℕ) = k + 1 then
      if hk : 0 < k then Sum.inl (⟨k - 1, by omega⟩, 2) else Sum.inr 0
    else Sum.inl (τ.symm ⟨l - 1, by omega⟩, 1) := rfl

theorem combFun_involutive {k : ℕ} (τ : Equiv.Perm (Fin k)) : Function.Involutive (combFun τ) := by
  intro x
  rcases x with ⟨j, i⟩ | l
  · have hj := j.isLt
    fin_cases i
    · change combFun τ (combFun τ (Sum.inl (j, 0))) = Sum.inl (j, 0)
      rw [combFun_inl_zero]
      split_ifs with h
      · rw [combFun_inr]
        simp only [Fin.val_zero, ↓reduceDIte]
        rw [dif_pos (by omega)]
        congr 2
        exact Fin.ext h.symm
      · rw [combFun_inl_two]
        simp only
        rw [dif_pos (by omega)]
        congr 2
        exact Fin.ext (by simp; omega)
    · change combFun τ (combFun τ (Sum.inl (j, 1))) = Sum.inl (j, 1)
      rw [combFun_inl_one, combFun_inr]
      have h1 : ((τ j).castSucc.succ : ℕ) = (τ j : ℕ) + 1 := by simp
      have h2 := (τ j).isLt
      rw [dif_neg (by omega), dif_neg (by omega)]
      congr 2
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by simp)
    · change combFun τ (combFun τ (Sum.inl (j, 2))) = Sum.inl (j, 2)
      rw [combFun_inl_two]
      split_ifs with h
      · rw [combFun_inl_zero]
        simp only
        rw [dif_neg (by omega)]
        congr 2
      · rw [combFun_inr]
        simp only [Fin.val_last]
        rw [dif_neg (by omega), dif_pos trivial, dif_pos (by omega)]
        congr 2
        exact Fin.ext (by simp; omega)
  · have hl := l.isLt
    rw [combFun_inr]
    split_ifs with h0 hk hl' hk'
    · rw [combFun_inl_zero, dif_pos rfl]
      congr 1
      exact Fin.ext h0.symm
    · rw [combFun_inr]
      simp only [Fin.val_last]
      rw [dif_neg (by omega), dif_pos trivial, dif_neg hk]
      congr 1
      exact Fin.ext h0.symm
    · rw [combFun_inl_two]
      simp only
      rw [dif_neg (by omega)]
      congr 1
      exact Fin.ext (by simp; omega)
    · rw [combFun_inr]
      simp only [Fin.val_zero, ↓reduceDIte]
      rw [dif_neg hk']
      congr 1
      exact Fin.ext (by simp; omega)
    · rw [combFun_inl_one]
      simp only [Equiv.apply_symm_apply]
      congr 1
      exact Fin.ext (by simp; omega)

theorem combFun_ne {k : ℕ} (τ : Equiv.Perm (Fin k)) (x : HalfEdge (Fin k) (Fin (k + 2))) :
    combFun τ x ≠ x := by
  rcases x with ⟨j, i⟩ | l
  · fin_cases i
    · change combFun τ (Sum.inl (j, 0)) ≠ Sum.inl (j, 0)
      rw [combFun_inl_zero]
      split_ifs <;> simp
    · change combFun τ (Sum.inl (j, 1)) ≠ Sum.inl (j, 1)
      rw [combFun_inl_one]
      simp
    · change combFun τ (Sum.inl (j, 2)) ≠ Sum.inl (j, 2)
      rw [combFun_inl_two]
      split_ifs <;> simp
  · rw [combFun_inr]
    split_ifs with h0 hk hl hk'
    · simp
    · intro h
      have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
      simp only [Fin.val_last] at this
      omega
    · simp
    · intro h
      have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
      simp only [Fin.val_zero] at this
      omega
    · simp

/-- The tree `T_τ` for a permutation `τ` of `k` points: a uni-trivalent tree with `k` trivalent
vertices and the legs `0, …, k + 1`. Its spine is a path from the leg `0` to the leg `k + 1`
through all the trivalent vertices, and the leg `τ j + 1` hangs from the `j`-th vertex of the
spine. At each vertex the cyclic order is: the spine towards the leg `0`, the hanging leg, the
spine towards the leg `k + 1`; this is the counterclockwise order when the spine is drawn from
left to right with the legs hanging below it, as in the source's picture. The source's tree with
`m` legs named `0, …, m - 1`, for `τ` in the symmetric group on `{1, …, m - 2}`, is the case
`k = m - 2`, with `τ` acting on `Fin k` after the shift by one. -/
def tree.comb {k : ℕ} (τ : Equiv.Perm (Fin k)) : Diagram (Fin k) (Fin (k + 2)) where
  pair := (combFun_involutive τ).toPerm
  pair_pair := combFun_involutive τ
  pair_ne := combFun_ne τ

/-- The number of descents of a permutation `τ` of `k` points: the number of `j` with
`τ (j + 1) < τ j`. -/
def tree.descents {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter fun j : Fin k => ∃ h : (j : ℕ) + 1 < k, τ ⟨j + 1, h⟩ < τ j).card

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The element `T_m` of the space of diagrams with `m = k + 2` legs: the sum over the
permutations `τ` of `k` points of the trees `T_τ` with the coefficients
`(-1) ^ r / ((k + 1) * (k choose r))`, where `r` is the number of descents of `τ`. So `T_2` is
the edge joining its two legs, and `T_3` is half the tree with one trivalent vertex.

See more: le-murakami-ohtsuki p.13
Convention: indexed by `k = m - 2`, so that the coefficient `(-1)^r / ((m - 1) * binom(m - 2, r))` reads `(-1)^r / ((k + 1) * binom(k, r))`; in the trees `T_τ` the vertices are oriented counterclockwise as the source draws them; coefficients in any commutative algebra over the rationals. -/
def tree (k : ℕ) : Space R (Fin (k + 2)) :=
  ∑ τ : Equiv.Perm (Fin k),
    algebraMap ℚ R ((-1) ^ descents τ / ((k + 1) * (k.choose (descents τ)))) • (comb τ).cls R

/-- The element `T_m` on any linearly ordered set `α` of `m` legs: the legs of `T_m` are the
points of `α` in increasing order. -/
def forest.treeOn (α : Type*) [Fintype α] [LinearOrder α] [DecidableEq α] : Space R α :=
  if h : 2 ≤ Fintype.card α then
    Space.relabelLegs R
      (Fintype.orderIsoFinOfCardEq α (show Fintype.card α = Fintype.card α - 2 + 2 by omega)).toEquiv
      (tree R (Fintype.card α - 2))
  else 0

open forest

/-- The element `T_m^n` of the space of diagrams whose legs are the points of a finite linearly
ordered set `α` with `m` points: the sum, over all ways of dividing the points of `α` into `n`
groups of at least two points each, of the disjoint union of the elements `T` on the groups,
each group in the order of its points. The groups are not ordered among themselves. The sum is
organised by the group `B` of the least point: `T_m^(n+1)` is the sum over `B` of the union of
the element `T` on `B` with `T^n` on the other points; and `T^0` is the empty graph when there is
no point and zero otherwise. So `T_m^n` is zero when `m < 2 * n`.

See more: le-murakami-ohtsuki p.18
See more: le-murakami-ohtsuki p.19
Convention: defined for any number `n` of groups, also `n = 0`, and on any finite linearly ordered set of legs; the source takes `n ≥ 1` and the points `0, …, m - 1`. -/
def forest : (n : ℕ) → (α : Type) → [Fintype α] → [LinearOrder α] → [DecidableEq α] → Space R α
  | 0, α, _, _, _ =>
    if h : Fintype.card α = 0 then
      haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
      (Diagram.nil (Fin 0) α).cls R
    else 0
  | n + 1, α, _, _, _ =>
    ∑ B ∈ (Finset.univ : Finset (Finset α)).filter
        (fun B => 2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x),
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest n {a // a ∉ B}))

end LMO

end
