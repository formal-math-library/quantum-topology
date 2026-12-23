import Canon.Lemmas.Braid.Homological.Leray.SheetBlocks
import Canon.Lemmas.Braid.Homological.Leray.StripFamily
import Mathlib.Tactic.LinearCombination

/-!
# The combinations of sheets and the lattice of the pairs of strips

Let the plane carry `n` real punctures.  This file identifies the group
`Braid.Leray.sheetKernel n` of the combinations of sheets of the Lawrence–Krammer cover over the
pairs of chambers with the lattice `Braid.Leray.stripLattice n` of the pairs of strips.

A combination of sheets is given by its blocks, one element of the group ring `Λ` of `ℤ × ℤ` for
every pair of chambers.  The conditions over the pairs of chambers in distinct strips express all
the blocks of a member of `sheetKernel n` through a family `α` indexed by the ordered pairs of
distinct strips (`Braid.Leray.familyBlocks`, `Braid.Leray.eq_familyBlocks_of_kernel`); the
remaining conditions are the three relations `familyRel₁`, `familyRel₂`, `familyRel₃` of every
strip, up to units of `Λ`.  By `Braid.Leray.pairFamily_mem_stripLattice_iff` these are the
equations of the lattice of the pairs of strips.

## Main definitions

* `Braid.Leray.familyBlocks α`: the blocks attached to a family indexed by the ordered pairs of
  strips, and `Braid.Leray.blocksFamily C`: the family read off from a family of blocks.
* `Braid.Leray.sheetToStrip`, `Braid.Leray.stripToSheet`: the two translations between
  combinations of sheets and families indexed by the pairs `k < l` of strips.

## Main results

* `Braid.Leray.exists_addEquiv_stripLattice_sheetKernel`: an additive isomorphism from
  `stripLattice n` to `sheetKernel n` that carries the multiplication by `q` to the covering
  transformation `q` and the multiplication by `t` to the opposite of the covering
  transformation `t`.
-/

namespace Braid

namespace Leray

variable {n : ℕ}

/-- For distinct `k` and `l`, the indicator of `l ≤ k` is the indicator of `l < k`. -/
theorem ite_le_eq_ite_lt {k l : Fin (n + 1)} (h : k ≠ l) :
    (if l ≤ k then (1 : ℤ) else 0) = if l < k then 1 else 0 := by
  by_cases h1 : l < k
  · rw [if_pos h1, if_pos h1.le]
  · rw [if_neg h1, if_neg fun h2 => h1 (lt_of_le_of_ne h2 (Ne.symm h))]

variable (α : Fin (n + 1) → Fin (n + 1) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The family of blocks, indexed by the pairs of chambers, attached to a family `α` indexed by
the ordered pairs of strips.  Over two chambers in distinct strips `k` and `l` the block is
`α k l` times `q ^ (l - n)`, `-1`, `-q ^ (l - k)` or `q ^ (n - k)`, according to the half planes
of the two chambers (upper and upper, upper and lower, lower and upper, lower and lower).  Over
two chambers of the same strip `k`, with `b` the sum of the `α k j`, the blocks are `b` (upper and
lower), the sum of the `q ^ (j - k) α k j` with the terms `j < k` divided by `t` (lower and upper),
and `-q ^ (k - n)`, `-q ^ (n - k)` times the image of `b` under `t ↦ 1` (upper and upper, lower
and lower). -/
noncomputable def familyBlocks (γ δ : Chamber n) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  match γ.1, δ.1 with
  | true, true =>
    if γ.2 = δ.2 then -(monomial (-((n : ℤ) - γ.2)) 0 * evalT (∑ j, α γ.2 j))
    else monomial (-((n : ℤ) - δ.2)) 0 * α γ.2 δ.2
  | true, false => if γ.2 = δ.2 then ∑ j, α γ.2 j else -α γ.2 δ.2
  | false, true =>
    if γ.2 = δ.2 then
      ∑ j : Fin (n + 1), monomial ((j : ℤ) - γ.2) (if j < γ.2 then -1 else 0) * α γ.2 j
    else -(monomial ((δ.2 : ℤ) - γ.2) 0 * α γ.2 δ.2)
  | false, false =>
    if γ.2 = δ.2 then -(monomial ((n : ℤ) - γ.2) 0 * evalT (∑ j, α γ.2 j))
    else monomial ((n : ℤ) - γ.2) 0 * α γ.2 δ.2

/-- The block of `familyBlocks α` over the upper chambers of the strips `k` and `l` is, for `k ≠ l`,
`q ^ (l - n) * α k l`; for `k = l` it is `-q ^ (k - n)` times the image under `t ↦ 1` of the sum of
the `α k j`. -/
theorem familyBlocks_true_true (k l : Fin (n + 1)) :
    familyBlocks α (true, k) (true, l) =
      if k = l then -(monomial (-((n : ℤ) - k)) 0 * evalT (∑ j, α k j))
      else monomial (-((n : ℤ) - l)) 0 * α k l :=
  rfl

/-- The block of `familyBlocks α` over the upper chamber of the strip `k` and the lower chamber of
the strip `l` is `-α k l` for `k ≠ l`; for `k = l` it is the sum of the `α k j`. -/
theorem familyBlocks_true_false (k l : Fin (n + 1)) :
    familyBlocks α (true, k) (false, l) = if k = l then ∑ j, α k j else -α k l :=
  rfl

/-- The block of `familyBlocks α` over the lower chamber of the strip `k` and the upper chamber of
the strip `l` is `-q ^ (l - k) * α k l` for `k ≠ l`; for `k = l` it is the sum over `j` of the terms
`q ^ (j - k) * α k j`, those with `j < k` divided by `t`. -/
theorem familyBlocks_false_true (k l : Fin (n + 1)) :
    familyBlocks α (false, k) (true, l) =
      if k = l then ∑ j : Fin (n + 1), monomial ((j : ℤ) - k) (if j < k then -1 else 0) * α k j
      else -(monomial ((l : ℤ) - k) 0 * α k l) :=
  rfl

/-- The block of `familyBlocks α` over the lower chambers of the strips `k` and `l` is, for `k ≠ l`,
`q ^ (n - k) * α k l`; for `k = l` it is `-q ^ (n - k)` times the image under `t ↦ 1` of the sum of
the `α k j`. -/
theorem familyBlocks_false_false (k l : Fin (n + 1)) :
    familyBlocks α (false, k) (false, l) =
      if k = l then -(monomial ((n : ℤ) - k) 0 * evalT (∑ j, α k j))
      else monomial ((n : ℤ) - k) 0 * α k l :=
  rfl

/-- For `k ≠ l`, the block of `stripDefect (familyBlocks α)` over the upper chamber of the strip `k`
and the strip `l` is zero. -/
theorem stripDefect_familyBlocks_true_of_ne {k l : Fin (n + 1)} (hkl : k ≠ l) :
    stripDefect (familyBlocks α) (true, k) l = 0 := by
  rw [stripDefect_of_ne _ true hkl, familyBlocks_true_true, familyBlocks_true_false, if_neg hkl,
    if_neg hkl, mul_neg, add_neg_cancel]

/-- For `k ≠ l`, the block of `stripDefect (familyBlocks α)` over the lower chamber of the strip `k`
and the strip `l` is zero. -/
theorem stripDefect_familyBlocks_false_of_ne {k l : Fin (n + 1)} (hkl : k ≠ l) :
    stripDefect (familyBlocks α) (false, k) l = 0 := by
  rw [stripDefect_of_ne _ false hkl, familyBlocks_false_true, familyBlocks_false_false,
    if_neg hkl, if_neg hkl,
    monomial_mul_monomial_mul_of_eq (a'' := (l : ℤ) - k) (m'' := 0) (by ring) (by ring),
    neg_add_cancel]

/-- The block of `stripDefect (familyBlocks α)` over the upper chamber of the strip `k` and the
strip `k` itself is zero. -/
theorem stripDefect_familyBlocks_true_self (k : Fin (n + 1)) :
    stripDefect (familyBlocks α) (true, k) k = 0 := by
  rw [stripDefect_self, familyBlocks_true_true, familyBlocks_true_false, if_pos rfl, if_pos rfl,
    map_add, map_neg, map_mul, map_mul, evalT_monomial, evalT_evalT, neg_add_cancel]

/-- The block of `stripDefect (familyBlocks α)` over the lower chamber of the strip `k` and the
strip `k` itself is `-familyRel₃ α k`. -/
theorem stripDefect_familyBlocks_false_self (k : Fin (n + 1)) :
    stripDefect (familyBlocks α) (false, k) k = -familyRel₃ α k := by
  rw [stripDefect_self, familyBlocks_false_true, familyBlocks_false_false, if_pos rfl, if_pos rfl,
    familyRel₃]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, map_add, map_neg, map_sub, map_mul,
    map_sum, evalT_monomial, evalT_evalT, mul_neg, monomial_neg_mul_cancel]
  ring1

/-- If `α` vanishes on the diagonal, the block of `halfDefect (familyBlocks α)` over the upper
chamber of the strip `k` and the upper half plane is `-q ^ (k - n) * familyRel₃ α k`. -/
theorem halfDefect_familyBlocks_true_true (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (familyBlocks α) (true, k) true =
      -(monomial (-((n : ℤ) - k)) 0 * familyRel₃ α k) := by
  rw [halfDefect_true_true]
  simp only [familyBlocks_true_true]
  rw [sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) => monomial (-((n : ℤ) - l)) 0 * α k l)
    (by simp only [hα, mul_zero]), familyRel₃]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, map_add, map_neg, map_sub, map_mul,
    map_sum, evalT_monomial, evalT_evalT]
  have e : monomial (-((n : ℤ) - k)) 0 *
      ∑ l : Fin (n + 1), monomial ((l : ℤ) - k) 0 * evalT (α k l) =
      ∑ l : Fin (n + 1), monomial (-((n : ℤ) - l)) 0 * evalT (α k l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => monomial_mul_monomial_mul_of_eq (by ring) (by ring) _
  rw [← e]
  ring1

/-- If `α` vanishes on the diagonal, the block of `halfDefect (familyBlocks α)` over the upper
chamber of the strip `k` and the lower half plane is zero. -/
theorem halfDefect_familyBlocks_true_false (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (familyBlocks α) (true, k) false = 0 := by
  rw [halfDefect_true_false]
  simp only [familyBlocks_true_false]
  rw [sum_ite_eq_add_sum k _ (fun l => -α k l) (by simp only [hα, neg_zero]),
    Finset.sum_neg_distrib, add_neg_cancel]

/-- If `α` vanishes on the diagonal, the block of `halfDefect (familyBlocks α)` over the lower
chamber of the strip `k` and the upper half plane is zero. -/
theorem halfDefect_familyBlocks_false_true (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (familyBlocks α) (false, k) true = 0 := by
  rw [halfDefect_false_true]
  have hterm : ∀ l : Fin (n + 1),
      monomial 0 (if l < k then -1 else 0) * familyBlocks α (false, k) (true, l) =
        if k = l then
          ∑ j : Fin (n + 1), monomial ((j : ℤ) - k) (if j < k then -1 else 0) * α k j
        else -(monomial ((l : ℤ) - k) (if l < k then -1 else 0) * α k l) := by
    intro l
    rw [familyBlocks_false_true]
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, if_pos rfl, if_neg (lt_irrefl k), monomial_zero_zero, one_mul]
    · rw [if_neg h, if_neg h, mul_neg, monomial_mul_monomial_mul, zero_add, add_zero]
  simp only [hterm]
  rw [sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) =>
    -(monomial ((l : ℤ) - k) (if l < k then -1 else 0) * α k l))
    (by simp only [hα, mul_zero, neg_zero]), Finset.sum_neg_distrib, add_neg_cancel]

/-- If `α` vanishes on the diagonal, the block of `halfDefect (familyBlocks α)` over the lower
chamber of the strip `k` and the lower half plane is zero. -/
theorem halfDefect_familyBlocks_false_false (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (familyBlocks α) (false, k) false = 0 := by
  rw [halfDefect_false_false]
  simp only [familyBlocks_false_false]
  rw [sum_ite_eq_add_sum k _ (fun l => monomial ((n : ℤ) - k) 0 * α k l)
    (by simp only [hα, mul_zero]), ← Finset.mul_sum, map_add, map_neg, map_mul, map_mul,
    evalT_monomial, evalT_evalT, neg_add_cancel]

/-- For `k ≠ l`, the block of `stripDefect (swapBlocks (familyBlocks α))` over the upper chamber of
the strip `k` and the strip `l` is zero. -/
theorem stripDefect_swapBlocks_familyBlocks_true_of_ne {k l : Fin (n + 1)} (hkl : k ≠ l) :
    stripDefect (swapBlocks (familyBlocks α)) (true, k) l = 0 := by
  rw [stripDefect_of_ne _ true hkl, swapBlocks_true_true, swapBlocks_true_false,
    familyBlocks_true_true, familyBlocks_false_true, if_neg (Ne.symm hkl), if_neg (Ne.symm hkl),
    ite_le_eq_ite_lt hkl]
  simp only [mul_neg, monomial_mul_monomial_mul]
  ring_nf

/-- For `k ≠ l`, the block of `stripDefect (swapBlocks (familyBlocks α))` over the lower chamber of
the strip `k` and the strip `l` is zero. -/
theorem stripDefect_swapBlocks_familyBlocks_false_of_ne {k l : Fin (n + 1)} (hkl : k ≠ l) :
    stripDefect (swapBlocks (familyBlocks α)) (false, k) l = 0 := by
  rw [stripDefect_of_ne _ false hkl, swapBlocks_false_true, swapBlocks_false_false,
    familyBlocks_true_false, familyBlocks_false_false, if_neg (Ne.symm hkl),
    if_neg (Ne.symm hkl)]
  simp only [mul_neg, monomial_mul_monomial_mul]
  ring_nf

/-- The block of `stripDefect (swapBlocks (familyBlocks α))` over the upper chamber of the strip `k`
and the strip `k` itself is `-q ^ (k - n) * familyRel₃ α k`. -/
theorem stripDefect_swapBlocks_familyBlocks_true_self (k : Fin (n + 1)) :
    stripDefect (swapBlocks (familyBlocks α)) (true, k) k =
      -(monomial (-((n : ℤ) - k)) 0 * familyRel₃ α k) := by
  rw [stripDefect_self, swapBlocks_true_true, swapBlocks_true_false, familyBlocks_true_true,
    familyBlocks_false_true, if_pos rfl, if_pos rfl, if_neg (lt_irrefl k), if_pos le_rfl,
    familyRel₃]
  simp only [monomial_zero_zero, one_mul, sub_mul, Finset.sum_sub_distrib, map_add, map_neg,
    map_sub, map_mul, map_sum, evalT_monomial, evalT_evalT]
  ring1

/-- The block of `stripDefect (swapBlocks (familyBlocks α))` over the lower chamber of the strip `k`
and the strip `k` itself is zero. -/
theorem stripDefect_swapBlocks_familyBlocks_false_self (k : Fin (n + 1)) :
    stripDefect (swapBlocks (familyBlocks α)) (false, k) k = 0 := by
  rw [stripDefect_self, swapBlocks_false_true, swapBlocks_false_false, familyBlocks_true_false,
    familyBlocks_false_false, if_pos rfl, if_pos rfl, if_neg (lt_irrefl k)]
  simp only [monomial_zero_zero, one_mul, map_add, map_neg, evalT_evalT, mul_neg,
    monomial_neg_mul_cancel, add_neg_cancel]

/-- If `α` vanishes on the diagonal, the block of `halfDefect (swapBlocks (familyBlocks α))` over
the upper chamber of the strip `k` and the upper half plane is `-q ^ (k - n)` times the image of
`familyRel₁ α k` under `t ↦ 1`. -/
theorem halfDefect_swapBlocks_familyBlocks_true_true (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (swapBlocks (familyBlocks α)) (true, k) true =
      -(monomial (-((n : ℤ) - k)) 0 * evalT (familyRel₁ α k)) := by
  rw [halfDefect_true_true]
  have hterm : ∀ l : Fin (n + 1), swapBlocks (familyBlocks α) (true, k) (true, l) =
      if k = l then -(monomial (-((n : ℤ) - k)) 0 * evalT (∑ j, α k j))
      else monomial (-((n : ℤ) - k)) (if l < k then 1 else 0) * α l k := by
    intro l
    rw [swapBlocks_true_true, familyBlocks_true_true]
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, if_pos rfl, if_neg (lt_irrefl k), monomial_zero_zero, one_mul]
    · rw [if_neg (Ne.symm h), if_neg h, monomial_mul_monomial_mul, zero_add, add_zero]
  simp only [hterm]
  rw [sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) =>
    monomial (-((n : ℤ) - k)) (if l < k then 1 else 0) * α l k) (by simp only [hα, mul_zero]),
    familyRel₁]
  simp only [Finset.sum_sub_distrib, map_add, map_neg, map_sub, map_mul, map_sum, evalT_monomial,
    evalT_evalT]
  rw [← Finset.mul_sum]
  ring1

/-- If `α` vanishes on the diagonal, the block of `halfDefect (swapBlocks (familyBlocks α))` over
the upper chamber of the strip `k` and the lower half plane is `t * familyRel₂ α k`. -/
theorem halfDefect_swapBlocks_familyBlocks_true_false (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (swapBlocks (familyBlocks α)) (true, k) false = monomial 0 1 * familyRel₂ α k := by
  rw [halfDefect_true_false]
  have hterm : ∀ l : Fin (n + 1), swapBlocks (familyBlocks α) (true, k) (false, l) =
      if k = l then
        monomial 0 1 *
          ∑ j : Fin (n + 1), monomial ((j : ℤ) - k) (if j < k then -1 else 0) * α k j
      else -(monomial 0 1 * (monomial ((k : ℤ) - l) (if k < l then -1 else 0) * α l k)) := by
    intro l
    rw [swapBlocks_true_false, familyBlocks_false_true]
    rcases lt_trichotomy k l with h | h | h
    · rw [if_neg (not_le.2 h), if_neg h.ne', if_neg h.ne, if_pos h, mul_neg,
        monomial_mul_monomial_mul, monomial_mul_monomial_mul, add_zero, add_neg_cancel]
    · subst h
      rw [if_pos le_rfl, if_pos rfl, if_pos rfl]
    · rw [if_pos h.le, if_neg h.ne, if_neg h.ne', if_neg (not_lt.2 h.le), mul_neg]
  simp only [hterm]
  rw [sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) =>
    -(monomial 0 1 * (monomial ((k : ℤ) - l) (if k < l then -1 else 0) * α l k)))
    (by simp only [hα, mul_zero, neg_zero]), familyRel₂, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_sub, ← sub_eq_add_neg]

/-- If `α` vanishes on the diagonal, the block of `halfDefect (swapBlocks (familyBlocks α))` over
the lower chamber of the strip `k` and the upper half plane is `familyRel₁ α k`. -/
theorem halfDefect_swapBlocks_familyBlocks_false_true (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (swapBlocks (familyBlocks α)) (false, k) true = familyRel₁ α k := by
  rw [halfDefect_false_true]
  have hterm : ∀ l : Fin (n + 1),
      monomial 0 (if l < k then -1 else 0) * swapBlocks (familyBlocks α) (false, k) (true, l) =
        if k = l then ∑ j, α k j else -α l k := by
    intro l
    have e : (if l < k then (-1 : ℤ) else 0) + (if l < k then 1 else 0) = 0 := by
      split_ifs <;> norm_num
    rw [swapBlocks_false_true, familyBlocks_true_false, monomial_mul_monomial_mul, e, add_zero,
      monomial_zero_zero, one_mul]
    by_cases h : k = l
    · subst h
      rw [if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  simp only [hterm]
  rw [sum_ite_eq_add_sum k _ (fun l => -α l k) (by simp only [hα, neg_zero]), familyRel₁,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- If `α` vanishes on the diagonal, the block of `halfDefect (swapBlocks (familyBlocks α))` over
the lower chamber of the strip `k` and the lower half plane is `-q ^ (n - k)` times the sum of
`familyRel₃ α k` and `evalT (familyRel₂ α k)`. -/
theorem halfDefect_swapBlocks_familyBlocks_false_false (hα : ∀ k, α k k = 0) (k : Fin (n + 1)) :
    halfDefect (swapBlocks (familyBlocks α)) (false, k) false =
      -(monomial ((n : ℤ) - k) 0 * (familyRel₃ α k + evalT (familyRel₂ α k))) := by
  rw [halfDefect_false_false]
  have hterm : ∀ l : Fin (n + 1), swapBlocks (familyBlocks α) (false, k) (false, l) =
      if k = l then -(monomial ((n : ℤ) - k) 0 * evalT (∑ j, α k j))
      else monomial ((n : ℤ) - l) (if l < k then 1 else 0) * α l k := by
    intro l
    rw [swapBlocks_false_false, familyBlocks_false_false]
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, if_pos rfl, if_neg (lt_irrefl k), monomial_zero_zero, one_mul]
    · rw [if_neg (Ne.symm h), if_neg h, monomial_mul_monomial_mul, zero_add, add_zero]
  simp only [hterm]
  rw [sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) =>
    monomial ((n : ℤ) - l) (if l < k then 1 else 0) * α l k) (by simp only [hα, mul_zero]),
    familyRel₃, familyRel₂]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, map_add, map_neg, map_sub, map_mul,
    map_sum, evalT_monomial, evalT_evalT]
  have e : monomial ((n : ℤ) - k) 0 *
      ∑ l : Fin (n + 1), monomial ((k : ℤ) - l) 0 * evalT (α l k) =
      ∑ l : Fin (n + 1), monomial ((n : ℤ) - l) 0 * evalT (α l k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => monomial_mul_monomial_mul_of_eq (by ring) (by ring) _
  rw [← e]
  ring1

/-- The blocks of a family that vanishes on the diagonal and satisfies the three relations
satisfy the conditions that define `sheetKernel n`. -/
theorem familyBlocks_kernel (hα : ∀ k, α k k = 0)
    (h : ∀ k, familyRel₁ α k = 0 ∧ familyRel₂ α k = 0 ∧ familyRel₃ α k = 0) :
    (∀ γ, evalT (familyBlocks α γ γ) = familyBlocks α γ γ) ∧
      (∀ γ h, halfDefect (familyBlocks α) γ h = 0) ∧
      (∀ γ l, stripDefect (familyBlocks α) γ l = 0) ∧
      (∀ γ h, halfDefect (swapBlocks (familyBlocks α)) γ h = 0) ∧
      ∀ γ l, stripDefect (swapBlocks (familyBlocks α)) γ l = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ε, k⟩
    cases ε
    · rw [familyBlocks_false_false, if_pos rfl, map_neg, map_mul, evalT_monomial, evalT_evalT]
    · rw [familyBlocks_true_true, if_pos rfl, map_neg, map_mul, evalT_monomial, evalT_evalT]
  · rintro ⟨ε, k⟩ h'
    cases ε <;> cases h'
    · exact halfDefect_familyBlocks_false_false α hα k
    · exact halfDefect_familyBlocks_false_true α hα k
    · exact halfDefect_familyBlocks_true_false α hα k
    · rw [halfDefect_familyBlocks_true_true α hα k, (h k).2.2, mul_zero, neg_zero]
  · rintro ⟨ε, k⟩ l
    by_cases hkl : k = l
    · subst hkl
      cases ε
      · rw [stripDefect_familyBlocks_false_self, (h k).2.2, neg_zero]
      · exact stripDefect_familyBlocks_true_self α k
    · cases ε
      · exact stripDefect_familyBlocks_false_of_ne α hkl
      · exact stripDefect_familyBlocks_true_of_ne α hkl
  · rintro ⟨ε, k⟩ h'
    cases ε <;> cases h'
    · rw [halfDefect_swapBlocks_familyBlocks_false_false α hα k, (h k).2.2, (h k).2.1, map_zero,
        add_zero, mul_zero, neg_zero]
    · rw [halfDefect_swapBlocks_familyBlocks_false_true α hα k, (h k).1]
    · rw [halfDefect_swapBlocks_familyBlocks_true_false α hα k, (h k).2.1, mul_zero]
    · rw [halfDefect_swapBlocks_familyBlocks_true_true α hα k, (h k).1, map_zero, mul_zero,
        neg_zero]
  · rintro ⟨ε, k⟩ l
    by_cases hkl : k = l
    · subst hkl
      cases ε
      · exact stripDefect_swapBlocks_familyBlocks_false_self α k
      · rw [stripDefect_swapBlocks_familyBlocks_true_self, (h k).2.2, mul_zero, neg_zero]
    · cases ε
      · exact stripDefect_swapBlocks_familyBlocks_false_of_ne α hkl
      · exact stripDefect_swapBlocks_familyBlocks_true_of_ne α hkl

section Kernel

variable (C : Chamber n → Chamber n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The family indexed by the ordered pairs of strips read off from a family of blocks: the
opposite of the block over the upper chamber of the strip `k` and the lower chamber of the strip
`l`, and `0` for `k = l`. -/
noncomputable def blocksFamily (k l : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  if k = l then 0 else -C (true, k) (false, l)

/-- The family read off from a family of blocks vanishes on the diagonal. -/
theorem blocksFamily_self (k : Fin (n + 1)) : blocksFamily C k k = 0 :=
  if_pos rfl

/-- If `α` vanishes on the diagonal, the family read off from the blocks `familyBlocks α` is `α`. -/
theorem blocksFamily_familyBlocks (hα : ∀ k, α k k = 0) : blocksFamily (familyBlocks α) = α := by
  funext k l
  rw [blocksFamily, familyBlocks_true_false]
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, hα]
  · rw [if_neg h, if_neg h, neg_neg]

/-- A family of blocks that satisfies the conditions that define `sheetKernel n` is the family
of blocks of the family read off from it. -/
theorem eq_familyBlocks_of_kernel (hV : ∀ γ, evalT (C γ γ) = C γ γ)
    (hH : ∀ γ h, halfDefect C γ h = 0) (hS : ∀ γ l, stripDefect C γ l = 0)
    (hS' : ∀ γ l, stripDefect (swapBlocks C) γ l = 0) :
    C = familyBlocks (blocksFamily C) := by
  have htf : ∀ k l : Fin (n + 1), k ≠ l → C (true, k) (false, l) = -blocksFamily C k l := by
    intro k l hkl
    rw [blocksFamily, if_neg hkl, neg_neg]
  have htt : ∀ k l : Fin (n + 1), k ≠ l →
      C (true, k) (true, l) = monomial (-((n : ℤ) - l)) 0 * blocksFamily C k l := by
    intro k l hkl
    have h := hS (true, k) l
    rw [stripDefect_of_ne C true hkl, htf k l hkl] at h
    linear_combination h
  have hft : ∀ k l : Fin (n + 1), k ≠ l →
      C (false, k) (true, l) = -(monomial ((l : ℤ) - k) 0 * blocksFamily C k l) := by
    intro k l hkl
    have h := hS' (true, l) k
    rw [stripDefect_of_ne _ true (Ne.symm hkl), swapBlocks_true_true, swapBlocks_true_false,
      ite_le_eq_ite_lt (Ne.symm hkl), htt k l hkl] at h
    have key : monomial ((l : ℤ) - k) 0 * blocksFamily C k l + C (false, k) (true, l) = 0 := by
      have h2 := congrArg
        (fun y => monomial ((n : ℤ) - k) (-(if k < l then (1 : ℤ) else 0)) * y) h
      simp only [mul_zero] at h2
      rw [← h2]
      simp only [mul_add, monomial_mul_monomial_mul]
      ring_nf
      simp only [monomial_zero_zero, mul_one]
    linear_combination key
  have hff : ∀ k l : Fin (n + 1), k ≠ l →
      C (false, k) (false, l) = monomial ((n : ℤ) - k) 0 * blocksFamily C k l := by
    intro k l hkl
    have h := hS (false, k) l
    rw [stripDefect_of_ne C false hkl, hft k l hkl] at h
    have key : -(monomial ((n : ℤ) - k) 0 * blocksFamily C k l) + C (false, k) (false, l) = 0 := by
      have h2 := congrArg (fun y => monomial ((n : ℤ) - l) 0 * y) h
      simp only [mul_zero] at h2
      rw [← h2]
      simp only [mul_add, mul_neg, monomial_mul_monomial_mul]
      ring_nf
      simp only [monomial_zero_zero, mul_one]
    linear_combination key
  have htfd : ∀ k : Fin (n + 1), C (true, k) (false, k) = ∑ j, blocksFamily C k j := by
    intro k
    have h := hH (true, k) false
    have hterm : ∀ l : Fin (n + 1), C (true, k) (false, l) =
        if k = l then C (true, k) (false, k) else -blocksFamily C k l := by
      intro l
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl]
      · rw [if_neg hkl, htf k l hkl]
    rw [halfDefect_true_false, Finset.sum_congr rfl fun l _ => hterm l,
      sum_ite_eq_add_sum k _ (fun l => -blocksFamily C k l)
        (by simp only [blocksFamily_self, neg_zero]), Finset.sum_neg_distrib] at h
    linear_combination h
  have hftd : ∀ k : Fin (n + 1), C (false, k) (true, k) =
      ∑ j : Fin (n + 1),
        monomial ((j : ℤ) - k) (if j < k then -1 else 0) * blocksFamily C k j := by
    intro k
    have h := hH (false, k) true
    have hterm : ∀ l : Fin (n + 1),
        monomial 0 (if l < k then -1 else 0) * C (false, k) (true, l) =
          if k = l then C (false, k) (true, k)
          else -(monomial ((l : ℤ) - k) (if l < k then -1 else 0) * blocksFamily C k l) := by
      intro l
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl, if_neg (lt_irrefl k), monomial_zero_zero, one_mul]
      · rw [if_neg hkl, hft k l hkl, mul_neg, monomial_mul_monomial_mul, zero_add, add_zero]
    rw [halfDefect_false_true, Finset.sum_congr rfl fun l _ => hterm l,
      sum_ite_eq_add_sum k _ (fun l : Fin (n + 1) =>
        -(monomial ((l : ℤ) - k) (if l < k then -1 else 0) * blocksFamily C k l))
        (by simp only [blocksFamily_self, mul_zero, neg_zero]), Finset.sum_neg_distrib] at h
    linear_combination h
  have httd : ∀ k : Fin (n + 1), C (true, k) (true, k) =
      -(monomial (-((n : ℤ) - k)) 0 * evalT (∑ j, blocksFamily C k j)) := by
    intro k
    have h := hS (true, k) k
    rw [stripDefect_self, map_add, map_mul, evalT_monomial, hV, htfd k] at h
    linear_combination h
  have hffd : ∀ k : Fin (n + 1), C (false, k) (false, k) =
      -(monomial ((n : ℤ) - k) 0 * evalT (∑ j, blocksFamily C k j)) := by
    intro k
    have h := hS' (false, k) k
    rw [stripDefect_self, swapBlocks_false_true, swapBlocks_false_false, if_neg (lt_irrefl k),
      monomial_zero_zero, one_mul, one_mul, map_add, map_mul, evalT_monomial, hV, htfd k] at h
    have key : monomial ((n : ℤ) - k) 0 * evalT (∑ j, blocksFamily C k j) +
        C (false, k) (false, k) = 0 := by
      have h2 := congrArg (fun y => monomial ((n : ℤ) - k) 0 * y) h
      simp only [mul_zero] at h2
      rw [← h2, mul_add, monomial_mul_monomial_mul, add_neg_cancel, add_zero, monomial_zero_zero,
        one_mul]
    linear_combination key
  funext γ δ
  obtain ⟨ε, k⟩ := γ
  obtain ⟨ε', l⟩ := δ
  by_cases hkl : k = l
  · subst hkl
    cases ε <;> cases ε'
    · rw [familyBlocks_false_false, if_pos rfl]
      exact hffd k
    · rw [familyBlocks_false_true, if_pos rfl]
      exact hftd k
    · rw [familyBlocks_true_false, if_pos rfl]
      exact htfd k
    · rw [familyBlocks_true_true, if_pos rfl]
      exact httd k
  · cases ε <;> cases ε'
    · rw [familyBlocks_false_false, if_neg hkl]
      exact hff k l hkl
    · rw [familyBlocks_false_true, if_neg hkl]
      exact hft k l hkl
    · rw [familyBlocks_true_false, if_neg hkl]
      exact htf k l hkl
    · rw [familyBlocks_true_true, if_neg hkl]
      exact htt k l hkl

/-- The family read off from a family of blocks that satisfies the conditions that define
`sheetKernel n` satisfies the three relations. -/
theorem familyRel_blocksFamily_of_kernel (hV : ∀ γ, evalT (C γ γ) = C γ γ)
    (hH : ∀ γ h, halfDefect C γ h = 0) (hS : ∀ γ l, stripDefect C γ l = 0)
    (hH' : ∀ γ h, halfDefect (swapBlocks C) γ h = 0)
    (hS' : ∀ γ l, stripDefect (swapBlocks C) γ l = 0) (k : Fin (n + 1)) :
    familyRel₁ (blocksFamily C) k = 0 ∧ familyRel₂ (blocksFamily C) k = 0 ∧
      familyRel₃ (blocksFamily C) k = 0 := by
  have hC := eq_familyBlocks_of_kernel C hV hH hS hS'
  have hα : ∀ k, blocksFamily C k k = 0 := blocksFamily_self C
  refine ⟨?_, ?_, ?_⟩
  · have h := hH' (false, k) true
    rw [hC, halfDefect_swapBlocks_familyBlocks_false_true _ hα] at h
    exact h
  · have h := hH' (true, k) false
    rw [hC, halfDefect_swapBlocks_familyBlocks_true_false _ hα] at h
    exact (monomial_mul_eq_zero_iff _ _ _).1 h
  · have h := hH (true, k) true
    rw [hC, halfDefect_familyBlocks_true_true _ hα, neg_eq_zero] at h
    exact (monomial_mul_eq_zero_iff _ _ _).1 h

end Kernel

/-- The family indexed by the pairs `k < l` of strips attached to a combination of sheets. -/
noncomputable def sheetToStrip (c : Sheet n →₀ ℤ) :
    StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  pairFamily (blocksFamily (blocks c))

/-- The combination of sheets attached to a family indexed by the pairs `k < l` of strips. -/
noncomputable def stripToSheet (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    Sheet n →₀ ℤ :=
  ofBlocks (familyBlocks (orderedFamily x))

/-- The family attached to a combination of sheets in `sheetKernel n` lies in the lattice
`stripLattice n`. -/
theorem sheetToStrip_mem {c : Sheet n →₀ ℤ} (hc : c ∈ sheetKernel n) :
    sheetToStrip c ∈ stripLattice n := by
  obtain ⟨hV, hH, hS, hH', hS'⟩ := (mem_sheetKernel_iff c).1 hc
  exact (pairFamily_mem_stripLattice_iff _).2 (familyRel_blocksFamily_of_kernel _ hV hH hS hH' hS')

/-- The combination of sheets attached to a family in the lattice `stripLattice n` lies in
`sheetKernel n`. -/
theorem stripToSheet_mem {x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))}
    (hx : x ∈ stripLattice n) : stripToSheet x ∈ sheetKernel n := by
  rw [mem_sheetKernel_iff, stripToSheet, blocks_ofBlocks]
  refine familyBlocks_kernel _ (orderedFamily_self x)
    ((pairFamily_mem_stripLattice_iff _).1 ?_)
  rw [pairFamily_orderedFamily]
  exact hx

/-- The family attached to the combination of sheets attached to a family `x` is `x`. -/
theorem sheetToStrip_stripToSheet (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    sheetToStrip (stripToSheet x) = x := by
  rw [sheetToStrip, stripToSheet, blocks_ofBlocks,
    blocksFamily_familyBlocks _ (orderedFamily_self x), pairFamily_orderedFamily]

/-- A combination of sheets in `sheetKernel n` is the combination attached to the family attached to
it. -/
theorem stripToSheet_sheetToStrip {c : Sheet n →₀ ℤ} (hc : c ∈ sheetKernel n) :
    stripToSheet (sheetToStrip c) = c := by
  obtain ⟨hV, hH, hS, -, hS'⟩ := (mem_sheetKernel_iff c).1 hc
  have h1 : orderedFamily (pairFamily (blocksFamily (blocks c))) = blocksFamily (blocks c) := by
    funext k l
    by_cases h : k = l
    · subst h
      rw [orderedFamily_self, blocksFamily_self]
    · exact orderedFamily_pairFamily _ h
  rw [stripToSheet, sheetToStrip, h1, ← eq_familyBlocks_of_kernel _ hV hH hS hS', ofBlocks_blocks]

/-- The map `sheetToStrip` is additive. -/
theorem sheetToStrip_add (c d : Sheet n →₀ ℤ) :
    sheetToStrip (c + d) = sheetToStrip c + sheetToStrip d := by
  unfold sheetToStrip
  rw [← pairFamily_add]
  congr 1
  funext k l
  simp only [blocksFamily, Pi.add_apply, blocks_add]
  split_ifs
  · rw [add_zero]
  · rw [neg_add]

/-- The map `sheetToStrip` sends the opposite of a combination to the opposite of its family. -/
theorem sheetToStrip_neg (c : Sheet n →₀ ℤ) : sheetToStrip (-c) = -sheetToStrip c :=
  map_neg (AddMonoidHom.mk' sheetToStrip sheetToStrip_add) c

/-- The family attached to the image of a combination of sheets under `Sheet.shift` is `q` times the
family attached to the combination. -/
theorem sheetToStrip_mapDomain_shift (c : Sheet n →₀ ℤ) :
    sheetToStrip (c.mapDomain Sheet.shift) = monomial 1 0 • sheetToStrip c := by
  unfold sheetToStrip
  rw [← pairFamily_monomial_mul]
  congr 1
  funext k l
  simp only [blocksFamily, blocks_mapDomain_shift]
  split_ifs
  · rw [mul_zero]
  · rw [mul_neg]

/-- For a combination of sheets in `sheetKernel n`, the family attached to its image under
`Sheet.swap` is `-t` times the family attached to the combination. -/
theorem sheetToStrip_mapDomain_swap {c : Sheet n →₀ ℤ} (hc : c ∈ sheetKernel n) :
    sheetToStrip (c.mapDomain Sheet.swap) = -(monomial 0 1 • sheetToStrip c) := by
  obtain ⟨hV, hH, hS, -, hS'⟩ := (mem_sheetKernel_iff c).1 hc
  unfold sheetToStrip
  rw [← pairFamily_twistFamily]
  congr 1
  funext k l
  rw [blocksFamily, blocks_mapDomain_swap, swapBlocks_true_false, twistFamily]
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, blocksFamily_self, mul_zero]
  · have hC := eq_familyBlocks_of_kernel _ hV hH hS hS'
    have h2 : blocks c (false, l) (true, k) =
        -(monomial ((k : ℤ) - l) 0 * blocksFamily (blocks c) l k) := by
      conv_lhs => rw [hC]
      rw [familyBlocks_false_true, if_neg (Ne.symm h)]
    rw [if_neg h, h2, ite_le_eq_ite_lt h, mul_neg, neg_neg, monomial_mul_monomial_mul, zero_add,
      add_zero]

/-- The lattice of the pairs of strips is isomorphic to the group of the combinations of sheets
`sheetKernel n`, by an isomorphism that carries the multiplications by `q` and by `t` to the
action of the covering transformation `q` and to the opposite of the action of the covering
transformation `t`. -/
theorem exists_addEquiv_stripLattice_sheetKernel (n : ℕ) :
    ∃ Θ : stripLattice n ≃+ sheetKernel n,
      (∀ x : stripLattice n, (Θ (monomial 1 0 • x) : Sheet n →₀ ℤ) =
        (Θ x : Sheet n →₀ ℤ).mapDomain Sheet.shift) ∧
      ∀ x : stripLattice n, (Θ (monomial 0 1 • x) : Sheet n →₀ ℤ) =
        -(Θ x : Sheet n →₀ ℤ).mapDomain Sheet.swap := by
  let Ψ : sheetKernel n ≃+ stripLattice n :=
    { toFun := fun c => ⟨sheetToStrip c.1, sheetToStrip_mem c.2⟩
      invFun := fun x => ⟨stripToSheet x.1, stripToSheet_mem x.2⟩
      left_inv := fun c => Subtype.ext (stripToSheet_sheetToStrip c.2)
      right_inv := fun x => Subtype.ext (sheetToStrip_stripToSheet x.1)
      map_add' := fun c d => Subtype.ext (sheetToStrip_add c.1 d.1) }
  refine ⟨Ψ.symm, fun x => ?_, fun x => ?_⟩
  · have hmem := mapDomain_shift_mem_sheetKernel (Ψ.symm x).2
    have h1 : Ψ ⟨_, hmem⟩ = monomial 1 0 • x := by
      apply Subtype.ext
      show sheetToStrip ((Ψ.symm x : Sheet n →₀ ℤ).mapDomain Sheet.shift) =
        monomial 1 0 • (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      rw [sheetToStrip_mapDomain_shift]
      congr 1
      exact congrArg Subtype.val (Ψ.apply_symm_apply x)
    rw [← h1, Ψ.symm_apply_apply]
  · have hmem := (sheetKernel n).neg_mem (mapDomain_swap_mem_sheetKernel (Ψ.symm x).2)
    have h1 : Ψ ⟨_, hmem⟩ = monomial 0 1 • x := by
      apply Subtype.ext
      show sheetToStrip (-((Ψ.symm x : Sheet n →₀ ℤ).mapDomain Sheet.swap)) =
        monomial 0 1 • (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      rw [sheetToStrip_neg, sheetToStrip_mapDomain_swap (Ψ.symm x).2, neg_neg]
      congr 1
      exact congrArg Subtype.val (Ψ.apply_symm_apply x)
    rw [← h1, Ψ.symm_apply_apply]

/-- If the lattice of the pairs of strips is free of rank `n.choose 2`, then the group
`sheetKernel n` is isomorphic to the free module of rank `n.choose 2`, by an isomorphism with the
same two properties. -/
theorem exists_addEquiv_sheetKernel_of_linearEquiv (n : ℕ)
    (e : (Fin (n.choose 2) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) ≃ₗ[
      MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] stripLattice n) :
    ∃ Φ : (Fin (n.choose 2) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) ≃+ sheetKernel n,
      (∀ x, (Φ (monomial 1 0 • x) : Sheet n →₀ ℤ) =
        (Φ x : Sheet n →₀ ℤ).mapDomain Sheet.shift) ∧
      ∀ x, (Φ (monomial 0 1 • x) : Sheet n →₀ ℤ) =
        -(Φ x : Sheet n →₀ ℤ).mapDomain Sheet.swap := by
  obtain ⟨Θ, hq, ht⟩ := exists_addEquiv_stripLattice_sheetKernel n
  refine ⟨e.toAddEquiv.trans Θ, fun x => ?_, fun x => ?_⟩
  · show (Θ (e (monomial 1 0 • x)) : Sheet n →₀ ℤ) =
      (Θ (e x) : Sheet n →₀ ℤ).mapDomain Sheet.shift
    rw [map_smul, hq]
  · show (Θ (e (monomial 0 1 • x)) : Sheet n →₀ ℤ) =
      -(Θ (e x) : Sheet n →₀ ℤ).mapDomain Sheet.swap
    rw [map_smul, ht]

end Leray

end Braid
