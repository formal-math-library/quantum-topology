/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Alternating reflections of a bipartite graph leave the positive cone

For a bipartite graph with a positive definite form `2 v² - v A v` the reflections at the two
parts preserve the form, so an orbit is finite; an orbit that stays positive would have a positive
sum in the kernel of the form.  So some member of the orbit has a coordinate that is not positive.

## Main definitions

* `Cluster.blockForm`, `Cluster.IsDefiniteBlock`, `Cluster.blockReflect`, `Cluster.blockStep`.

## Main statements

* `Cluster.exists_iterate_blockStep_nonpos`.
-/

noncomputable section

namespace Cluster

open Finset

variable {ι : Type*} [DecidableEq ι] (a : ι → ι → ℕ) (J : Finset ι)

/-- The form `2 v² - v A v` on the block. -/
def blockForm (v : ι → ℤ) : ℤ :=
  ∑ k ∈ J, v k * (2 * v k - ∑ l ∈ J, (a l k : ℤ) * v l)

/-- The form is positive definite on the block. -/
def IsDefiniteBlock : Prop :=
  ∀ v : ι → ℤ, (∃ k ∈ J, v k ≠ 0) → 0 < blockForm a J v

/-- The reflection at the members of sign `1`. -/
def blockReflect (ε : ι → ℤ) (γ : ι → ℤ) : ι → ℤ := fun j =>
  if j ∈ J ∧ ε j = 1 then (∑ k ∈ J, (a k j : ℤ) * γ k) - γ j else γ j

/-- A reflection followed by the change of all signs. -/
def blockStep (s : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) :=
  (-s.1, blockReflect a J s.1 s.2)

variable {a J} {ε γ : ι → ℤ}

omit [DecidableEq ι] in
/-- A definite block stays definite on a subset. -/
theorem IsDefiniteBlock.mono {J' : Finset ι} (h : IsDefiniteBlock a J) (hJ : J' ⊆ J) :
    IsDefiniteBlock a J' := by
  classical
  intro v ⟨k, hk, hvk⟩
  have := h (fun l => if l ∈ J' then v l else 0) ⟨k, hJ hk, by simp [hk, hvk]⟩
  refine this.trans_eq ?_
  simp only [blockForm]
  rw [← sum_subset hJ fun l _ hl => by simp [hl]]
  refine sum_congr rfl fun l hl => ?_
  rw [if_pos hl, ← sum_subset hJ fun l _ hl => by simp [hl]]
  exact congrArg _ (congrArg _ (sum_congr rfl fun i hi => by rw [if_pos hi]))

/-- A reflection at an independent set preserves the form. -/
theorem blockForm_blockReflect (hsymm : ∀ k ∈ J, ∀ l ∈ J, a l k = a k l)
    (hind : ∀ k ∈ J, ∀ l ∈ J, ε k = 1 → ε l = 1 → a l k = 0) :
    blockForm a J (blockReflect a J ε γ) = blockForm a J γ := by
  set d : ι → ℤ := fun j => blockReflect a J ε γ j - γ j
  have hv : blockReflect a J ε γ = fun j => γ j + d j := funext fun j => by simp [d]
  have hd : ∀ k ∈ J, d k * ∑ l ∈ J, (a l k : ℤ) * d l = 0 := by
    intro k hk
    by_cases hek : ε k = 1
    · rw [sum_eq_zero fun l hl => ?_, mul_zero]
      by_cases hel : ε l = 1
      · rw [hind k hk l hl hek hel, Nat.cast_zero, zero_mul]
      · simp [d, blockReflect, hel]
    · simp [d, blockReflect, hek]
  have hcross : ∑ k ∈ J, γ k * ∑ l ∈ J, (a l k : ℤ) * d l =
      ∑ k ∈ J, d k * ∑ l ∈ J, (a l k : ℤ) * γ l := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => by rw [hsymm l hl k hk]; ring
  rw [hv]
  simp only [blockForm, mul_add, sum_add_distrib, add_mul, mul_sub, sum_sub_distrib]
  rw [hcross, sum_eq_zero hd]
  have key : ∀ k ∈ J, γ k * (2 * d k) + d k * (2 * γ k) + d k * (2 * d k) -
      2 * (d k * ∑ l ∈ J, (a l k : ℤ) * γ l) = 0 := by
    intro k hk
    by_cases hek : ε k = 1
    · simp only [d, blockReflect, hk, hek, and_self, if_true]
      ring
    · simp [d, blockReflect, hek]
  have := sum_eq_zero key
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at this
  linear_combination this

/-- A positive definite form bounds the coordinates. -/
theorem exists_bound_of_isDefiniteBlock (hsymm : ∀ k ∈ J, ∀ l ∈ J, a l k = a k l)
    (h : IsDefiniteBlock a J) (c : ℤ) :
    ∃ b : J → ℤ, ∀ v : ι → ℤ, blockForm a J v ≤ c → ∀ k : J, |v k| ≤ b k := by
  set M : Matrix J J ℤ := Matrix.of fun k l => (if k = l then 2 else 0) - (a l k : ℤ) with hM
  let q : (J → ℤ) → ℤ := fun w => dotProduct w (M.mulVec w)
  have hq : ∀ v : ι → ℤ, q (fun k => v k) = blockForm a J v := fun v => by
    simp only [q, dotProduct, Matrix.mulVec, hM, Matrix.of_apply, blockForm, sub_mul,
      sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [← sum_coe_sort J fun k => v k * (2 * v k - ∑ l ∈ J, (a l k : ℤ) * v l)]
    exact sum_congr rfl fun k _ => by rw [sum_coe_sort J fun l => (a l (k : ι) : ℤ) * v l]
  have hpos : ∀ w : J → ℤ, w ≠ 0 → 0 < q w := by
    intro w hw
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    let v : ι → ℤ := fun i => if hi : i ∈ J then w ⟨i, hi⟩ else 0
    have hv : (fun k : J => v k) = w := funext fun k => by simp [v, k.2]
    rw [← hv, hq]
    exact h v ⟨k, k.2, by simpa [v, k.2] using hk⟩
  have hnn : ∀ w, 0 ≤ q w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [q]
    · exact (hpos w hw).le
  have hdet : M.det ≠ 0 := fun h0 => by
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    simpa [q, hw0] using hpos w hw
  have hT : M.transpose = M := by
    ext k l
    simp only [hM, Matrix.transpose_apply, Matrix.of_apply, hsymm k k.2 l l.2]
    simp only [eq_comm (a := l)]
  refine ⟨fun k => q (M.adjugate.mulVec (Pi.single k 1)) * c, fun v hv k => ?_⟩
  set u := M.adjugate.mulVec (Pi.single k 1) with hu
  set w : J → ℤ := fun k => v k
  have hMu : M.mulVec u = Pi.single k M.det := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Pi.single_smul, smul_eq_mul, mul_one]
  have huw : dotProduct u (M.mulVec w) = M.det * v k := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hMu, single_dotProduct]
  have hwu : dotProduct w (M.mulVec u) = M.det * v k := by
    rw [hMu, dotProduct_single, mul_comm]
  have hqu : 0 < q u := hpos u fun h0 => by
    have := congrFun hMu k
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at this
    exact hdet this.symm
  have hcs := hnn (q u • w - (M.det * v k) • u)
  have hexp : q (q u • w - (M.det * v k) • u) =
      q u * (q u * q w - (M.det * v k) ^ 2) := by
    simp only [q, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, huw, hwu]
    ring
  rw [hexp, hq v] at hcs
  have h1 : (M.det * v k) ^ 2 ≤ q u * c :=
    (le_of_sub_nonneg (nonneg_of_mul_nonneg_right hcs hqu)).trans
      (mul_le_mul_of_nonneg_left hv hqu.le)
  have h2 : 1 ≤ M.det ^ 2 := by
    have := sq_nonneg M.det
    have : M.det ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    omega
  have h3 : v k ^ 2 ≤ (M.det * v k) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) h2
  have h4 : |v k| ≤ v k ^ 2 := by
    rcases eq_or_ne (v k : ℤ) 0 with h0 | h0
    · simp [h0]
    · rw [← sq_abs]
      exact le_self_pow₀ (Int.one_le_abs h0) two_ne_zero
  exact h4.trans (h3.trans h1)

/-- **Alternating reflections reach a coordinate that is not positive.** -/
theorem exists_iterate_blockStep_nonpos (hJ : J.Nonempty)
    (hsign : ∀ k ∈ J, ε k = 1 ∨ ε k = -1) (hsymm : ∀ k ∈ J, ∀ l ∈ J, a l k = a k l)
    (hopp : ∀ k ∈ J, ∀ l ∈ J, a l k ≠ 0 → ε l = -ε k) (h : IsDefiniteBlock a J) :
    ∃ n, ∃ k ∈ J, ((blockStep a J)^[n] (ε, γ)).2 k ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set s : ℕ → (ι → ℤ) × (ι → ℤ) := fun n => (blockStep a J)^[n] (ε, γ) with hs
  have hsucc : ∀ n, s (n + 1) = blockStep a J (s n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hε : ∀ n, (s n).1 = if Even n then ε else -ε := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hsucc, blockStep, ih]
      by_cases hn : Even n
      · rw [if_pos hn, if_neg (by rwa [Nat.even_add_one, not_not])]
      · rw [if_neg hn, if_pos (Nat.even_add_one.2 hn), neg_neg]
  have hind : ∀ n, ∀ k ∈ J, ∀ l ∈ J, (s n).1 k = 1 → (s n).1 l = 1 → a l k = 0 := by
    intro n k hk l hl h1 h2
    by_contra h0
    have := hopp k hk l hl h0
    rw [hε] at h1 h2
    have := hsign k hk
    split_ifs at h1 h2
    · omega
    · simp only [Pi.neg_apply] at h1 h2
      omega
  have hform : ∀ n, blockForm a J (s n).2 = blockForm a J γ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hsucc, blockStep, blockForm_blockReflect hsymm (hind n), ih]
  set g : ℕ → ι → ℤ := fun n => (s n).2
  obtain ⟨b, hb⟩ := exists_bound_of_isDefiniteBlock hsymm h (blockForm a J γ)
  have hmem : ∀ n, (fun k : J => g (2 * n) k) ∈ Set.Icc (-b) b := fun n =>
    ⟨fun k => (abs_le.1 (hb (g (2 * n)) (hform _).le k)).1,
      fun k => (abs_le.1 (hb (g (2 * n)) (hform _).le k)).2⟩
  obtain ⟨u, v, huv, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem (Set.finite_Icc _ _)
  set S : ι → ℤ := fun k => ∑ t ∈ range (v - u), g (2 * (u + t)) k
  set R : ι → ℤ := fun k => ∑ t ∈ range (v - u), g (2 * (u + t) + 1) k
  have hshift : ∀ k ∈ J, ∑ t ∈ range (v - u), g (2 * (u + t) + 2) k = S k := by
    intro k hk
    have h1 := sum_range_succ (fun t => g (2 * (u + t)) k) (v - u)
    rw [sum_range_succ', show u + (v - u) = v by omega, add_zero,
      show g (2 * v) k = g (2 * u) k from (congrFun heq ⟨k, hk⟩).symm] at h1
    exact (add_right_cancel h1 : _)
  have hR : ∀ j ∈ J, R j = if ε j = 1 then (∑ k ∈ J, (a k j : ℤ) * S k) - S j else S j := by
    intro j hj
    have hstep : ∀ t, g (2 * (u + t) + 1) j =
        if ε j = 1 then (∑ k ∈ J, (a k j : ℤ) * g (2 * (u + t)) k) - g (2 * (u + t)) j
        else g (2 * (u + t)) j := fun t => by
      simp only [g]
      rw [hsucc, blockStep]
      simp only [blockReflect, hε, even_two_mul, if_true, hj, true_and]
    simp only [R, hstep]
    split_ifs with he
    · simp only [S, sum_sub_distrib, mul_sum]
      rw [sum_comm]
    · rfl
  have hS : ∀ j ∈ J, S j = if ε j = -1 then (∑ k ∈ J, (a k j : ℤ) * R k) - R j else R j := by
    intro j hj
    rw [← hshift j hj]
    have hstep : ∀ t, g (2 * (u + t) + 2) j =
        if ε j = -1 then (∑ k ∈ J, (a k j : ℤ) * g (2 * (u + t) + 1) k) - g (2 * (u + t) + 1) j
        else g (2 * (u + t) + 1) j := fun t => by
      simp only [g]
      rw [hsucc, blockStep]
      simp only [blockReflect, hε, Nat.even_add_one, even_two_mul, not_true_eq_false, if_false,
        Pi.neg_apply, neg_eq_iff_eq_neg, hj, true_and]
    simp only [hstep]
    split_ifs with he
    · simp only [R, sum_sub_distrib, mul_sum]
      rw [sum_comm]
    · rfl
  have hRS : ∀ j ∈ J, R j = S j := by
    intro j hj
    rcases hsign j hj with he | he
    · rw [hS j hj, if_neg (by omega)]
    · rw [hR j hj, if_neg (by omega)]
  have hker : ∀ j ∈ J, ∑ k ∈ J, (a k j : ℤ) * S k = 2 * S j := by
    intro j hj
    rcases hsign j hj with he | he
    · have := hR j hj
      rw [if_pos he, hRS j hj] at this
      omega
    · have := hS j hj
      rw [if_pos he, sum_congr rfl fun k hk => by rw [hRS k hk], hRS j hj] at this
      omega
  have hpos : ∀ k ∈ J, 0 < S k := fun k hk =>
    sum_pos (fun t _ => hcon _ k hk) ⟨0, by simp; omega⟩
  obtain ⟨k, hk⟩ := hJ
  refine (h S ⟨k, hk, (hpos k hk).ne'⟩).ne' (sum_eq_zero fun j hj => ?_)
  rw [hker j hj, sub_self, mul_zero]

end Cluster
