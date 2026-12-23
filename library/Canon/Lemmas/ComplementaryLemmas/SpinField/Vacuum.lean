import Canon.Lemmas.ComplementaryLemmas.Majorana.CentralCharge
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The Virasoro descendants of the vacuum of a free fermion

`L_{-n} Ω` as a finite sum of two-fermion states.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {t : ℤ} {ψ L : ℤ → Module.End ℂ V} {Ω : V}
  (H : IsFock t ψ Ω) (hL : IsVirasoro t ψ L)

include H in
/-- Two modes whose numbers do not add up to zero anticommute. -/
theorem apply_apply_swap {j k : ℤ} (h : j + k + t ≠ 0) (v : V) : ψ j (ψ k v) = -ψ k (ψ j v) := by
  have h1 := congrArg (fun T => T v) (H.anticomm j k)
  rw [if_neg h, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

include H hL in
/-- `L_{-n} Ω` is a finite sum of two-fermion states. -/
theorem virasoro_neg_vacuum (ht : t = 0 ∨ t = 1) {n : ℕ} (hn : 0 < n) :
    L (-n) Ω = ∑ k ∈ Icc (-(n : ℤ)) (-t), ((2 * k + t + 1 : ℂ) / 4) • ψ (-n - k - t) (ψ k Ω) := by
  have h1 : ∀ k, term t ψ (-n) k Ω = ((2 * k + t + 1 : ℂ) / 4) • ψ (-n - k - t) (ψ k Ω) := by
    intro k
    have h2 : orderConstant t (-n - k - t) k = 0 := by rw [orderConstant, if_neg (by omega)]
    rw [term, h2, zero_smul, sub_zero]
    rfl
  have h3 : ∀ k, k ∉ Icc (-(n : ℤ)) (-t) → ψ (-n - k - t) (ψ k Ω) = 0 := by
    intro k hk
    rw [mem_Icc, not_and_or] at hk
    by_cases h : 0 < 2 * k + t
    · rw [H.apply_vacuum k h, map_zero]
    · rw [apply_apply_swap H (by omega), H.apply_vacuum _ (by omega), map_zero, neg_zero]
  have h4 : ∀ k : ℤ, n + t.natAbs < k.natAbs → term t ψ (-n) k Ω = 0 := fun k hk => by
    rw [h1, h3 k (by rw [mem_Icc]; omega), smul_zero]
  rw [hL _ _ _ h4, if_neg (by omega), zero_smul, add_zero]
  refine (sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm.trans (sum_congr rfl fun k _ => h1 k)
  · rw [mem_Icc] at hk ⊢
    omega
  · rw [h1, h3 k hk, smul_zero]

include H hL in
/-- For half-integral modes the vacuum is invariant under translations. -/
theorem virasoro_neg_one_vacuum (ht : t = 1) : L (-1) Ω = 0 := by
  subst ht
  have h := virasoro_neg_vacuum H hL (Or.inr rfl) one_pos
  rw [Nat.cast_one, Icc_self, sum_singleton] at h
  rw [h]
  push_cast
  norm_num

include H hL in
/-- For half-integral modes, the state of the stress tensor. -/
theorem virasoro_neg_two_vacuum (ht : t = 1) : L (-2) Ω = (2⁻¹ : ℂ) • ψ (-2) (ψ (-1) Ω) := by
  subst ht
  have h := virasoro_neg_vacuum H hL (Or.inr rfl) two_pos
  have h1 : Icc (-(2 : ℤ)) (-1) = {-2, -1} := by decide
  rw [Nat.cast_two, h1, sum_insert (by decide), sum_singleton] at h
  rw [h, apply_apply_swap H (by norm_num)]
  push_cast
  norm_num

include H hL in
/-- For integral modes `L_{-n} Ω = ½ ∑ p ψ_{-p} ψ_{-q} Ω`, the sum over `p + q = n`. -/
theorem virasoro_neg_vacuum_eq_sum_antidiagonal (ht : t = 0) {n : ℕ} (hn : 0 < n) :
    L (-n) Ω = (2⁻¹ : ℂ) • ∑ p ∈ antidiagonal n, (p.1 : ℂ) • ψ (-p.1) (ψ (-p.2) Ω) := by
  subst ht
  have h1 : L (-n) Ω = ∑ p ∈ antidiagonal n, ((1 - 2 * p.2 : ℂ) / 4) • ψ (-p.1) (ψ (-p.2) Ω) := by
    rw [virasoro_neg_vacuum H hL (Or.inl rfl) hn]
    refine (sum_nbij' (fun p : ℕ × ℕ => (-p.2 : ℤ)) (fun k => ((n + k).toNat, (-k).toNat))
      (fun p hp => ?_) (fun k hk => ?_) (fun p hp => ?_) (fun k hk => ?_) fun p hp => ?_).symm
    · rw [mem_antidiagonal] at hp
      rw [mem_Icc]
      omega
    · rw [mem_Icc] at hk
      rw [mem_antidiagonal]
      omega
    · rw [mem_antidiagonal] at hp
      exact Prod.ext (by simp; omega) (by simp)
    · rw [mem_Icc] at hk
      simp; omega
    · rw [mem_antidiagonal] at hp
      have : (-n - -p.2 - 0 : ℤ) = -p.1 := by omega
      rw [this]
      push_cast
      congr 1
      ring
  have h2 : ∑ p ∈ antidiagonal n, ψ (-p.1) (ψ (-p.2) Ω) = 0 := by
    have h3 : ∑ p ∈ antidiagonal n, ψ (-p.1) (ψ (-p.2) Ω) =
        -∑ p ∈ antidiagonal n, ψ (-p.1) (ψ (-p.2) Ω) := by
      conv_lhs => rw [← Nat.sum_antidiagonal_swap]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      exact apply_apply_swap H (by rw [Prod.fst_swap, Prod.snd_swap]; omega) Ω
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [h1, ← sub_eq_zero, smul_sum, ← sum_sub_distrib]
  have h4 : ∀ p ∈ antidiagonal n, ((1 - 2 * p.2 : ℂ) / 4) • ψ (-p.1) (ψ (-p.2) Ω) -
      (2⁻¹ : ℂ) • (p.1 : ℂ) • ψ (-p.1) (ψ (-p.2) Ω) =
        ((1 - 2 * n : ℂ) / 4) • ψ (-p.1) (ψ (-p.2) Ω) := fun p hp => by
    rw [mem_antidiagonal] at hp
    rw [← hp]
    push_cast
    module
  rw [sum_congr rfl h4, ← smul_sum, h2, smul_zero]

end ComplementaryLemmas.SpinField
