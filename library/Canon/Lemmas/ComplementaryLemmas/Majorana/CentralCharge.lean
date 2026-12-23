/-
The central charge of a free fermion.
-/
import Canon.Lemmas.ComplementaryLemmas.Majorana.Fock
import Mathlib.Algebra.BigOperators.Field

/-!
# The central charge of a free fermion

The Virasoro operators of a fermionic Fock space satisfy the Virasoro relations with central charge
`1/2`.  The defect of a relation commutes with the modes, so it is determined by its value on the
vacuum.

## Main results

* `ComplementaryLemmas.Majorana.sum_occupation`: the central term.
* `ComplementaryLemmas.Majorana.IsFock.virasoro_mul_virasoro_sub`: **the Virasoro relations**.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Majorana

/-- The factor by which `ψ_{-r} ψ_r`, `r = k + t/2`, multiplies the vacuum. -/
def occupation (t k : ℤ) : ℂ := if 0 < 2 * k + t then 0 else if 2 * k + t = 0 then 2⁻¹ else 1

/-- A sum over the numbers from `-M` to `0`. -/
theorem sum_Icc_neg_zero (g : ℤ → ℂ) (M : ℕ) :
    ∑ k ∈ Icc (-(M : ℤ)) 0, g k = ∑ j ∈ range (M + 1), g (-j) :=
  (sum_nbij' (fun j : ℕ => -(j : ℤ)) (fun k => (-k).toNat)
    (fun j hj => by rw [mem_range] at hj; rw [mem_Icc]; omega)
    (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
    (fun j _ => by omega) (fun k hk => by rw [mem_Icc] at hk; omega) fun _ _ => rfl).symm

/-- A sum of products of two linear functions. -/
theorem sum_range_mul (x y : ℂ) (M : ℕ) :
    ∑ j ∈ range M, (y - 2 * j) * (x - 2 * j) =
      M * x * y - (x + y) * (M * (M - 1)) + 2 * (M * (M - 1) * (2 * M - 1)) / 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- **The central term**: the sum of the changes of the occupation numbers. -/
theorem sum_occupation {t : ℤ} (ht : t = 0 ∨ t = 1) (m R : ℕ) (hm : 0 < m) (hR : m < R) :
    ∑ k ∈ Icc (-(R : ℤ)) R, (2 * k + t + 1 : ℂ) / 4 * ((m / 2 + k + t / 2) *
      (occupation t k - occupation t (m + k))) =
      ((m : ℂ) ^ 3 - m) / 24 + 2 * m * vacuumEnergy t := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h1 : ∀ k ∈ Icc (-(R : ℤ)) R, k ∉ Icc (-((M + 1 : ℕ) : ℤ)) 0 →
      (2 * k + t + 1 : ℂ) / 4 * (((M + 1 : ℕ) / 2 + k + t / 2) *
        (occupation t k - occupation t ((M + 1 : ℕ) + k))) = 0 := by
    intro k _ hk
    have : occupation t k = occupation t ((M + 1 : ℕ) + k) := by
      rw [mem_Icc, not_and_or] at hk
      unfold occupation
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, sub_self, mul_zero, mul_zero]
  rw [← sum_subset (Icc_subset_Icc (by omega) (by omega)) h1, sum_Icc_neg_zero, sum_range_succ',
    sum_range_succ]
  have h2 : ∀ j ∈ range M, occupation t (-((j + 1 : ℕ) : ℤ)) -
      occupation t ((M + 1 : ℕ) + -((j + 1 : ℕ) : ℤ)) = 1 := by
    intro j hj
    rw [mem_range] at hj
    unfold occupation
    split_ifs <;> first | (exfalso; omega) | norm_num
  have h3 : ∑ j ∈ range M, (2 * (-((j + 1 : ℕ) : ℤ) : ℤ) + t + 1 : ℂ) / 4 * (((M + 1 : ℕ) / 2 +
      (-((j + 1 : ℕ) : ℤ) : ℤ) + t / 2) * (occupation t (-((j + 1 : ℕ) : ℤ)) -
        occupation t ((M + 1 : ℕ) + -((j + 1 : ℕ) : ℤ)))) =
      (∑ j ∈ range M, ((t : ℂ) - 1 - 2 * j) * ((M : ℂ) - 1 + t - 2 * j)) / 8 := by
    rw [sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [h2 j hj]
    push_cast
    ring
  rw [h3, sum_range_mul]
  rcases ht with rfl | rfl
  · have e1 : occupation 0 (-((M + 1 : ℕ) : ℤ)) - occupation 0 ((M + 1 : ℕ) + -((M + 1 : ℕ) : ℤ)) =
        2⁻¹ := by
      unfold occupation
      split_ifs <;> first | (exfalso; omega) | norm_num
    have e2 : occupation 0 (-((0 : ℕ) : ℤ)) - occupation 0 ((M + 1 : ℕ) + -((0 : ℕ) : ℤ)) =
        2⁻¹ := by
      unfold occupation
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [e1, e2, vacuumEnergy, if_pos rfl]
    push_cast
    ring
  · have e1 : occupation 1 (-((M + 1 : ℕ) : ℤ)) - occupation 1 ((M + 1 : ℕ) + -((M + 1 : ℕ) : ℤ)) =
        1 := by
      unfold occupation
      split_ifs <;> first | (exfalso; omega) | norm_num
    have e2 : occupation 1 (-((0 : ℕ) : ℤ)) - occupation 1 ((M + 1 : ℕ) + -((0 : ℕ) : ℤ)) = 0 := by
      unfold occupation
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [e1, e2, vacuumEnergy, if_neg (by norm_num)]
    push_cast
    ring

namespace IsFock

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {t : ℤ} {ψ : ℤ → Module.End ℂ V} {Ω : V}
  (H : IsFock t ψ Ω)

include H

/-- Two opposite modes multiply the vacuum by a number. -/
theorem apply_apply_vacuum (k : ℤ) : ψ (-k - t) (ψ k Ω) = occupation t k • Ω := by
  have h := congrArg (fun T => T Ω) (H.anticomm (-k - t) k)
  rw [if_pos (by omega), one_smul] at h
  simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h
  rcases lt_trichotomy (2 * k + t) 0 with hk | hk | hk
  · rw [H.apply_vacuum (-k - t) (by omega), map_zero, add_zero] at h
    rw [h, occupation, if_neg (by omega), if_neg (by omega), one_smul]
  · have hk' : -k - t = k := by omega
    rw [hk', ← two_smul ℂ] at h
    rw [hk', occupation, if_neg (by omega), if_pos hk]
    exact (eq_inv_smul_iff₀ two_ne_zero).2 h
  · rw [H.apply_vacuum k hk, map_zero, occupation, if_pos hk, zero_smul]

variable {L : ℤ → Module.End ℂ V} (hL : IsVirasoro t ψ L)

include hL

/-- The vacuum has the energy of the vacuum. -/
theorem virasoro_zero_vacuum : L 0 Ω = vacuumEnergy t • Ω := by
  have h : ∀ k, term t ψ 0 k Ω = 0 := by
    intro k
    have h1 : orderConstant t (-k - t) k = occupation t k := by
      unfold orderConstant occupation
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [term, zero_sub, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      H.apply_apply_vacuum, h1, LinearMap.smul_apply, Module.End.one_apply, sub_self, smul_zero]
  rw [hL 0 Ω 0 fun k _ => h k, sum_eq_zero fun k _ => h k, zero_add, if_pos rfl]

/-- The vacuum is killed by the positive Virasoro operators. -/
theorem virasoro_vacuum {m : ℤ} (hm : 0 < m) : L m Ω = 0 := by
  have h : ∀ k, term t ψ m k Ω = 0 := by
    intro k
    have h1 : orderConstant t (m - k - t) k = 0 := by
      rw [orderConstant, if_neg (by omega)]
    rw [term, h1, zero_smul, sub_zero, LinearMap.smul_apply, Module.End.mul_apply]
    rcases lt_or_ge 0 (2 * k + t) with hk | hk
    · rw [H.apply_vacuum k hk, map_zero, smul_zero]
    · have h2 := congrArg (fun T => T Ω) (H.anticomm (m - k - t) k)
      simp only [LinearMap.add_apply, Module.End.mul_apply] at h2
      rw [H.apply_vacuum (m - k - t) (by omega), map_zero, add_zero, if_neg (by omega), zero_smul,
        LinearMap.zero_apply] at h2
      rw [h2, smul_zero]
  rw [hL m Ω 0 fun k _ => h k, sum_eq_zero fun k _ => h k, zero_add, if_neg hm.ne', zero_smul]

/-- The defect of a Virasoro relation commutes with the modes. -/
theorem commutator_mul (m n k : ℤ) :
    (L m * L n - L n * L m - ((m : ℂ) - n) • L (m + n)) * ψ k =
      ψ k * (L m * L n - L n * L m - ((m : ℂ) - n) • L (m + n)) := by
  have a1 := H.virasoro_mul_sub hL m k
  have a2 := H.virasoro_mul_sub hL n k
  have a3 := H.virasoro_mul_sub hL m (n + k)
  have a4 := H.virasoro_mul_sub hL n (m + k)
  have a5 := H.virasoro_mul_sub hL (m + n) k
  rw [show m + (n + k) = m + n + k by ring] at a3
  rw [show n + (m + k) = m + n + k by ring] at a4
  have b1 := congrArg (L n * ·) a1
  have b2 := congrArg (L m * ·) a2
  have b1' := congrArg (· * L n) a1
  have b2' := congrArg (· * L m) a2
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    at b1 b2 b1' b2' ⊢
  push_cast at a1 a2 a3 a4 a5 b1 b2 b1' b2'
  linear_combination (norm := module) b2 + b1' - b1 - b2' - (n / 2 + k + t / 2 : ℂ) • a3 +
    (m / 2 + k + t / 2 : ℂ) • a4 - (m - n : ℂ) • a5

/-- A mode lowers the energy of a vector by its degree. -/
theorem virasoro_zero_apply {v : V} {c : ℂ} (hv : L 0 v = c • v) (k : ℤ) :
    L 0 (ψ k v) = (c - (k + t / 2)) • ψ k v := by
  have h := congrArg (fun T => T v) (H.virasoro_mul_sub hL 0 k)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    hv, map_smul, zero_add, Int.cast_zero, zero_div] at h
  rw [sub_eq_iff_eq_add.1 h]
  module

/-- A Virasoro operator lowers the energy of the vacuum by its degree. -/
theorem virasoro_zero_virasoro_vacuum (m : ℤ) :
    L 0 (L m Ω) = (vacuumEnergy t - m) • L m Ω := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [H.virasoro_zero_vacuum hL, map_smul, H.virasoro_zero_vacuum hL, Int.cast_zero, sub_zero]
  obtain ⟨R, hR⟩ := H.exists_term_apply_eq_zero m Ω
  rw [hL m Ω R hR, if_neg hm, zero_smul, add_zero, map_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [term, orderConstant, if_neg (by omega), zero_smul, sub_zero, LinearMap.smul_apply,
    Module.End.mul_apply, map_smul, H.virasoro_zero_apply hL
      (H.virasoro_zero_apply hL (H.virasoro_zero_vacuum hL) k)]
  push_cast
  module

/-- The operator `L 0` measures the degree of the others. -/
theorem virasoro_zero_mul_sub (m : ℤ) : L 0 * L m - L m * L 0 = -((m : ℂ) • L m) := by
  have h := H.eq_smul_one (fun k => H.commutator_mul hL 0 m k) (c := 0) (by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      H.virasoro_zero_virasoro_vacuum hL, H.virasoro_zero_vacuum hL, map_smul, zero_add,
      Int.cast_zero]
    module)
  rw [zero_smul, zero_add, Int.cast_zero] at h
  linear_combination (norm := module) h

/-- **The Virasoro relations**, in degrees whose sum is not zero. -/
theorem virasoro_mul_sub_of_ne {m n : ℤ} (h : m + n ≠ 0) :
    L m * L n - L n * L m = ((m : ℂ) - n) • L (m + n) := by
  set D := L m * L n - L n * L m - ((m : ℂ) - n) • L (m + n) with hD
  have h1 : L 0 * D - D * L 0 = -(((m + n : ℤ) : ℂ) • D) := by
    have e1 := H.virasoro_zero_mul_sub hL m
    have e2 := H.virasoro_zero_mul_sub hL n
    have e3 := H.virasoro_zero_mul_sub hL (m + n)
    have b1 := congrArg (· * L n) e1
    have b2 := congrArg (L m * ·) e2
    have b3 := congrArg (· * L m) e2
    have b4 := congrArg (L n * ·) e1
    simp only [hD, sub_mul, mul_sub, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
      at b1 b2 b3 b4 ⊢
    push_cast at e3 ⊢
    linear_combination (norm := module) b1 + b2 - b3 - b4 - ((m : ℂ) - n) • e3
  have h2 : ∀ j k, D * (ψ j * ψ k) = ψ j * ψ k * D := fun j k => by
    rw [← mul_assoc, H.commutator_mul hL m n j, mul_assoc, H.commutator_mul hL m n k, mul_assoc]
  rw [H.commute_virasoro hL h2 0, sub_self, zero_eq_neg, smul_eq_zero] at h1
  exact sub_eq_zero.1 (h1.resolve_left (Int.cast_ne_zero.2 h))

/-- The norm of the Virasoro descendants of the vacuum. -/
theorem virasoro_virasoro_neg_vacuum (ht : t = 0 ∨ t = 1) {m : ℕ} (hm : 0 < m) :
    L m (L (-m) Ω) = (((m : ℂ) ^ 3 - m) / 24 + 2 * m * vacuumEnergy t) • Ω := by
  obtain ⟨R, hR⟩ := H.exists_term_apply_eq_zero (-m : ℤ) Ω
  rw [hL (-m) Ω (max R (m + 1)) fun k hk => hR k (by omega), if_neg (by omega), zero_smul, add_zero,
    map_sum, ← sum_occupation ht m _ hm (lt_max_of_lt_right (Nat.lt_succ_self m)), sum_smul]
  refine sum_congr rfl fun k _ => ?_
  have h1 := congrArg (fun T => T (ψ k Ω)) (H.virasoro_mul_sub hL m (-m - k - t))
  have h2 := congrArg (fun T => T Ω) (H.virasoro_mul_sub hL m k)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply]
    at h1 h2
  rw [H.virasoro_vacuum hL (by omega), map_zero, sub_zero] at h2
  rw [show (m : ℤ) + (-m - k - t) = -k - t by ring, H.apply_apply_vacuum, h2,
    map_neg, map_smul, show (-m - k - t : ℤ) = -(m + k) - t by ring, H.apply_apply_vacuum] at h1
  rw [term, orderConstant, if_neg (by omega), zero_smul, sub_zero, LinearMap.smul_apply,
    Module.End.mul_apply, map_smul, show (-m - k - t : ℤ) = -(m + k) - t by ring,
    sub_eq_iff_eq_add.1 h1]
  push_cast
  module

/-- **The Virasoro relations of a free fermion**, with central charge `1/2`. -/
theorem virasoro_mul_virasoro_sub (ht : t = 0 ∨ t = 1) (m n : ℤ) :
    L m * L n - L n * L m = ((m : ℂ) - n) • L (m + n) +
      (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0) • 1 := by
  split_ifs with h
  · obtain rfl : n = -m := by omega
    have key : ∀ k : ℕ, L k * L (-k) - L (-k) * L k - ((k : ℂ) - (-k : ℤ)) • L (k + -k) =
        (((k : ℂ) ^ 3 - k) / 24) • 1 := by
      intro k
      refine H.eq_smul_one (fun j => H.commutator_mul hL k (-k) j) ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
          H.virasoro_virasoro_neg_vacuum hL ht hk, H.virasoro_vacuum hL (Int.natCast_pos.2 hk),
          map_zero, add_neg_cancel, H.virasoro_zero_vacuum hL]
        push_cast
        module
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact (sub_eq_iff_eq_add'.1 (key k)).trans (by push_cast; rfl)
    · have h1 := key k
      rw [neg_neg, neg_add_cancel]
      rw [add_neg_cancel] at h1
      push_cast at h1 ⊢
      linear_combination (norm := module) -h1
  · rw [zero_smul, add_zero, H.virasoro_mul_sub_of_ne hL h]

end IsFock

end ComplementaryLemmas.Majorana
