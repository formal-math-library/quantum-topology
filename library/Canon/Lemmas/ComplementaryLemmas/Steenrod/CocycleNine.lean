/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.Hexagon

/-!
# Cocycles on products of squares

A cocycle of degree `9 · 2 ^ i` on the products of two and three squares respects the Adem relations
up to a multiple of the product of the Adams elements of degrees `2 ^ i` and `2 ^ (i + 3)`, and up
to a change of its value on the square of degree `9 · 2 ^ i`.

## Main results

* `ComplementaryLemmas.Steenrod.exists_isAdem_sub`: the statement above.
-/

namespace ComplementaryLemmas.Steenrod

section

variable {K : Type*} [CommRing K] [Algebra (ZMod 2) K] {t : ℕ} {γ : ℕ → ℕ → ℕ → ZMod 2}

/-- The generating function of the values on products of three squares. -/
def tripleForm (t : ℕ) (γ : ℕ → ℕ → ℕ → ZMod 2) (A B C : K) : K :=
  ∑ c ∈ Finset.range (t + 1), ademForm (t - c) (fun b => γ (t - c - b) b c) A B * C ^ c

theorem tripleForm_eq (A B C : K) : tripleForm t γ A B C =
    ∑ a ∈ Finset.range (t + 1), A ^ a * ademForm (t - a) (fun c => γ a (t - a - c) c) B C := by
  simp only [tripleForm, ademForm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨t - x.1 - x.2, x.1⟩) (fun x _ => ⟨x.2, t - x.1 - x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨a, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨c, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨a, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨c, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only
    rw [show t - (t - c - b) - c = b by omega]
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    ring

/-- The exchange of the first two squares. -/
theorem tripleForm_sub_left (h : ∀ c, 1 ≤ c → c ≤ t → IsAdem (t - c) fun b => γ (t - c - b) b c)
    (x y z : K) : tripleForm t γ (x ^ 2 + x * y) (y ^ 2) z -
      tripleForm t γ (y ^ 2 + x * y) (x ^ 2) z =
        ademForm t (fun b => γ (t - b) b 0) (x ^ 2 + x * y) (y ^ 2) -
          ademForm t (fun b => γ (t - b) b 0) (y ^ 2 + x * y) (x ^ 2) := by
  rw [tripleForm, tripleForm, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_congr rfl fun c hc => by
      rw [(h (c + 1) (by omega) (by rw [Finset.mem_range] at hc; omega)).ademForm_symm x y]]
  simp

/-- The exchange of the last two squares. -/
theorem tripleForm_sub_right (h : ∀ a, 1 ≤ a → a ≤ t → IsAdem (t - a) fun c => γ a (t - a - c) c)
    (x y z : K) : tripleForm t γ z (x ^ 2 + x * y) (y ^ 2) -
      tripleForm t γ z (y ^ 2 + x * y) (x ^ 2) =
        ademForm t (fun c => γ 0 (t - c) c) (x ^ 2 + x * y) (y ^ 2) -
          ademForm t (fun c => γ 0 (t - c) c) (y ^ 2 + x * y) (x ^ 2) := by
  rw [tripleForm_eq, tripleForm_eq, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_congr rfl fun a ha => by
      rw [(h (a + 1) (by omega) (by rw [Finset.mem_range] at ha; omega)).ademForm_symm x y]]
  simp

theorem sub_pow_two_pow (x y : K) (i : ℕ) : (x - y) ^ 2 ^ i = x ^ 2 ^ i - y ^ 2 ^ i := by
  rw [eq_sub_iff_add_eq, ← add_pow_two_pow, sub_add_cancel]

theorem formT_pow (x y : K) (i : ℕ) : formT x y ^ 2 ^ i =
    (x ^ 2 + x * y) ^ (9 * 2 ^ i) + (y ^ 2) ^ (9 * 2 ^ i) -
      ((y ^ 2 + x * y) ^ (9 * 2 ^ i) + (x ^ 2) ^ (9 * 2 ^ i)) := by
  simp only [formT, sub_pow_two_pow, add_pow_two_pow, pow_mul _ 9]

theorem formU_pow (x y : K) (i : ℕ) : formU x y ^ 2 ^ i =
    (x ^ 2 + x * y) ^ 2 ^ i * (y ^ 2) ^ 2 ^ (i + 3) -
      (y ^ 2 + x * y) ^ 2 ^ i * (x ^ 2) ^ 2 ^ (i + 3) := by
  rw [formU, sub_pow_two_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul (x ^ 2), pow_add, mul_comm 8]
  norm_num

theorem ademForm_correction (i : ℕ) (g : ℕ → ZMod 2) (α β : ZMod 2) (X Y : K) :
    ademForm (9 * 2 ^ i) (fun b => g b -
        α * ((if b = 0 then 1 else 0) + if b = 9 * 2 ^ i then 1 else 0) -
          β * if b = 2 ^ (i + 3) then 1 else 0) X Y =
      ademForm (9 * 2 ^ i) g X Y - α • (X ^ (9 * 2 ^ i) + Y ^ (9 * 2 ^ i)) -
        β • (X ^ 2 ^ i * Y ^ 2 ^ (i + 3)) := by
  have hi : 0 < 2 ^ i := by positivity
  have hi' : 2 ^ (i + 3) = 8 * 2 ^ i := by rw [pow_add]; ring
  have h₁ : 9 * 2 ^ i - 2 ^ (i + 3) = 2 ^ i := by omega
  simp only [ademForm, sub_smul, mul_smul, add_smul, ite_smul, one_smul, zero_smul, smul_ite,
    smul_zero, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), h₁]
  simp

end

open Polynomial in
/-- **Cocycles of degree `9 · 2 ^ i`.** -/
theorem exists_isAdem_sub (i : ℕ) {γ : ℕ → ℕ → ℕ → ZMod 2} {g : ℕ → ZMod 2}
    (h₁ : ∀ c, 1 ≤ c → c ≤ 9 * 2 ^ i →
      IsAdem (9 * 2 ^ i - c) fun b => γ (9 * 2 ^ i - c - b) b c)
    (h₂ : ∀ a, 1 ≤ a → a ≤ 9 * 2 ^ i →
      IsAdem (9 * 2 ^ i - a) fun c => γ a (9 * 2 ^ i - a - c) c)
    (h₃ : ∀ b ≤ 9 * 2 ^ i, γ (9 * 2 ^ i - b) b 0 = g b)
    (h₄ : ∀ b ≤ 9 * 2 ^ i, γ 0 (9 * 2 ^ i - b) b = g b) : ∃ α β : ZMod 2,
      IsAdem (9 * 2 ^ i) fun b => g b -
        α * ((if b = 0 then 1 else 0) + if b = 9 * 2 ^ i then 1 else 0) -
          β * if b = 2 ^ (i + 3) then 1 else 0 := by
  have h₅ : hexagon (fun x y => ademForm (9 * 2 ^ i) g (x ^ 2 + x * y) (y ^ 2) -
      ademForm (9 * 2 ^ i) g (y ^ 2 + x * y) (x ^ 2)) (C X) 1 (X : (ZMod 2)[X][X]) = 0 := by
    refine hexagon_eq_zero (Λ := tripleForm (9 * 2 ^ i) γ) (B := ademForm (9 * 2 ^ i) g)
      (fun x y z => ?_) (fun x y z => ?_) _ _ _
    · rw [tripleForm_sub_left h₁, ademForm_congr h₃, ademForm_congr h₃]
    · rw [tripleForm_sub_right h₂, ademForm_congr h₄, ademForm_congr h₄]
  obtain ⟨d, hd, hd'⟩ := exists_binaryForm (9 * 2 ^ i) g
  rw [funext₂ (hd' _)] at h₅
  have e : 2 * (9 * 2 ^ i) = 18 * 2 ^ i := by ring
  rw [e] at hd hd' h₅
  obtain ⟨α, β, h₆⟩ := exists_eq_of_hexagon i hd h₅
  refine ⟨α, β, isAdem_of_symm ?_⟩
  have h₇ := (hd' (ZMod 2)[X] 1 X).trans (h₆ (ZMod 2)[X] 1 X)
  rw [formT_pow, formU_pow, one_pow, one_mul, one_pow, one_pow, mul_one] at h₇
  rw [ademForm_correction, ademForm_correction, one_pow, one_pow, mul_one]
  simp only [smul_add, smul_sub] at h₇ ⊢
  linear_combination h₇

end ComplementaryLemmas.Steenrod
