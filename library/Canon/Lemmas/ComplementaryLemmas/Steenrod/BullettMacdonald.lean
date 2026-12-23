/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.AdemIdentity
import Mathlib.Algebra.CharP.Algebra

/-!
# The Adem relations as a symmetry

A function `g` of the second index of the products `Sqⁿ⁻ᵇ Sqᵇ` respects the Adem relations if and
only if the polynomial `∑ g b (x² + x y)ⁿ⁻ᵇ y²ᵇ` is symmetric in `x` and `y`.

## Main results

* `ComplementaryLemmas.Steenrod.IsAdem.ademForm_symm`: the Adem relations give the symmetry.
* `ComplementaryLemmas.Steenrod.isAdem_of_symm`: the symmetry gives the Adem relations.

## See more

* [S. Bullett and I. Macdonald, *On the Adem relations*][bullett-macdonald1982]
-/

namespace ComplementaryLemmas.Steenrod

/-- A function of `b` respects the Adem relations for the products `Sqⁿ⁻ᵇ Sqᵇ`. -/
def IsAdem (n : ℕ) (g : ℕ → ZMod 2) : Prop :=
  ∀ b ≤ n, n < 3 * b → g b = ∑ j ∈ Finset.range ((n - b) / 2 + 1),
    ((b - 1 - j).choose (n - b - 2 * j) : ZMod 2) * g j

/-- The binary form `∑ g b Xⁿ⁻ᵇ Yᵇ`. -/
def ademForm {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (n : ℕ) (g : ℕ → ZMod 2) (X Y : K) : K :=
  ∑ b ∈ Finset.range (n + 1), g b • (X ^ (n - b) * Y ^ b)

/-- The values on `Sqⁿ⁻ᵇ Sqᵇ` of the monomial `ξ₁ⁿ⁻³ᵏ ξ₂ᵏ`. -/
def ademBase (n k b : ℕ) : ZMod 2 :=
  if k ≤ b then ((n - 3 * k).choose (b - k) : ZMod 2) else 0

theorem isAdem_ademBase {n k : ℕ} (hk : 3 * k ≤ n) : IsAdem n (ademBase n k) := by
  intro b hb hn
  by_cases ha : 2 * k ≤ n - b
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ b by omega)
    obtain rfl : n = 3 * k + (a + b) := by omega
    rw [ha, show (2 * k + a) / 2 + 1 = k + (a / 2 + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero, zero_add]
    · simp only [ademBase]
      rw [if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        Nat.choose_symm_add.symm, ← sum_choose_mul_choose (by omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega), Nat.add_sub_cancel_left, show k + b - 1 - (k + j) = b - 1 - j by omega,
        show 2 * k + a - 2 * (k + j) = a - 2 * j by omega]
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ademBase, if_neg (by omega), mul_zero]
  · rw [Finset.sum_eq_zero, ademBase, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, ite_self]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ademBase, if_neg (by omega), mul_zero]

theorem isAdem_sum_ademBase {n m : ℕ} (hm : 3 * m ≤ n + 3) (κ : ℕ → ZMod 2) :
    IsAdem n fun b => ∑ k ∈ Finset.range m, κ k * ademBase n k b := by
  intro b hb hn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [isAdem_ademBase (by omega) b hb hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

section Form

variable {K : Type*} [CommRing K] [Algebra (ZMod 2) K]

theorem ademForm_ademBase {n k : ℕ} (hk : 3 * k ≤ n) (X Y : K) :
    ademForm n (ademBase n k) X Y = (X + Y) ^ (n - 3 * k) * (X ^ 2 * Y) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [ademForm, Nat.add_sub_cancel_left, show 3 * k + m + 1 = k + (m + 1 + 2 * k) by omega,
    Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range (2 * k)), add_zero, add_comm X Y, add_pow, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ademBase, if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul, show 3 * k + m - (k + j) = 2 * k + (m - j) by omega]
    ring
  · intro j _
    rw [ademBase, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, ite_self, zero_smul]
  · intro b hb
    rw [Finset.mem_range] at hb
    rw [ademBase, if_neg (by omega), zero_smul]

theorem ademForm_congr {n : ℕ} {g g' : ℕ → ZMod 2} (h : ∀ b ≤ n, g b = g' b) (X Y : K) :
    ademForm n g X Y = ademForm n g' X Y :=
  Finset.sum_congr rfl fun b hb => by rw [h b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))]

theorem ademForm_sub (n : ℕ) (g g' : ℕ → ZMod 2) (X Y : K) :
    ademForm n (g - g') X Y = ademForm n g X Y - ademForm n g' X Y := by
  simp [ademForm, sub_smul, Finset.sum_sub_distrib]

theorem ademForm_sum_ademBase {n m : ℕ} (hm : 3 * m ≤ n + 3) (κ : ℕ → ZMod 2) (X Y : K) :
    ademForm n (fun b => ∑ k ∈ Finset.range m, κ k * ademBase n k b) X Y =
      ∑ k ∈ Finset.range m, κ k • ((X + Y) ^ (n - 3 * k) * (X ^ 2 * Y) ^ k) := by
  rw [ademForm]
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← ademForm_ademBase (by omega), ademForm, Finset.smul_sum]

/-- Sums of monomials give symmetric forms. -/
theorem ademForm_sum_ademBase_symm {n m : ℕ} (hm : 3 * m ≤ n + 3) (κ : ℕ → ZMod 2) (x y : K) :
    ademForm n (fun b => ∑ k ∈ Finset.range m, κ k * ademBase n k b) (x ^ 2 + x * y) (y ^ 2) =
      ademForm n (fun b => ∑ k ∈ Finset.range m, κ k * ademBase n k b) (y ^ 2 + x * y) (x ^ 2) := by
  rw [ademForm_sum_ademBase hm, ademForm_sum_ademBase hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 3 <;> ring

/-- Every function agrees on the admissible products `Sqⁿ⁻ᵇ Sqᵇ` with a sum of monomials. -/
theorem exists_ademBase (n : ℕ) (g : ℕ → ZMod 2) (m : ℕ) : ∃ κ : ℕ → ZMod 2, ∀ b < m,
    g b = ∑ k ∈ Finset.range m, κ k * ademBase n k b := by
  induction m with
  | zero => exact ⟨0, fun b hb => absurd hb (Nat.not_lt_zero b)⟩
  | succ m ih =>
    obtain ⟨κ, hκ⟩ := ih
    refine ⟨Function.update κ m (g m - ∑ k ∈ Finset.range m, κ k * ademBase n k m), fun b hb => ?_⟩
    have h : ∑ k ∈ Finset.range m, Function.update κ m
        (g m - ∑ k ∈ Finset.range m, κ k * ademBase n k m) k * ademBase n k b =
          ∑ k ∈ Finset.range m, κ k * ademBase n k b := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    rw [Finset.sum_range_succ, h, Function.update_self]
    rcases (Nat.lt_succ_iff.1 hb).lt_or_eq with hb | rfl
    · rw [hκ b hb, ademBase, if_neg (by omega), mul_zero, add_zero]
    · simp [ademBase]

/-- **The Adem relations give a symmetric form.** -/
theorem IsAdem.ademForm_symm {n : ℕ} {g : ℕ → ZMod 2} (hg : IsAdem n g) (x y : K) :
    ademForm n g (x ^ 2 + x * y) (y ^ 2) = ademForm n g (y ^ 2 + x * y) (x ^ 2) := by
  obtain ⟨κ, hκ⟩ := exists_ademBase n g (n / 3 + 1)
  have h (b : ℕ) (hb : b ≤ n) : g b = ∑ k ∈ Finset.range (n / 3 + 1), κ k * ademBase n k b := by
    by_cases hb' : b < n / 3 + 1
    · exact hκ b hb'
    · rw [hg b hb (by omega)]
      refine (Finset.sum_congr rfl fun j hj => ?_).trans
        (isAdem_sum_ademBase (m := n / 3 + 1) (by omega) κ b hb (by omega)).symm
      rw [Finset.mem_range] at hj
      rw [hκ j (by omega)]
  rw [ademForm_congr h, ademForm_congr h]
  exact ademForm_sum_ademBase_symm (by omega) κ x y

end Form

open Polynomial in
/-- A symmetric form that vanishes on the admissible products vanishes. -/
theorem eq_zero_of_symm {n : ℕ} {g : ℕ → ZMod 2} (h₀ : ∀ b, 3 * b ≤ n → g b = 0)
    (h : ademForm n g (1 + X : (ZMod 2)[X]) (X ^ 2) = ademForm n g (X ^ 2 + X : (ZMod 2)[X]) 1) :
    ∀ b ≤ n, g b = 0 := by
  suffices hs : ∀ k ≤ n, g (n - k) = 0 by
    intro b hb
    have := hs (n - b) (by omega)
    rwa [Nat.sub_sub_self hb] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : 3 * (n - k) ≤ n
    · exact h₀ _ hk'
    have h₁ := congrArg (coeff · k) h
    simp only [ademForm, finsetSum_coeff, coeff_smul] at h₁
    rw [Finset.sum_eq_zero, Finset.sum_eq_single (n - k)] at h₁
    · have h₂ : ((X ^ 2 + X : (ZMod 2)[X]) ^ (n - (n - k)) * 1 ^ (n - k)).coeff k = 1 := by
        rw [Nat.sub_sub_self hk, one_pow, mul_one,
          show (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) by ring, mul_pow, coeff_X_pow_mul',
          if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
        simp
      rw [h₂, smul_eq_mul, mul_one] at h₁
      exact h₁.symm
    · intro b hb hbk
      rw [Finset.mem_range] at hb
      by_cases hb' : b < n - k
      · rw [one_pow, mul_one, show (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) by ring, mul_pow,
          coeff_X_pow_mul', if_neg (by omega), smul_zero]
      · rw [show b = n - (n - b) by omega, ih (n - b) (by omega) (by omega), zero_smul]
    · intro hb
      exact absurd (Finset.mem_range.2 (by omega)) hb
    · intro b hb
      rw [Finset.mem_range] at hb
      by_cases hb' : 3 * b ≤ n
      · rw [h₀ b hb', zero_smul]
      · rw [← pow_mul, mul_comm, coeff_X_pow_mul', if_neg (by omega), smul_zero]

open Polynomial in
/-- **A symmetric form gives the Adem relations.** -/
theorem isAdem_of_symm {n : ℕ} {g : ℕ → ZMod 2}
    (h : ademForm n g (1 + X : (ZMod 2)[X]) (X ^ 2) = ademForm n g (X ^ 2 + X : (ZMod 2)[X]) 1) :
    IsAdem n g := by
  obtain ⟨κ, hκ⟩ := exists_ademBase n g (n / 3 + 1)
  have h₁ := ademForm_sum_ademBase_symm (n := n) (m := n / 3 + 1) (by omega) κ (1 : (ZMod 2)[X]) X
  rw [one_pow, one_mul] at h₁
  have h₂ := eq_zero_of_symm (n := n)
    (g := g - fun b => ∑ k ∈ Finset.range (n / 3 + 1), κ k * ademBase n k b)
    (fun b hb => sub_eq_zero.2 (hκ b (by omega))) (by rw [ademForm_sub, ademForm_sub, h, h₁])
  have h₃ (b : ℕ) (hb : b ≤ n) : g b = ∑ k ∈ Finset.range (n / 3 + 1), κ k * ademBase n k b :=
    sub_eq_zero.1 (h₂ b hb)
  intro b hb hn
  rw [h₃ b hb]
  refine (isAdem_sum_ademBase (m := n / 3 + 1) (by omega) κ b hb hn).trans
    (Finset.sum_congr rfl fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [h₃ j (by omega)]

end ComplementaryLemmas.Steenrod
