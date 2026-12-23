/-
The bound of a disc carried back to the space cut along a surface.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The bound of a disc beside a surface

A disc of two storeys in a model, carried by a map with few pieces, is bounded by nine storeys
times a power of the points of the surface.

## Main results

* `LowDimensionalTopology.Tower.side_disc_bound`: the bound.

This file contains auxiliary lemmas only.
-/

open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A constant is absorbed by two storeys. -/
theorem const_mul_pow_le {C a T : ℕ} (hC : C ≤ 2 ^ a) (h : 36 * T + a ≤ 2 ^ T) :
    C * T ^ 36 ≤ 2 ^ 2 ^ T := by
  refine (Nat.mul_le_mul hC (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 36)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- The count of a carried cell. -/
theorem piece_count_le {N T p A : ℕ} (hA : 100 * 10 ^ 140 + 130 ≤ A) (hN : N + 1 ≤ T) :
    128 + 2 * ((N + 1) * (T * (10 * p + 2) ^ 70) ^ 2) + 2 ≤ A * T ^ 3 * (p + 2) ^ 140 := by
  have h₀ : (10 * p + 2) ^ 70 ≤ 10 ^ 70 * (p + 2) ^ 70 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h₁ : (N + 1) * (T * (10 * p + 2) ^ 70) ^ 2 ≤ 10 ^ 140 * (T ^ 3 * (p + 2) ^ 140) := by
    rw [show (p + 2) ^ 140 = ((p + 2) ^ 70) ^ 2 from pow_mul _ 70 2,
      show (10 : ℕ) ^ 140 = (10 ^ 70) ^ 2 from pow_mul _ 70 2]
    generalize (p + 2) ^ 70 = q at h₀ ⊢
    generalize (10 : ℕ) ^ 70 = B at h₀ ⊢
    generalize (10 * p + 2) ^ 70 = q₀ at h₀ ⊢
    calc (N + 1) * (T * q₀) ^ 2 ≤ T * (T * (B * q)) ^ 2 :=
          Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h₀) _)
      _ = _ := by ring
  have h₂ : 1 ≤ T ^ 3 * (p + 2) ^ 140 :=
    one_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  rw [mul_assoc A]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hA)
  generalize (10 : ℕ) ^ 140 = B at h₁ ⊢
  generalize (N + 1) * (T * (10 * p + 2) ^ 70) ^ 2 = M at h₁ ⊢
  generalize T ^ 3 * (p + 2) ^ 140 = M' at h₁ h₂ ⊢
  rw [add_mul, mul_assoc]
  omega

/-- The arithmetic of the bound. -/
theorem side_disc_bound {len₂ n₂ L N c p m₀ m : ℕ}
    (hlen : len₂ ≤ iteratedExp 3 (L + N + c + 10)) (hn : n₂ ≤ iteratedExp 3 (L + N + c + 10))
    (hm₀ : m₀ ≤ iteratedExp 2 (len₂ + n₂ + 10))
    (hm : m ≤ m₀ * (128 + 2 * ((N + 1) *
      (iteratedExp 3 (L + N + c + 10) * (10 * p + 2) ^ 70) ^ 2) + 2) ^ 12) :
    m ≤ iteratedExp 9 (L + N + c + 10) * (p + 2) ^ 2000 := by
  set X := L + N + c + 10
  set T := iteratedExp 3 X with hT
  have hX : 0 < X := by omega
  have hTX : 1024 ≤ T := le_trans (le_trans (show 1024 ≤ 2 ^ 10 by norm_num)
    (Nat.pow_le_pow_right two_pos (show 10 ≤ X by omega)))
      (iteratedExp_le_iteratedExp (show 1 ≤ 3 by norm_num) le_rfl)
  have h4 : 36 * T + 7000 ≤ 2 ^ T := by
    suffices H : ∀ n, 32 ≤ n → 36 * n + 7000 ≤ 2 ^ n from H T (by omega)
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have h6 : m₀ ≤ iteratedExp 6 X := by
    refine hm₀.trans ((iteratedExp_mono_right 2
      (show len₂ + n₂ + 10 ≤ iteratedExp 4 X from ?_)).trans
      (iteratedExp_add 2 4 X).ge)
    rw [iteratedExp_succ, ← hT]
    omega
  have hN : N + 1 ≤ T := le_trans (show N + 1 ≤ X by omega) (self_le_iteratedExp 3 X)
  obtain ⟨A, hA, hA'⟩ : ∃ A, 100 * 10 ^ 140 + 130 ≤ A ∧ A ^ 12 ≤ 2 ^ 7000 := by
    refine ⟨10 ^ 143, ?_, ?_⟩
    · rw [show 143 = 140 + 3 from rfl, pow_add]
      have := Nat.one_le_pow 140 10 (by norm_num)
      generalize (10 : ℕ) ^ 140 = B at this ⊢
      omega
    · rw [← pow_mul]
      refine (Nat.pow_le_pow_left (show 10 ≤ 2 ^ 4 by norm_num) _).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by norm_num)
  have h5 : A ^ 12 * T ^ 36 ≤ iteratedExp 6 X := by
    refine le_trans ?_ (iteratedExp_le_iteratedExp (show 5 ≤ 6 by norm_num) le_rfl)
    rw [iteratedExp_succ, iteratedExp_succ, ← hT]
    exact const_mul_pow_le hA' h4
  calc m ≤ iteratedExp 6 X * (A * T ^ 3 * (p + 2) ^ 140) ^ 12 :=
        hm.trans (Nat.mul_le_mul h6 (Nat.pow_le_pow_left (piece_count_le hA hN) _))
    _ = iteratedExp 6 X * (A ^ 12 * T ^ 36) * (p + 2) ^ 1680 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    _ ≤ iteratedExp 6 X * iteratedExp 6 X * (p + 2) ^ 2000 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) (Nat.pow_le_pow_right (by omega) (by norm_num))
    _ ≤ _ := Nat.mul_le_mul_right _ ((iteratedExp_mul_le hX le_rfl le_rfl).trans
        (iteratedExp_le_iteratedExp (by norm_num) le_rfl))

/-- The bound of the flat disc is two storeys. -/
theorem flat_disc_bound (L N : ℕ) :
    L * (7 * 2 ^ (20 * (L + 1)) * 200 ^ 12) ≤ iteratedExp 2 (L + N + 10) := by
  calc L * (7 * 2 ^ (20 * (L + 1)) * 200 ^ 12)
      ≤ 2 ^ L * (2 ^ 3 * 2 ^ (20 * (L + 1)) * (2 ^ 8) ^ 12) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num))
            (Nat.pow_le_pow_left (by norm_num) _))
    _ = 2 ^ (21 * L + 119) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ iteratedExp 2 (L + 10) := by
        rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
        refine Nat.pow_le_pow_right two_pos ?_
        have := Nat.lt_two_pow_self (n := L)
        rw [pow_add]
        omega
    _ ≤ _ := iteratedExp_mono_right 2 (by omega)

end LowDimensionalTopology.Tower
