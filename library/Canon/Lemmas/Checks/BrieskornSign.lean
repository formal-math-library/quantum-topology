/-
The sign of a Brieskorn sphere takes the values that Hikami gives by cases.
-/
import Canon.QuantumModular.PeriodicSign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sign of a Brieskorn sphere by cases

Hikami's function of a triple `ℓ` for pairwise coprime `p₀, p₁, p₂`, `P = p₀ p₁ p₂`, is given by
cases: at the classes modulo `2P` of the numbers `P (1 + ε₀ ℓ₀/p₀ + ε₁ ℓ₁/p₁ + ε₂ ℓ₂/p₂)` the value
is `1` or `-1` by the product of the signs, and elsewhere it is `0`.  The cases exclude each other:
for `0 < ℓⱼ < pⱼ` the eight classes are different.  So `QuantumModular.brieskornSign`, which adds
up the signs of the classes, is this function.
-/

namespace Checks.BrieskornSign

open QuantumModular

variable {p ℓ : Fin 3 → ℕ}

/-- The number `n` is congruent to `P (1 + ε₀ ℓ₀/p₀ + ε₁ ℓ₁/p₁ + ε₂ ℓ₂/p₂)` modulo `2P`. -/
def InClass (p ℓ : Fin 3 → ℕ) (ε : Fin 3 → ℤˣ) (n : ℤ) : Prop :=
  ∃ k : ℤ, (n : ℚ) = (∏ j, p j) * (1 + ∑ j, ((ε j : ℤ) : ℚ) * (ℓ j / p j)) + 2 * (∏ j, p j) * k

/-- The class in whole numbers. -/
theorem inClass_iff (hℓ : ∀ j, 0 < ℓ j ∧ ℓ j < p j) (ε : Fin 3 → ℤˣ) (n : ℤ) :
    InClass p ℓ ε n ↔ n ≡ ((p 0 * p 1 * p 2 : ℕ) : ℤ) + ε 0 * (ℓ 0 * (p 1 * p 2) : ℕ) +
        ε 1 * (ℓ 1 * (p 0 * p 2) : ℕ) + ε 2 * (ℓ 2 * (p 0 * p 1) : ℕ)
        [ZMOD 2 * (p 0 * p 1 * p 2 : ℕ)] := by
  have h (j) : (p j : ℚ) ≠ 0 := by exact_mod_cast ((hℓ j).1.trans (hℓ j).2).ne'
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  refine exists_congr fun k => ?_
  rw [← Int.cast_inj (α := ℚ), Fin.prod_univ_three, Fin.sum_univ_three]
  push_cast
  constructor <;> intro h
  · rw [h]
    field_simp
    ring
  · rw [sub_eq_iff_eq_add.1 h]
    field_simp
    ring

/-- Two signs differ by twice a number. -/
theorem exists_sub_eq (ε ε' : ℤˣ) : ∃ s : ℤ, (ε : ℤ) - ε' = 2 * s :=
  (Int.even_sub'.2 (by rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or ε' with rfl | rfl <;> decide)).two_dvd

/-- For `q` prime to `p` and `0 < ℓ < p`, the difference of two signs times `ℓ q` is a multiple of
`2p` only when the signs are equal. -/
theorem eq_of_mul_eq {p q ℓ : ℕ} (hpq : p.Coprime q) (hℓ : 0 < ℓ ∧ ℓ < p) {ε ε' : ℤˣ} (x : ℤ)
    (h : ((ε : ℤ) - ε') * (ℓ * q) = 2 * (p * x)) : ε = ε' := by
  by_contra hne
  have hd : (p : ℤ) ∣ (ℓ * q : ℕ) := by
    push_cast
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨x, mul_left_cancel₀ two_ne_zero (by
        rw [← h, Units.val_neg, Units.val_one]
        ring)⟩
    · exact ⟨-x, mul_left_cancel₀ two_ne_zero (by
        rw [mul_neg, mul_neg, ← h, Units.val_neg, Units.val_one]
        ring)⟩
    · exact absurd rfl hne
  exact (Nat.le_of_dvd hℓ.1 (hpq.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 hd))).not_gt hℓ.2

/-- The eight classes are different. -/
theorem InClass.unique (hp : Pairwise fun i j => (p i).Coprime (p j))
    (hℓ : ∀ j, 0 < ℓ j ∧ ℓ j < p j) {ε ε' : Fin 3 → ℤˣ} {n : ℤ} (h : InClass p ℓ ε n)
    (h' : InClass p ℓ ε' n) : ε = ε' := by
  obtain ⟨k, hk⟩ := (((inClass_iff hℓ ε' n).1 h').symm.trans ((inClass_iff hℓ ε n).1 h)).dvd
  push_cast at hk
  obtain ⟨s₀, h₀⟩ := exists_sub_eq (ε 0) (ε' 0)
  obtain ⟨s₁, h₁⟩ := exists_sub_eq (ε 1) (ε' 1)
  obtain ⟨s₂, h₂⟩ := exists_sub_eq (ε 2) (ε' 2)
  have hc (i j k : Fin 3) (hj : i ≠ j) (hk : i ≠ k) : (p i).Coprime (p j * p k) :=
    Nat.Coprime.mul_right (hp hj) (hp hk)
  refine funext fun j => ?_
  match j with
  | 0 =>
    refine eq_of_mul_eq (hc 0 1 2 (by decide) (by decide)) (hℓ 0)
      (p 1 * p 2 * k - s₁ * ℓ 1 * p 2 - s₂ * ℓ 2 * p 1) ?_
    push_cast
    linear_combination hk - h₁ * (ℓ 1 * (p 0 * p 2)) - h₂ * (ℓ 2 * (p 0 * p 1))
  | 1 =>
    refine eq_of_mul_eq (hc 1 0 2 (by decide) (by decide)) (hℓ 1)
      (p 0 * p 2 * k - s₀ * ℓ 0 * p 2 - s₂ * ℓ 2 * p 0) ?_
    push_cast
    linear_combination hk - h₀ * (ℓ 0 * (p 1 * p 2)) - h₂ * (ℓ 2 * (p 0 * p 1))
  | 2 =>
    refine eq_of_mul_eq (hc 2 0 1 (by decide) (by decide)) (hℓ 2)
      (p 0 * p 1 * k - s₀ * ℓ 0 * p 1 - s₁ * ℓ 1 * p 0) ?_
    push_cast
    linear_combination hk - h₀ * (ℓ 0 * (p 1 * p 2)) - h₁ * (ℓ 1 * (p 0 * p 2))

/-- **Hikami's definition by cases.**  The value is `1` at the classes with `ε₀ ε₁ ε₂ = -1`, it is
`-1` at those with `ε₀ ε₁ ε₂ = 1`, and it is `0` outside the eight classes. -/
theorem brieskornSign_cases (hp : Pairwise fun i j => (p i).Coprime (p j))
    (hℓ : ∀ j, 0 < ℓ j ∧ ℓ j < p j) (n : ℤ) :
    (∀ ε, ∏ j, ε j = -1 → InClass p ℓ ε n → brieskornSign p ℓ n = 1) ∧
      (∀ ε, ∏ j, ε j = 1 → InClass p ℓ ε n → brieskornSign p ℓ n = -1) ∧
      ((∀ ε, ¬InClass p ℓ ε n) → brieskornSign p ℓ n = 0) := by
  have key (ε : Fin 3 → ℤˣ) (h : InClass p ℓ ε n) :
      brieskornSign p ℓ n = -((∏ j, ε j : ℤˣ) : ℤ) := by
    rw [brieskornSign, Finset.sum_eq_single_of_mem ε (Finset.mem_univ _) fun ε' _ hne =>
      if_neg fun h' => hne (((inClass_iff hℓ ε' n).2 h').unique hp hℓ h),
      if_pos ((inClass_iff hℓ ε n).1 h), Fin.prod_univ_three]
  exact ⟨fun ε he h => by rw [key ε h, he]; rfl, fun ε he h => by rw [key ε h, he]; rfl,
    fun h => Finset.sum_eq_zero fun ε _ => if_neg fun h' => h ε ((inClass_iff hℓ ε n).2 h')⟩

end Checks.BrieskornSign
