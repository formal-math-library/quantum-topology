/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.General
import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion classes of divisors

On a curve of positive genus the classes of degree zero are divisible by two and some are killed by
two. So there are torsion classes of each order that is a power of two.

## Main results

* `CurveField.exists_nsmul_ne_zero`
-/

open AlgebraicSet

namespace CurveField

universe u v

variable {k : Type u} {K : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- **Torsion classes** on a curve of positive genus: some are not killed by a given number. -/
theorem exists_nsmul_ne_zero (hg : genus k K ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ (c : DivisorClass k K) (m : ℕ), m ≠ 0 ∧ m • c = 0 ∧ n • c ≠ 0 := by
  -- a class of degree zero has a half that is not zero
  have half {D : Place k K →₀ ℤ} (hD : degree D = 0) : ∃ E : Place k K →₀ ℤ, degree E = 0 ∧
      2 • (E : DivisorClass k K) = (D : DivisorClass k K) ∧ (E : DivisorClass k K) ≠ 0 := by
    have hc := natCard_halves_of_degree_eq (d := 0) (hD.trans (mul_zero _).symm)
    have := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ two_ne_zero))
    obtain ⟨c, hcD, h0⟩ := (Set.nontrivial_coe_sort.1 (Finite.one_lt_card_iff_nontrivial.1
      (hc ▸ Nat.one_lt_two_pow (mul_ne_zero two_ne_zero hg)))).exists_ne 0
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨g, -, hgD⟩ : -(2 • E) + D ∈ principalDivisors k K := QuotientAddGroup.eq.1 hcD
    have h := congrArg degree (hgD.trans (show -(2 • E) + D = D - E - E by abel))
    rw [degree_principal, degree_sub, degree_sub] at h
    exact ⟨E, by omega, hcD, h0⟩
  have key (m : ℕ) : ∃ D : Place k K →₀ ℤ, degree D = 0 ∧
      2 ^ (m + 1) • (D : DivisorClass k K) = 0 ∧ ¬2 ^ m • (D : DivisorClass k K) = 0 := by
    induction m with
    | zero =>
      obtain ⟨E, h₁, h₂, h₃⟩ := half (D := 0) Finsupp.sum_zero_index
      exact ⟨E, h₁, h₂, by rwa [pow_zero, one_nsmul]⟩
    | succ m ih =>
      obtain ⟨D, h₁, h₂, h₃⟩ := ih
      obtain ⟨E, h₄, h₅, -⟩ := half h₁
      exact ⟨E, h₄, by rw [pow_succ, mul_nsmul', h₅, h₂], by rwa [pow_succ, mul_nsmul', h₅]⟩
  obtain ⟨D, -, h₁, h₂⟩ := key n
  refine ⟨D, 2 ^ (n + 1), pow_ne_zero _ two_ne_zero, h₁, fun h ↦ ?_⟩
  have h₃ := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (addOrderOf_eq_prime_pow h₂ h₁ ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
  exact absurd h₃ (n.lt_succ_self.trans Nat.lt_two_pow_self).not_ge

end CurveField
