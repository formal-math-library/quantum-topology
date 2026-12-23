/-
Mumford's relation for Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Degree
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HasNumbers
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Vanishing

/-!
# Mumford's relation for Hodge integrals

The Euler class of the Hodge bundle and its dual, with opposite weights of a torus, is a number.

## Main results

* `GromovWitten.HasHodgeNumbers.hodgeIntegral_opposite`: **Mumford's relation**.
-/

open Finset

namespace GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **Mumford's relation**: the dual Hodge polynomials of opposite weights cancel. -/
theorem HasHodgeNumbers.hodgeIntegral_opposite {g : ℕ} (H : HasHodgeNumbers g) (d : Multiset ℕ)
    (a : K) (P : MvPolynomial ℕ K) :
    hodgeIntegral g d (dualHodgePolynomial g a * dualHodgePolynomial g (-a) * P) =
      (-a ^ 2) ^ g * hodgeIntegral g d P := by
  let F : ℕ × ℕ → K := fun p => (-1) ^ p.1 * a ^ (2 * g - (p.1 + p.2)) *
    hodgeIntegral g d (MvPolynomial.X p.1 * MvPolynomial.X p.2 * P)
  have h1 : hodgeIntegral g d (dualHodgePolynomial g a * dualHodgePolynomial g (-a) * P) =
      (-1) ^ g * ∑ p ∈ range (g + 1) ×ˢ range (g + 1), F p := by
    rw [dualHodgePolynomial, dualHodgePolynomial, sum_mul_sum, ← sum_product', sum_mul,
      hodgeIntegral_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨i, j⟩ := p
    simp only [mem_product, mem_range] at hp
    rw [show MvPolynomial.C ((-1) ^ i * a ^ (g - i)) * MvPolynomial.X i *
        (MvPolynomial.C ((-1) ^ j * (-a) ^ (g - j)) * MvPolynomial.X j) * P =
      MvPolynomial.C ((-1) ^ i * a ^ (g - i)) * (MvPolynomial.C ((-1) ^ j * (-a) ^ (g - j)) *
        (MvPolynomial.X i * MvPolynomial.X j * P)) by ring, hodgeIntegral_C_mul,
      hodgeIntegral_C_mul]
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hp.1)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hp.2)
    simp only [F]
    rw [show g - i = s by omega, show g - j = t by omega, show 2 * g - (i + j) = s + t by omega,
      show (-1 : K) ^ g = (-1) ^ j * (-1) ^ t by rw [← pow_add, ← ht], neg_pow a t, pow_add]
    ring
  have h2 : ∑ p ∈ range (g + 1) ×ˢ range (g + 1), F p =
      ∑ k ∈ range (2 * g + 1), ∑ p ∈ antidiagonal k, F p := by
    rw [sum_subset (s₂ := (range (2 * g + 1) ×ˢ range (2 * g + 1)).filter
      fun p => p.1 + p.2 ∈ range (2 * g + 1)) (fun p hp => ?_) fun p _ hp => ?_,
      ← sum_fiberwise_of_maps_to fun p hp => (mem_filter.1 hp).2]
    · refine sum_congr rfl fun k hk => sum_congr (ext fun p => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal] at hk ⊢
      omega
    · simp only [mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · simp only [F]
      rw [mem_product, not_and_or, mem_range, mem_range, not_lt, not_lt] at hp
      rcases hp with hp | hp
      · rw [mul_assoc (MvPolynomial.X p.1), hodgeIntegral_X_mul_eq_zero hp, mul_zero]
      · rw [mul_comm (MvPolynomial.X p.1), mul_assoc (MvPolynomial.X p.2),
          hodgeIntegral_X_mul_eq_zero hp, mul_zero]
  rw [h1, h2, sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp only [F, Nat.antidiagonal_zero, sum_singleton, pow_zero, one_mul, Nat.add_zero,
      Nat.sub_zero, mul_assoc (MvPolynomial.X 0), hodgeIntegral_X_zero_mul]
    rw [neg_pow (a ^ 2), ← pow_mul, mul_assoc]
  · have h := hodgeNumber_sum_neg_one_pow_mul g d hk P
    rw [← H.hodgeIntegral_eq le_rfl, sum_mul, hodgeIntegral_sum] at h
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← mul_zero (a ^ (2 * g - k)), ← h, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i + (k - i) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simp only [F, hi']
    rw [show (-1 : MvPolynomial ℕ K) ^ i = MvPolynomial.C ((-1) ^ i) by simp,
      mul_assoc (MvPolynomial.C _), hodgeIntegral_C_mul]
    ring

end GromovWitten
