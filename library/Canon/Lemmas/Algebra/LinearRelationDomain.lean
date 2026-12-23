import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The quotient of a polynomial ring by a linear relation with prime leading coefficient

If `c` is a prime of a domain `B` that does not divide `b`, the ideal `(c X - b)` of `B[X]` is the
kernel of the evaluation at `b / c`, hence prime; if moreover `b ≠ 0` it does not contain `X`.
-/

namespace Polynomial

variable {B : Type*} [CommRing B] [IsDomain B] {b c : B}

/-- A polynomial which vanishes at `b / c`, for a prime `c` not dividing `b`, is a multiple of
`c X - b`. -/
theorem mem_span_C_mul_X_sub_C (hc : Prime c) (hb : ¬c ∣ b) :
    ∀ p : B[X], p.eval₂ (algebraMap B (FractionRing B))
      (algebraMap B (FractionRing B) b / algebraMap B (FractionRing B) c) = 0 →
      p ∈ Ideal.span {C c * X - C b} := by
  set f := algebraMap B (FractionRing B)
  have hf : Function.Injective f := IsFractionRing.injective B (FractionRing B)
  have hc0 : f c ≠ 0 := (map_ne_zero_iff f hf).2 hc.ne_zero
  intro p
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp
    subst hd
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
    · rw [eq_C_of_natDegree_eq_zero h0, eval₂_C, map_eq_zero_iff f hf] at hp
      rw [eq_C_of_natDegree_eq_zero h0, hp, C_0]
      exact zero_mem _
    obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d + 1 := ⟨p.natDegree - 1, by omega⟩
    have hsum : ∑ i ∈ Finset.range (d + 2), p.coeff i * b ^ i * c ^ (d + 1 - i) = 0 := by
      apply hf
      rw [map_sum, map_zero]
      have h := congrArg (· * f c ^ (d + 1)) hp
      simp only [zero_mul, eval₂_eq_sum_range, hd, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [map_mul, map_mul, map_pow, map_pow, div_pow]
      conv_rhs => rw [← Nat.add_sub_cancel' hi', pow_add]
      rw [mul_assoc, mul_assoc, ← mul_assoc (f b ^ i / f c ^ i),
        div_mul_cancel₀ _ (pow_ne_zero _ hc0)]
    have hdvd : c ∣ p.coeff (d + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
      have h1 : c ∣ ∑ i ∈ Finset.range (d + 1), p.coeff i * b ^ i * c ^ (d + 1 - i) :=
        Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right
          (dvd_pow_self c (by have := Finset.mem_range.1 hi; omega)) _
      have h2 : c ∣ p.coeff (d + 1) * b ^ (d + 1) := by
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact h1.neg_right
      exact (hc.dvd_mul.1 h2).resolve_right fun h => hb (hc.dvd_of_dvd_pow h)
    obtain ⟨a, ha⟩ := hdvd
    set q := p - C a * X ^ d * (C c * X - C b) with hq
    have hqmem : q ∈ Ideal.span {C c * X - C b} := by
      refine ih q.natDegree ?_ q rfl ?_
      · rw [hd]
        refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
        have h1 : (C a * X ^ d * (C c * X - C b)) =
            C (a * c) * X ^ (d + 1) - C (a * b) * X ^ d := by
          rw [C_mul, C_mul]; ring
        rw [hq, coeff_sub, h1, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          if_neg (by omega : i ≠ d)]
        rcases eq_or_ne i (d + 1) with rfl | hne
        · rw [if_pos rfl, ha]; ring
        · rw [if_neg hne, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
      · simp only [hq, eval₂_sub, hp, eval₂_mul, eval₂_C, eval₂_X, mul_div_cancel₀ _ hc0,
          sub_self, mul_zero]
    have : p = q + C a * X ^ d * (C c * X - C b) := by rw [hq, sub_add_cancel]
    rw [this]
    exact add_mem hqmem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- For a prime `c` of a domain not dividing `b`, the ideal `(c X - b)` is prime. -/
theorem isPrime_span_C_mul_X_sub_C (hc : Prime c) (hb : ¬c ∣ b) :
    (Ideal.span {C c * X - C b} : Ideal B[X]).IsPrime := by
  have hc0 : algebraMap B (FractionRing B) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hc.ne_zero
  have h : (Ideal.span {C c * X - C b} : Ideal B[X]) = RingHom.ker (eval₂RingHom
      (algebraMap B (FractionRing B))
      (algebraMap B (FractionRing B) b / algebraMap B (FractionRing B) c)) := by
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 ?_)
      fun p hp => mem_span_C_mul_X_sub_C hc hb p hp
    rw [RingHom.mem_ker, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C,
      mul_div_cancel₀ _ hc0, sub_self]
  rw [h]
  exact RingHom.ker_isPrime _

/-- For a prime `c` of a domain not dividing a nonzero `b`, the ideal `(c X - b)` does not contain
`X`. -/
theorem X_notMem_span_C_mul_X_sub_C (hc : Prime c) (hb0 : b ≠ 0) :
    (X : B[X]) ∉ Ideal.span {C c * X - C b} := by
  rw [Ideal.mem_span_singleton']
  rintro ⟨p, hp⟩
  have h := congrArg (eval₂RingHom (algebraMap B (FractionRing B))
    (algebraMap B (FractionRing B) b / algebraMap B (FractionRing B) c)) hp
  have hf := IsFractionRing.injective B (FractionRing B)
  simp only [map_mul, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X,
    mul_div_cancel₀ _ ((map_ne_zero_iff _ hf).2 hc.ne_zero), sub_self, mul_zero] at h
  exact div_ne_zero ((map_ne_zero_iff _ hf).2 hb0) ((map_ne_zero_iff _ hf).2 hc.ne_zero) h.symm

end Polynomial
