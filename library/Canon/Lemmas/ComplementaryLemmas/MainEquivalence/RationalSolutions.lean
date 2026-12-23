/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Rational solutions of linear differential equations

A linear differential equation of order one with polynomial coefficients has only polynomials among
its rational solutions. So `y' = m t y + c` has no rational solution other than `0` if the integer
`m` is not `0` and `c` is constant.

## Main results

* `ComplementaryLemmas.exists_polynomial_of_derivation_eq`
* `ComplementaryLemmas.eq_zero_of_derivation_eq`
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas

variable {k : Type*} [Field k]

variable (k) in
/-- The derivative of rational functions. -/
abbrev rationalDerivation : Derivation k (FractionRing k[X]) (FractionRing k[X]) :=
  Derivation.fractionRing _ Polynomial.derivative'

variable [CharZero k]

/-- A rational solution of `y' = a y + b` with polynomials `a` and `b` is a polynomial. -/
theorem exists_polynomial_of_derivation_eq {a b : k[X]} {y : FractionRing k[X]}
    (h : rationalDerivation k y = algebraMap _ _ a * y + algebraMap _ _ b) :
    ∃ p : k[X], algebraMap _ _ p = y := by
  obtain ⟨p, ⟨q, hq⟩, hpq, rfl⟩ := IsFractionRing.exists_reduced_fraction (A := k[X]) y
  set y := IsLocalization.mk' (FractionRing k[X]) p ⟨q, hq⟩
  have hy : y * algebraMap _ _ q = algebraMap _ _ p := IsLocalization.mk'_spec _ p ⟨q, hq⟩
  have e := congrArg (rationalDerivation k) hy
  rw [Derivation.leibniz, Derivation.fractionRing_algebraMap, Derivation.fractionRing_algebraMap, h]
    at e
  have e' : p * derivative q = q * (derivative p - a * p - b * q) := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    simp only [map_mul, map_sub, ← hy]
    rw [smul_eq_mul, smul_eq_mul, derivative'_apply, derivative'_apply] at e
    linear_combination algebraMap k[X] (FractionRing k[X]) q * e
  have hd : q ∣ derivative q := hpq.symm.dvd_of_dvd_mul_left ⟨_, e'⟩
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (derivative_eq_zero.1 (dvd_derivative_iff.1 hd))
  have hc : c ≠ 0 := fun h => nonZeroDivisors.ne_zero hq (by rw [h, C_0])
  refine ⟨C c⁻¹ * p, ?_⟩
  rw [map_mul, ← hy, mul_left_comm, ← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one, mul_one]

/-- The equation `y' = m t y + c` has no rational solution besides `0`. -/
theorem eq_zero_of_derivation_eq {m : k} (hm : m ≠ 0) {y c : FractionRing k[X]}
    (hc : rationalDerivation k c = 0)
    (h : rationalDerivation k y = algebraMap _ _ (C m * X) * y + c) : y = 0 ∧ c = 0 := by
  have key (a : k) {z : FractionRing k[X]}
      (hz : rationalDerivation k z = algebraMap _ _ (C m * X) * z + algebraMap _ _ (C a)) :
      z = 0 ∧ a = 0 := by
    obtain ⟨p, rfl⟩ := exists_polynomial_of_derivation_eq hz
    rw [Derivation.fractionRing_algebraMap, ← map_mul, ← map_add] at hz
    have hp : derivative p = C m * X * p + C a := IsFractionRing.injective k[X] _ hz
    have h0 : p = 0 := by
      by_contra h0
      have h1 : (derivative p - C a).natDegree ≤ p.natDegree :=
        (natDegree_sub_le _ _).trans (max_le (natDegree_derivative_le p |>.trans tsub_le_self)
          (natDegree_C a ▸ Nat.zero_le _))
      rw [hp, add_sub_cancel_right, mul_assoc, natDegree_C_mul hm, natDegree_X_mul h0] at h1
      omega
    subst h0
    simpa using hp.symm
  by_cases h0 : c = 0
  · subst h0
    exact ⟨(key 0 (by simpa using h)).1, rfl⟩
  · refine absurd (key 1 (z := y / c) ?_).2 one_ne_zero
    have e := congrArg (rationalDerivation k) (div_mul_cancel₀ y h0)
    rw [Derivation.leibniz, hc, smul_zero, zero_add, smul_eq_mul, h] at e
    refine mul_left_cancel₀ h0 (e.trans ?_)
    rw [C_1, map_one, mul_add, mul_one, mul_left_comm, mul_div_cancel₀ y h0]

end ComplementaryLemmas

end
