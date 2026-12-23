/-
The torsion half-density for a formal Planck constant.
-/
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Mathlib.RingTheory.LaurentSeries

/-!
# The torsion half-density for a formal `ħ`

In a basis of `H(M, ∂₁M)` the half-density `T_M = ξ τ(M, ∂₁M)` is a number times an integral power
of `ħ`, since the two exponents in the phase `ξ` add up to `∑ j (-1) ^ (j + 1) β j`.  So it is a
Laurent monomial, by which perturbative states can be multiplied.

## Main definitions

* `FieldTheoryResults.BVBFV.IsTorsionMonomial`: the monomial `T_M` in given bases.

## Main results

* `FieldTheoryResults.BVBFV.phase_ne_zero`: the phase does not vanish.
* `FieldTheoryResults.BVBFV.phase_eq_mul_zpow`: the power of `ħ` in the phase.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The Laurent monomial `T` in `ħ` is **`T_M = ξ τ(M, ∂₁M)`** in the bases `b` of `H^p(M, ∂₁M)`,
`p ≤ d`: its value at each `ħ > 0` is the phase `ξ` of the Betti numbers times the torsion in these
bases. Equivalently, the half-density `T_M` has this value, for every `ħ > 0`, at the basis of the
residual fields made of `b` and its dual (`FieldTheoryResults.BVBFV.isTorsionMonomial_iff_halfDensity`).

See more: cmr-perturbative-quantum-gauge p.38
See more: cmr-perturbative-quantum-gauge p.50
Convention: the shift is `k = 1`; a basis makes `T_M` a number, defined up to sign in the source, here the one of the positive torsion; `ħ` is a formal variable. -/
def IsTorsionMonomial {r : Fin (n + 2) → ℕ}
    (b : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)) (T : LaurentSeries ℂ) : Prop :=
  ∃ (β : ℕ → ℕ) (h : ∀ p, Basis (Fin (β p)) ℝ (P.cohomologyA p)) (t : ℝ) (m : ℤ) (z : ℂ),
    (∀ p : Fin (n + 2), ∃ e : β p = r p, ∀ j, h p j = b p (Fin.cast e j)) ∧
    IsRelativeTorsion P h t ∧ T = HahnSeries.single m z ∧
    ∀ ħ : ℝ, 0 < ħ → z * (ħ : ℂ) ^ m = phase (n + 1) ħ β * t

/-- The phase does not vanish. -/
theorem phase_ne_zero (d : ℕ) {ħ : ℝ} (hħ : 0 < ħ) (β : ℕ → ℕ) : phase d ħ β ≠ 0 :=
  mul_ne_zero
    (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
    (Complex.cpow_ne_zero_iff.2 (Or.inl
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hħ.ne'))))

/-- **The phase is a number times an integral power of `ħ`**, as its two exponents add up to
`∑ j (-1) ^ (j + 1) β j`. -/
theorem phase_eq_mul_zpow (d : ℕ) {ħ : ℝ} (hħ : ħ ≠ 0) (β : ℕ → ℕ) :
    phase d ħ β = phase d 1 β *
      (ħ : ℂ) ^ ∑ j ∈ Finset.range (d + 1), (j : ℤ) * (-1) ^ (j + 1) * (β j : ℤ) := by
  have h0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have key : phaseExponent d β (-(1 / 4)) + phaseExponent d β (1 / 4) =
      ((∑ j ∈ Finset.range (d + 1), (j : ℤ) * (-1) ^ (j + 1) * (β j : ℤ) : ℤ) : ℂ) := by
    simp only [phaseExponent, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h1 : ((2 * Real.pi * ħ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have l1 : Complex.log ((2 * Real.pi * ħ : ℝ) : ℂ) =
      Complex.log ((2 * Real.pi : ℝ) : ℂ) + Complex.log ħ := by
    rw [Complex.ofReal_mul, Complex.log_ofReal_mul Real.two_pi_pos h0,
      Complex.ofReal_log Real.two_pi_pos.le]
  have l2 : Complex.log (-Complex.I * ħ) = Complex.log (-Complex.I) + Complex.log ħ := by
    rcases hħ.lt_or_gt with h | h
    · have e : (ħ : ℂ) = ((-ħ : ℝ) : ℂ) * -1 := by push_cast; ring
      rw [show -Complex.I * (ħ : ℂ) = ((-ħ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.log_ofReal_mul (neg_pos.2 h) Complex.I_ne_zero, e,
        Complex.log_ofReal_mul (neg_pos.2 h) (neg_ne_zero.2 one_ne_zero), Complex.log_I,
        Complex.log_neg_I, Complex.log_neg_one]
      ring
    · rw [mul_comm, Complex.log_ofReal_mul h hI, Complex.ofReal_log h.le, add_comm]
  simp only [phase, mul_one, Complex.ofReal_one]
  rw [← Complex.cpow_intCast, ← key, Complex.cpow_def_of_ne_zero h1,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hI h0), Complex.cpow_def_of_ne_zero h0,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'),
    Complex.cpow_def_of_ne_zero hI, l1, l2, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  ring_nf

end FieldTheoryResults.BVBFV
