/-
The phases of abelian BF theory under gluing.
-/
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Mathlib.Tactic.LinearCombination

/-!
# The phase of a gluing

When the Betti numbers of two pieces exceed those of the glued manifold by a rank `r j` in the
degrees `j` and `j + 1`, the product of their phases times `(2πħ)` to the odd ranks and `i/ħ` to
the even ones is the phase of the glued manifold, exactly.

## Main results

* `BVBFV.phaseExponent_add_phaseExponent`
* `BVBFV.phase_mul_phase`
-/

open Finset

noncomputable section

namespace BVBFV

variable {d : ℕ} {k₁ k₂ k r : ℕ → ℕ}
  (hk : ∀ j ≤ d, k₁ j + k₂ j = k j + r j + if j = 0 then 0 else r (j - 1)) (hr : r d = 0)

include hk hr in
/-- The exponents of two pieces against those of the glued manifold. -/
theorem phaseExponent_add_phaseExponent (e : ℂ) :
    phaseExponent d k₁ e + phaseExponent d k₂ e =
      phaseExponent d k e + ∑ j ∈ range d, (2 * e + 1 / 2 * (-1) ^ j) * (r j : ℂ) := by
  set c : ℕ → ℂ := fun j => e + 1 / 2 * (j : ℂ) * (-1) ^ (j + 1) with hc
  have hterm : ∀ j ∈ range (d + 1), c j * (k₁ j : ℂ) + c j * (k₂ j : ℂ) =
      c j * (k j : ℂ) + (c j * (r j : ℂ) + c j * ((if j = 0 then 0 else r (j - 1) : ℕ) : ℂ)) :=
    fun j hj => by
      have h := congrArg (Nat.cast : ℕ → ℂ) (hk j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
      push_cast at h ⊢
      linear_combination c j * h
  show ∑ j ∈ range (d + 1), c j * (k₁ j : ℂ) + ∑ j ∈ range (d + 1), c j * (k₂ j : ℂ) =
    ∑ j ∈ range (d + 1), c j * (k j : ℂ) + _
  rw [← sum_add_distrib, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib,
    sum_range_succ (fun j => c j * (r j : ℂ)), hr,
    sum_range_succ' (fun j => c j * ((if j = 0 then 0 else r (j - 1) : ℕ) : ℂ))]
  simp only [Nat.cast_zero, mul_zero, add_zero, if_true, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  simp only [hc, pow_succ]
  push_cast
  ring

include hk hr in
/-- **The phases glue.** -/
theorem phase_mul_phase {ħ : ℝ} (hħ : 0 < ħ) :
    phase d ħ k₁ * phase d ħ k₂ *
        ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (∑ j ∈ (range d).filter Odd, r j) *
        (Complex.I / ħ) ^ (∑ j ∈ (range d).filter Even, r j) = phase d ħ k := by
  set A : ℂ := ((2 * Real.pi * ħ : ℝ) : ℂ)
  set C : ℂ := -Complex.I * ħ with hC
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hC0 : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.2 hħ.ne')
  have hA' : phaseExponent d k₁ (-(1 / 4)) + phaseExponent d k₂ (-(1 / 4)) +
      ((∑ j ∈ (range d).filter Odd, r j : ℕ) : ℂ) = phaseExponent d k (-(1 / 4)) := by
    rw [phaseExponent_add_phaseExponent hk hr, Nat.cast_sum, sum_filter, add_assoc,
      ← sum_add_distrib, add_eq_left]
    refine sum_eq_zero fun j _ => ?_
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 hj)]
      ring
    · rw [hj.neg_one_pow, if_pos hj]
      ring
  have hC' : phaseExponent d k₁ (1 / 4) + phaseExponent d k₂ (1 / 4) =
      phaseExponent d k (1 / 4) + ((∑ j ∈ (range d).filter Even, r j : ℕ) : ℂ) := by
    rw [phaseExponent_add_phaseExponent hk hr, Nat.cast_sum, sum_filter]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_one_pow, if_pos hj]
      ring
    · rw [hj.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 hj)]
      ring
  have hinv : C * (Complex.I / ħ) = 1 := by
    have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
    rw [hC]
    field_simp
    simp
  calc phase d ħ k₁ * phase d ħ k₂ * A ^ (∑ j ∈ (range d).filter Odd, r j) *
        (Complex.I / ħ) ^ (∑ j ∈ (range d).filter Even, r j)
      = A ^ (phaseExponent d k₁ (-(1 / 4)) + phaseExponent d k₂ (-(1 / 4)) +
            ((∑ j ∈ (range d).filter Odd, r j : ℕ) : ℂ)) *
          (C ^ (phaseExponent d k₁ (1 / 4) + phaseExponent d k₂ (1 / 4)) *
            (Complex.I / ħ) ^ (∑ j ∈ (range d).filter Even, r j)) := by
        rw [Complex.cpow_add _ _ hA, Complex.cpow_add _ _ hA, Complex.cpow_add _ _ hC0,
          Complex.cpow_natCast]
        simp only [show ∀ β, phase d ħ β = A ^ phaseExponent d β (-(1 / 4)) *
          C ^ phaseExponent d β (1 / 4) from fun _ => rfl]
        ring
    _ = phase d ħ k := by
        rw [hA', hC', Complex.cpow_add _ _ hC0, Complex.cpow_natCast, mul_assoc, ← mul_pow, hinv,
          one_pow, mul_one]
        rfl

end BVBFV
