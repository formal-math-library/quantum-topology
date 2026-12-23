/-
Smooth periodic functions with prescribed values at finitely many points of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Trigonometric interpolation on the circle

Given finitely many points of the circle `ℝ / 2πℤ` and a real value at each of them, there is a
smooth `2π`-periodic real function taking these values: the trigonometric polynomial
`∑ p, v p * ∏ q ≠ p, sin² ((t - q) / 2) / sin² ((p - q) / 2)`.
-/

open scoped ContDiff

/-- Two distinct real numbers in `[0, 2π)` are different points of the circle `ℝ / 2πℤ`: the sine
of half their difference is not zero. -/
theorem Real.sin_half_sub_ne_zero {p q : ℝ} (hp : p ∈ Set.Ico 0 (2 * Real.pi))
    (hq : q ∈ Set.Ico 0 (2 * Real.pi)) (hpq : p ≠ q) : Real.sin ((p - q) / 2) ≠ 0 := by
  intro h0
  have h1 : -Real.pi < (p - q) / 2 := by linarith [hp.1, hq.2]
  have h2 : (p - q) / 2 < Real.pi := by linarith [hp.2, hq.1]
  have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h0
  exact hpq (by linarith)

/-- **Trigonometric interpolation.**  Let `P` be a finite set of real numbers which are pairwise
distinct as points of the circle `ℝ / 2πℤ`, in the sense that the sine of half the difference of
any two of them is not zero.  For every assignment `v` of real values there is a smooth
`2π`-periodic function `h` with `h p = v p` for all `p` in `P`. -/
theorem Real.exists_contDiff_periodic_interpolation (P : Finset ℝ)
    (hP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Real.sin ((p - q) / 2) ≠ 0) (v : ℝ → ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Function.Periodic h (2 * Real.pi) ∧ ∀ p ∈ P, h p = v p := by
  refine ⟨fun t => ∑ p ∈ P, v p *
    ∏ q ∈ P.erase p, Real.sin ((t - q) / 2) ^ 2 / Real.sin ((p - q) / 2) ^ 2, ?_, ?_, ?_⟩
  · refine ContDiff.sum fun p _ => contDiff_const.mul (contDiff_prod fun q _ => ?_)
    refine ContDiff.div_const ?_ _
    refine ContDiff.pow ?_ 2
    exact Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)
  · intro t
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun q _ => ?_
    have h1 : (t + 2 * Real.pi - q) / 2 = (t - q) / 2 + Real.pi := by ring
    rw [h1, Real.sin_add_pi, neg_sq]
  · intro p hp
    show ∑ p' ∈ P, v p' *
      ∏ q ∈ P.erase p', Real.sin ((p - q) / 2) ^ 2 / Real.sin ((p' - q) / 2) ^ 2 = v p
    rw [Finset.sum_eq_single p]
    · have h1 : ∏ q ∈ P.erase p, Real.sin ((p - q) / 2) ^ 2 / Real.sin ((p - q) / 2) ^ 2 = 1 := by
        refine Finset.prod_eq_one fun q hq => ?_
        have hq' := Finset.mem_erase.1 hq
        exact div_self (pow_ne_zero 2 (hP p hp q hq'.2 (Ne.symm hq'.1)))
      rw [h1, mul_one]
    · intro p' hp' hne
      have h1 : ∏ q ∈ P.erase p', Real.sin ((p - q) / 2) ^ 2 / Real.sin ((p' - q) / 2) ^ 2 = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, hp⟩) ?_
        simp
      rw [h1, mul_zero]
    · intro h
      exact absurd hp h
