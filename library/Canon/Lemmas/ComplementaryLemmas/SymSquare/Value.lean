import Canon.Lemmas.ComplementaryLemmas.SymSquare.SymmetricSquare
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The value at 2 of the symmetric square L-function of the cusp form of level 32

## Main results

* `ComplementaryLemmas.CMForm.symSquareL_two_ne_zero`: the value is not zero.
-/

open Complex MeasureTheory Filter ComplementaryLemmas.Gaussian
open scoped Real

namespace ComplementaryLemmas.CMForm

/-- The odd theta series is real on the imaginary axis. -/
theorem thetaOdd_im_eq_zero {t : ℝ} (ht : 0 < t) : (thetaOdd (I * t)).im = 0 := by
  have h0 : 0 < (I * (t : ℂ)).im := by simpa using ht
  have h1 := Complex.hasSum_im (hasSum_thetaOdd h0)
  have h2 (n : ℤ) : ((4 * n + 1 : ℂ) * cexp (π * I * (4 * n + 1) ^ 2 * (I * t) / 4)).im = 0 := by
    have h3 : (4 * n + 1 : ℂ) * cexp (π * I * (4 * n + 1) ^ 2 * (I * t) / 4) =
        (((4 * n + 1) * Real.exp (-π * (4 * n + 1) ^ 2 * t / 4) : ℝ) : ℂ) := by
      push_cast
      congr 2
      linear_combination (π * (4 * n + 1) ^ 2 * t / 4) * I_sq
    rw [h3, ofReal_im]
  simp only [h2] at h1
  exact h1.unique hasSum_zero

/-- The square of the odd theta series is the square of a real number. -/
theorem thetaSq_eq_ofReal {t : ℝ} (ht : 0 < t) :
    thetaSq t = (((thetaOdd (I * t)).re ^ 2 : ℝ) : ℂ) := by
  rw [thetaSq, ofReal_pow]
  congr 1
  exact Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im, thetaOdd_im_eq_zero ht])

/-- The L-function of the squares of the primary Gaussian integers tends to one. -/
theorem tendsto_heckeL : Tendsto (fun x : ℝ ↦ heckeL x) atTop (nhds 1) := by
  have h0 : powerSum 2 0 = 0 := powerSum_eq_zero_of_even 2 Even.zero
  have h1 {s : ℂ} (hs : 2 < s.re) : LSeriesHasSum (powerSum 2) s (heckeL s) := by
    refine (hasSum_heckeL hs).congr_fun fun n ↦ ?_
    rw [LSeries.term_def₀ h0, cpow_neg, div_eq_mul_inv]
  have h2 : LSeries.abscissaOfAbsConv (powerSum 2) < ⊤ :=
    lt_of_le_of_lt (h1 (s := 3) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
      (EReal.coe_lt_top _)
  have h3 := LSeries.tendsto_atTop h2
  rw [powerSum_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with x hx
  exact (h1 (by simpa using hx)).LSeries_eq

/-- The L-function of the squares of the primary Gaussian integers is not zero at 2. -/
theorem heckeL_two_ne_zero : heckeL 2 ≠ 0 := by
  intro h
  have h1 : mellin thetaSq 2 = 0 := by
    refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero ?_ ?_)
    · rw [Ne, cpow_eq_zero_iff, not_and_or]
      exact Or.inl (ofReal_ne_zero.2 (by positivity))
    · exact inv_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num))
  have h2 : MellinConvergent thetaSq 2 :=
    (IsStrongFEPair.hasMellin (P := thetaSqPair) ⟨rfl, rfl⟩ 2).1
  have h3 : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • thetaSq t)
      (fun t ↦ ((t * (thetaOdd (I * t)).re ^ 2 : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t ht
    simp only
    rw [thetaSq_eq_ofReal ht, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one, smul_eq_mul, ofReal_mul]
  have h4 : IntegrableOn (fun t : ℝ ↦ t * (thetaOdd (I * t)).re ^ 2) (Set.Ioi 0) := by
    have h5 := (integrableOn_congr_fun h3 measurableSet_Ioi).1 h2
    exact h5.re
  have h5 : ∫ t in Set.Ioi (0 : ℝ), t * (thetaOdd (I * t)).re ^ 2 = 0 := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi h3, integral_complex_ofReal] at h1
    exact ofReal_eq_zero.1 h1
  have h6 : (fun t : ℝ ↦ t * (thetaOdd (I * t)).re ^ 2) =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ h4).1 h5
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (sq_nonneg _)
  have h7 (s : ℂ) : heckeL s = 0 := by
    rw [heckeL, mellin, integral_eq_zero_of_ae, mul_zero]
    filter_upwards [h6, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    have h8 := (mul_eq_zero.1 ht).resolve_left (ne_of_gt ht0)
    rw [thetaSq_eq_ofReal ht0, h8, ofReal_zero, smul_zero, Pi.zero_apply]
  have h8 := tendsto_heckeL
  simp only [h7] at h8
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h8)

/-- The value at 2 of the symmetric square L-function is not zero. -/
theorem symSquareL_two_ne_zero : symSquareL 2 ≠ 0 := by
  refine mul_ne_zero heckeL_two_ne_zero ?_
  rw [show (2 : ℂ) - 1 = 1 by norm_num]
  exact DirichletCharacter.LFunction_apply_one_ne_zero chiFour_ne_one

end ComplementaryLemmas.CMForm
