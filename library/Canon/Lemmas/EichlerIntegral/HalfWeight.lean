import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The half-integral automorphy factor on the closed lower half plane

For `γ = (a b; c d)` the branch of `(c z + d) ^ (-1/2)` that is principal in the open lower half
plane extends analytically to every real point other than the pole. It is multiplicative up to
one sign for each pair of matrices.

## Main results

* `EichlerIntegral.halfWeight_sq_mul`
* `EichlerIntegral.analyticAt_halfWeight`
* `EichlerIntegral.exists_halfWeight_mul`
-/

noncomputable section

open Complex Matrix Filter Topology ModularGroup
open scoped MatrixGroups ComplexConjugate

namespace EichlerIntegral

/-- The denominator `c z + d`. -/
def moebDen {K : Type*} [Field K] (γ : SL(2, ℤ)) (z : K) : K := (γ 1 0 : K) * z + (γ 1 1 : K)

/-- The image `(a z + b) / (c z + d)`. -/
def moeb {K : Type*} [Field K] (γ : SL(2, ℤ)) (z : K) : K :=
  ((γ 0 0 : K) * z + (γ 0 1 : K)) / moebDen γ z

section Field

variable {K : Type*} [Field K] (A B : SL(2, ℤ)) (z : K)

/-- The entries of a product of two by two matrices. -/
theorem coe_mul_apply (i k : Fin 2) : (A * B) i k = A i 0 * B 0 k + A i 1 * B 1 k := by
  rw [show ((A * B) i k : ℤ) = ((A : Matrix (Fin 2) (Fin 2) ℤ) * B) i k from rfl,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The denominators of Möbius maps satisfy the cocycle rule. -/
theorem moebDen_mul (h : moebDen B z ≠ 0) :
    moebDen (A * B) z = moebDen A (moeb B z) * moebDen B z := by
  simp only [moebDen, moeb] at h ⊢
  rw [coe_mul_apply, coe_mul_apply, add_mul, mul_assoc (A 1 0 : K), div_mul_cancel₀ _ h]
  push_cast
  ring

/-- The Möbius map of a product is the composite. -/
theorem moeb_mul (h : moebDen B z ≠ 0) : moeb (A * B) z = moeb A (moeb B z) := by
  have hm := moebDen_mul A B z h
  conv_lhs => rw [moeb, hm, coe_mul_apply, coe_mul_apply]
  conv_rhs => rw [moeb, ← mul_div_mul_right _ _ h, add_mul, mul_assoc]
  congr 1
  rw [moeb, div_mul_cancel₀ _ h]
  push_cast
  simp only [moebDen]
  ring

/-- The entries of an element of `SL(2, ℤ)` have determinant one. -/
theorem det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← det_fin_two, γ.det_coe]

/-- The denominator of the inversion is the point. -/
theorem moebDen_S : moebDen S z = z := by simp [moebDen, coe_S]

/-- The inversion sends `z` to `-1 / z`. -/
theorem moeb_S : moeb S z = -1 / z := by simp [moeb, moebDen_S, coe_S]

/-- A translation has denominator one. -/
theorem moebDen_T_zpow (n : ℤ) : moebDen (T ^ n) z = 1 := by simp [moebDen, coe_T_zpow]

/-- A power of the translation adds its exponent. -/
theorem moeb_T_zpow (n : ℤ) : moeb (T ^ n) z = z + n := by
  simp [moeb, moebDen_T_zpow, coe_T_zpow]

end Field

/-- The denominator commutes with the inclusion of the reals. -/
theorem moebDen_ofReal (γ : SL(2, ℤ)) (x : ℝ) : ((moebDen γ x : ℝ) : ℂ) = moebDen γ (x : ℂ) := by
  simp [moebDen]

/-- The Möbius map commutes with the inclusion of the reals. -/
theorem moeb_ofReal (γ : SL(2, ℤ)) (x : ℝ) : ((moeb γ x : ℝ) : ℂ) = moeb γ (x : ℂ) := by
  simp [moeb, moebDen]

/-- The denominator commutes with the inclusion of the rationals. -/
theorem moebDen_ratCast (γ : SL(2, ℤ)) (x : ℚ) : ((moebDen γ x : ℚ) : ℝ) = moebDen γ (x : ℝ) := by
  simp [moebDen]

/-- The Möbius map commutes with the inclusion of the rationals. -/
theorem moeb_ratCast (γ : SL(2, ℤ)) (x : ℚ) : ((moeb γ x : ℚ) : ℝ) = moeb γ (x : ℝ) := by
  simp [moeb, moebDen]

/-- The sign of the imaginary part is kept. -/
theorem im_moeb (γ : SL(2, ℤ)) (z : ℂ) : (moeb γ z).im = z.im / normSq (moebDen γ z) := by
  have h := congr_arg (fun n : ℤ => (n : ℝ)) (det_eq γ)
  push_cast at h
  rw [moeb, div_im, moebDen]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero, add_zero]
  rw [← sub_div]
  congr 1
  linear_combination z.im * h

/-- The branch of `(c z + d) ^ (-1/2)` continued from the lower half plane. -/
def halfWeight (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  if 0 < γ 1 0 then cexp (Real.pi / 4 * I) * (I * moebDen γ z) ^ (-(1 / 2 : ℂ))
  else if γ 1 0 < 0 then cexp (-(Real.pi / 4 * I)) * (-(I * moebDen γ z)) ^ (-(1 / 2 : ℂ))
  else moebDen γ z ^ (-(1 / 2 : ℂ))

/-- The square of the inverse square root is the inverse. -/
theorem cpow_neg_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (-(1 / 2 : ℂ))) ^ 2 * w = 1 := by
  rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by norm_num, cpow_neg_one,
    inv_mul_cancel₀ hw]

/-- The square of `exp (π i / 4)` is `i`. -/
theorem exp_pi_div_four_sq : cexp (Real.pi / 4 * I) ^ 2 = I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I by
    push_cast; ring, exp_pi_div_two_mul_I]

/-- The square of the half-weight factor times the denominator is one. -/
theorem halfWeight_sq_mul (γ : SL(2, ℤ)) {z : ℂ} (h : moebDen γ z ≠ 0) :
    halfWeight γ z ^ 2 * moebDen γ z = 1 := by
  rw [halfWeight]
  split_ifs
  · rw [mul_pow, exp_pi_div_four_sq]
    linear_combination cpow_neg_half_sq (mul_ne_zero I_ne_zero h)
  · rw [Complex.exp_neg, mul_pow, inv_pow, exp_pi_div_four_sq, inv_I]
    linear_combination cpow_neg_half_sq (neg_ne_zero.2 (mul_ne_zero I_ne_zero h))
  · exact cpow_neg_half_sq h

/-- The half-weight factor is non-zero off the pole. -/
theorem halfWeight_ne_zero (γ : SL(2, ℤ)) {z : ℂ} (h : moebDen γ z ≠ 0) :
    halfWeight γ z ≠ 0 := fun h0 => by
  have := halfWeight_sq_mul γ h
  simp [h0] at this

/-- The imaginary part of the denominator. -/
theorem im_moebDen (γ : SL(2, ℤ)) (z : ℂ) : (moebDen γ z).im = γ 1 0 * z.im := by
  simp [moebDen]

/-- The branch is holomorphic at every point of the closed lower half plane off the pole. -/
theorem analyticAt_halfWeight (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im ≤ 0)
    (h : moebDen γ z ≠ 0) : AnalyticAt ℂ (halfWeight γ) z := by
  have hd : AnalyticAt ℂ (moebDen γ) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hslit : ∀ σ : ℂ, (σ = I ∧ 0 < γ 1 0) ∨ (σ = -I ∧ γ 1 0 < 0) →
      σ * moebDen γ z ∈ slitPlane := by
    intro σ hσ
    rw [mem_slitPlane_iff]
    by_cases h0 : (moebDen γ z).im = 0
    · refine Or.inr ?_
      have : (moebDen γ z).re ≠ 0 := fun h1 => h (Complex.ext h1 h0)
      rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simpa using this
    · refine Or.inl ?_
      rw [im_moebDen] at h0
      have hzi : z.im < 0 := lt_of_le_of_ne hz fun h1 => h0 (by rw [h1, mul_zero])
      rcases hσ with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · rw [I_mul_re, im_moebDen]
        have := mul_neg_of_pos_of_neg (Int.cast_pos.2 hc : (0 : ℝ) < γ 1 0) hzi
        linarith
      · rw [neg_mul, neg_re, I_mul_re, neg_neg, im_moebDen]
        exact mul_pos_of_neg_of_neg (Int.cast_lt_zero.2 hc) hzi
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have he : halfWeight γ =
        fun w => cexp (-(Real.pi / 4 * I)) * ((-I) * moebDen γ w) ^ (-(1 / 2 : ℂ)) := by
      funext w
      rw [halfWeight, if_neg hc.not_gt, if_pos hc, neg_mul]
    rw [he]
    exact analyticAt_const.mul
      ((analyticAt_const.mul hd).cpow analyticAt_const (hslit (-I) (Or.inr ⟨rfl, hc⟩)))
  · have he : halfWeight γ = fun _ => (γ 1 1 : ℂ) ^ (-(1 / 2 : ℂ)) := by
      funext w
      rw [halfWeight, hc, if_neg (lt_irrefl _), if_neg (lt_irrefl _), moebDen, hc]
      simp
    rw [he]
    exact analyticAt_const
  · have he : halfWeight γ =
        fun w => cexp (Real.pi / 4 * I) * (I * moebDen γ w) ^ (-(1 / 2 : ℂ)) := by
      funext w
      rw [halfWeight, if_pos hc]
    rw [he]
    exact analyticAt_const.mul
      ((analyticAt_const.mul hd).cpow analyticAt_const (hslit I (Or.inl ⟨rfl, hc⟩)))

/-- The branches are multiplicative up to one sign. -/
theorem exists_halfWeight_mul (A B : SL(2, ℤ)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℂ, z.im ≤ 0 → moebDen B z ≠ 0 → moebDen (A * B) z ≠ 0 →
      halfWeight (A * B) z = σ * (halfWeight A (moeb B z) * halfWeight B z) := by
  set U : Set ℂ := {z | z.im ≤ 0 ∧ moebDen B z ≠ 0 ∧ moebDen (A * B) z ≠ 0}
  set r : ℂ → ℂ := fun z => halfWeight (A * B) z / (halfWeight A (moeb B z) * halfWeight B z)
  have hmem : ∀ z ∈ U, moebDen A (moeb B z) ≠ 0 := fun z hz h0 => hz.2.2 (by
    rw [moebDen_mul A B z hz.2.1, h0, zero_mul])
  have hlow : ∀ z ∈ U, (moeb B z).im ≤ 0 := fun z hz => by
    rw [im_moeb]
    exact div_nonpos_of_nonpos_of_nonneg hz.1 (normSq_nonneg _)
  have hsub : {z : ℂ | z.im < 0} ⊆ U := fun z hz => by
    have hne : ∀ γ : SL(2, ℤ), moebDen γ z ≠ 0 := fun γ h => by
      have h1 := congr_arg Complex.im h
      rw [im_moebDen, zero_im, mul_eq_zero] at h1
      have hc : γ 1 0 = 0 := by
        rcases h1 with h1 | h1
        · exact_mod_cast h1
        · exact absurd h1 (ne_of_lt hz)
      have hdet := det_eq γ
      rw [moebDen, hc, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
      rw [hc, h] at hdet
      simp at hdet
    exact ⟨le_of_lt hz, hne B, hne (A * B)⟩
  have hpre : IsPreconnected U := (convex_halfSpace_im_lt 0).isPreconnected.subset_closure hsub
    fun z hz => by
      rw [closure_setOfPred_im_lt]
      exact hz.1
  have hcont : ContinuousOn r U := fun z hz => by
    refine (ContinuousAt.div (analyticAt_halfWeight _ hz.1 hz.2.2).continuousAt
      (ContinuousAt.mul (ContinuousAt.comp (analyticAt_halfWeight _ (hlow z hz)
        (hmem z hz)).continuousAt ?_) (analyticAt_halfWeight _ hz.1 hz.2.1).continuousAt)
      (mul_ne_zero (halfWeight_ne_zero _ (hmem z hz))
        (halfWeight_ne_zero _ hz.2.1))).continuousWithinAt
    exact ((continuousAt_id.const_mul _).add continuousAt_const).div
      ((continuousAt_id.const_mul _).add continuousAt_const) hz.2.1
  have hrange : Set.MapsTo r U {1, -1} := fun z hz => by
    have h1 := halfWeight_sq_mul (A * B) hz.2.2
    have h2 := halfWeight_sq_mul A (hmem z hz)
    have h3 := halfWeight_sq_mul B hz.2.1
    rw [moebDen_mul A B z hz.2.1] at h1
    have : r z ^ 2 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero
        (halfWeight_ne_zero _ (hmem z hz)) (halfWeight_ne_zero _ hz.2.1)))]
      refine mul_right_cancel₀ (mul_ne_zero (hmem z hz) hz.2.1) ?_
      linear_combination h1 - h2 * (halfWeight B z ^ 2 * moebDen B z) - h3
    exact sq_eq_one_iff.1 this
  set z₀ : ℂ := -I
  have hz₀ : z₀ ∈ U := hsub (by simp [z₀])
  refine ⟨r z₀, hrange hz₀, fun z h1 h2 h3 => ?_⟩
  have he : r z = r z₀ := hpre.constant_of_mapsTo (Set.toFinite _).isDiscrete hcont hrange
    ⟨h1, h2, h3⟩ hz₀
  rw [← he]
  exact (div_mul_cancel₀ _ (mul_ne_zero (halfWeight_ne_zero _ (hmem z ⟨h1, h2, h3⟩))
    (halfWeight_ne_zero _ h2))).symm

/-- The half-weight factor of the inversion. -/
theorem halfWeight_S (z : ℂ) :
    halfWeight S z = cexp (Real.pi / 4 * I) * (I * z) ^ (-(1 / 2 : ℂ)) := by
  rw [halfWeight, moebDen_S, if_pos (by simp [coe_S])]

/-- A translation has half-weight factor one. -/
theorem halfWeight_T_zpow (n : ℤ) (z : ℂ) : halfWeight (T ^ n) z = 1 := by
  simp [halfWeight, moebDen_T_zpow, coe_T_zpow]

/-- The phases `exp (± π i / 4)` cancel. -/
theorem exp_neg_pi_div_four_mul (w : ℂ) :
    cexp (Real.pi / 4 * I) * (cexp (-(Real.pi / 4 * I)) * w) = w := by
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- On the upper half plane the conjugate branch for `S` is the principal one. -/
theorem conj_halfWeight_S {τ : ℂ} (hτ : 0 < τ.im) :
    conj (halfWeight S (conj τ)) = cexp (-(Real.pi / 4 * I)) * (-I * τ) ^ (-(1 / 2 : ℂ)) := by
  rw [halfWeight_S, map_mul, ← exp_conj, show I * conj τ = conj (-I * τ) by simp,
    conj_cpow _ _ (by
      rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
      exact Or.inl (by simpa using hτ.le)), conj_conj,
    show conj (Real.pi / 4 * I) = -(Real.pi / 4 * I) by simp [conj_ofReal, map_ofNat],
    show conj (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) by simp [map_ofNat]]

/-- On the real axis the branch for `S` is `sgn x` times the principal `(-i x) ^ (-1/2)`. -/
theorem sign_mul_sqrt_eq {x : ℝ} (hx : x ≠ 0) :
    (Real.sign x : ℂ) * (-I * x) ^ (-(1 / 2 : ℂ)) =
      cexp (Real.pi / 4 * I) * halfWeight S x := by
  have hI : (I : ℂ) ^ (-(1 / 2 : ℂ)) = cexp (-(Real.pi / 4 * I)) := by
    rw [cpow_def_of_ne_zero I_ne_zero, log_I]
    congr 1
    ring
  have hnI : (-I : ℂ) ^ (-(1 / 2 : ℂ)) = cexp (Real.pi / 4 * I) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I]
    congr 1
    ring
  have hmul : ∀ {r : ℝ}, 0 < r → ∀ {c : ℂ}, c ≠ 0 →
      ((r : ℂ) * c) ^ (-(1 / 2 : ℂ)) = (r : ℂ) ^ (-(1 / 2 : ℂ)) * c ^ (-(1 / 2 : ℂ)) := by
    intro r hr c hc
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hc),
      cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), cpow_def_of_ne_zero hc,
      log_ofReal_mul hr hc, ofReal_log hr.le, ← Complex.exp_add]
    ring_nf
  rw [halfWeight_S]
  rcases lt_or_gt_of_ne hx with h | h
  · have hn : 0 < -x := neg_pos.2 h
    rw [Real.sign_of_neg h, show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
      show I * (x : ℂ) = ((-x : ℝ) : ℂ) * -I by push_cast; ring,
      hmul hn I_ne_zero, hmul hn (neg_ne_zero.2 I_ne_zero), hI, hnI]
    have e : cexp (Real.pi / 4 * I) ^ 4 = -1 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, exp_pi_div_four_sq, I_sq]
    have he : cexp (Real.pi / 4 * I) * cexp (-(Real.pi / 4 * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    push_cast
    linear_combination (-((-(x : ℂ)) ^ (-(1 / 2 : ℂ))) * cexp (-(Real.pi / 4 * I))) * e +
      ((-(x : ℂ)) ^ (-(1 / 2 : ℂ)) * cexp (Real.pi / 4 * I) ^ 3) * he
  · rw [Real.sign_of_pos h, show -I * (x : ℂ) = (x : ℂ) * -I by ring,
      show I * (x : ℂ) = (x : ℂ) * I by ring, hmul h I_ne_zero,
      hmul h (neg_ne_zero.2 I_ne_zero), hI, hnI, ofReal_one, one_mul]
    rw [mul_comm ((x : ℂ) ^ (-(1 / 2 : ℂ))) (cexp (-(Real.pi / 4 * I))),
      exp_neg_pi_div_four_mul]
    ring

end EichlerIntegral
