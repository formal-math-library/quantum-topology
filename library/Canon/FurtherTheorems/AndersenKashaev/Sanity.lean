/-
Tests of the functions of Andersen and Kashaev for the knots `4₁` and `5₂`.
-/
import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.FurtherTheorems.AndersenKashaev.ChiFiveTwo
import Canon.Lemmas.FurtherTheorems.AndersenKashaev.FigureEightSymmetry
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.FurtherTheorems.AndersenKashaev

/-!
# Tests of the state integrals of the first two hyperbolic knots

* Both integrals are the same over all horizontal lines in the lower half of the strip, so that
  `ℝ - i0` has one meaning, and both functions are unchanged by `b ↦ b⁻¹`.
* For the figure-eight knot the values are real, a change of the sign of `x` multiplies them by an
  exponential, the value at `x = 0` is the known integral of `Φ_b(-y) / Φ_b(y)`, which at `b = 1` is
  given exactly by the volume and for `b → 0` decays at the rate of the volume, and the Laplace
  transform is the square of a modulus, the partition function that the source computes.
* For the knot `5₂` the function is even, the value at `x = 0` is a known state integral, which is
  not always zero, and the Laplace transform gives the partition functions of the source's ideal
  triangulation.
-/

noncomputable section

namespace FurtherTheorems.AndersenKashaev

namespace ChiTest

open Complex MeasureTheory Filter QuantisationTheory.FiveTwo StateIntegral QuantumTeichmuller
open scoped Real Topology ComplexConjugate

/-! ### The figure-eight knot -/

/-- The integral does not depend on the horizontal line. -/
theorem chiFigureEight_line {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < (b + b⁻¹).re / 2) (x : ℝ) :
    chiFigureEight b x = ∫ t : ℝ, faddeevPhiC b (x - (t - ε * I)) / faddeevPhiC b (t - ε * I) *
      exp (2 * π * I * x * (2 * (t - ε * I) - x)) := by
  have hb : IsParameter b := ⟨hre, him⟩
  have hh := hb.halfWidth_pos
  rw [chiFigureEight, show (b + b⁻¹) / 4 = ((halfWidth b / 2 : ℝ) : ℂ) by
    rw [hb.add_inv_eq]; push_cast; ring]
  exact integral_figureEightKernel_eq hb x (half_pos hh) (half_lt_self hh) h0
    (by simpa [halfWidth, AndersenKashaev.width] using h1)

/-- The values are real. -/
theorem chiFigureEight_real {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) (x : ℝ) :
    (chiFigureEight b x).im = 0 := by
  have hb : IsParameter b := ⟨hre, him⟩
  have hh := hb.halfWidth_pos
  have h1 : halfWidth b / 2 < (b + b⁻¹).re / 2 := by
    rw [hb.add_inv_eq, ofReal_re]
    linarith
  rw [← conj_eq_iff_im, chiFigureEight_line hre him (half_pos hh) h1]
  exact conj_integral_figureEightKernel hb x (half_pos hh) (half_lt_self hh)

/-- The parameters `b` and `b⁻¹` give the same function. -/
theorem chiFigureEight_inv {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) (x : ℝ) :
    chiFigureEight b⁻¹ x = chiFigureEight b x := by
  have h : ∀ z, faddeevPhiC b⁻¹ z = faddeevPhiC b z :=
    AndersenKashaev.faddeevPhiC_inv_apply hre (IsParameter.im_eq_zero_or_normSq_eq_one ⟨hre, him⟩)
  simp only [chiFigureEight, h, inv_inv, add_comm b⁻¹ b]

/-- **The symmetry of the knot**: a change of the sign of `x` multiplies the value by
`exp (-2πQx)`, `Q = b + b⁻¹`, so that `exp (-πQx) χ(x)` is even. -/
theorem chiFigureEight_neg {b : ℝ} (hb : 0 < b) (x : ℝ) :
    chiFigureEight b (-x) = exp (-(2 * π * (b + b⁻¹) * x)) * chiFigureEight b x := by
  have hp := isParameter_ofReal hb
  have hh := phiHalfWidth_pos hb
  have h1 : phiHalfWidth b / 2 < ((b : ℂ) + (b : ℂ)⁻¹).re / 2 := by
    rw [← ofReal_inv, ← ofReal_add, ofReal_re]
    exact half_lt_self hh
  have h := integral_figureEightKernel_neg hb x (half_pos hh) (half_lt_self hh)
  rw [chiFigureEight_line hp.re_pos hp.im_add_inv (half_pos hh) h1,
    chiFigureEight_line hp.re_pos hp.im_add_inv (half_pos hh) h1]
  refine h.trans ?_
  congr 3
  rw [phiHalfWidth]
  push_cast
  ring

/-- At `x = 0` the value is the integral of `Φ_b(-y) / Φ_b(y)`, the known invariant of the knot. -/
theorem chiFigureEight_zero {b ε : ℝ} (hb : 0 < b) (h0 : 0 < ε) (h1 : ε < (b + b⁻¹) / 2) :
    chiFigureEight b 0 = dilogRatioIntegral b ε := by
  have hp := isParameter_ofReal hb
  rw [chiFigureEight_line hp.re_pos hp.im_add_inv h0 (by simpa [← ofReal_inv] using h1),
    dilogRatioIntegral, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [dilogRatioIntegrand, AndersenKashaev.faddeevPhiC_ofReal hb]
  rw [show ((0 : ℝ) : ℂ) - (((-t : ℝ) : ℂ) - ε * I) = t + ε * I by push_cast; ring,
    show ((-t : ℝ) : ℂ) - ε * I = -(t + ε * I) by push_cast; ring]
  simp

/-- At `b = 1` and `x = 0` the value is given exactly by the volume of the complement. -/
theorem chiFigureEight_one_zero :
    let V : ℝ := 2 * (dilog (exp (π * I / 3))).im
    chiFigureEight 1 0 =
      ((Real.exp (V / (2 * π)) - Real.exp (-(V / (2 * π)))) / √3 : ℝ) := by
  intro V
  have h := chiFigureEight_zero (b := 1) (ε := 1 / 2) one_pos (by norm_num) (by norm_num)
  rw [ofReal_one] at h
  rw [h, dilogRatioIntegral_eq one_pos (by norm_num) (by norm_num),
    value_one_two_one (1 / 2) (by norm_num) (by norm_num), ← mul_assoc, ← exp_add]
  simp only [V]
  rw [show -(π * I * (((1 : ℝ) : ℂ) ^ 2 + (((1 : ℝ) : ℂ) ^ 2)⁻¹) / 12) + π * I / 6 = 0 by
    push_cast; ring, exp_zero, one_mul]

/-- For `b → 0` the value at `x = 0` decays at the rate of the volume of the complement. -/
theorem tendsto_log_norm_chiFigureEight_zero :
    Tendsto (fun b : ℝ => 2 * π * b ^ 2 * Real.log ‖chiFigureEight b 0‖) (𝓝[>] 0)
      (𝓝 (-(2 * (dilog (exp (π * I / 3))).im))) := by
  rw [two_mul_im_dilog_eq_figureEightVolume]
  have h : ∀ b : ℝ, 0 < b → 0 < phiHalfWidth b / 2 ∧ phiHalfWidth b / 2 < (b + b⁻¹) / 2 :=
    fun b hb => ⟨half_pos (phiHalfWidth_pos hb), half_lt_self (phiHalfWidth_pos hb)⟩
  refine (AndersenKashaev.tendsto_log_norm_dilogRatioIntegral h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [chiFigureEight_zero hb (h b hb).1 (h b hb).2]

/-- **The partition function of the complement**, up to a phase: the Laplace transform of `χ(x)` at
`λ` in `(0, 1)` is the square of the modulus of the integral of
`exp (2πi z² - 2πQλz) / Φ_b(z)`, `Q = b + b⁻¹`, over a line where it converges. -/
theorem integral_chiFigureEight_exp {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) {l d : ℝ}
    (h0 : 0 < l) (h1 : d < (b + b⁻¹).re / 2) (h2 : (b + b⁻¹).re * l / 2 < d)
    (h3 : d < (b + b⁻¹).re * l) :
    Integrable (fun x : ℝ => chiFigureEight b x * Real.exp (-(2 * π * (b + b⁻¹).re * l * x))) ∧
      ∫ x : ℝ, chiFigureEight b x * Real.exp (-(2 * π * (b + b⁻¹).re * l * x)) =
        ‖∫ t : ℝ, exp (2 * π * I * (t - d * I) ^ 2 -
          2 * π * (b + b⁻¹).re * l * (t - d * I)) / faddeevPhiC b (t - d * I)‖ ^ 2 := by
  have hb : IsParameter b := ⟨hre, him⟩
  have hQ : 0 < (b + b⁻¹).re := by
    rw [hb.add_inv_eq, ofReal_re]
    have := hb.halfWidth_pos
    positivity
  have h := integral_integral_figureEightKernel (ε := d) (μ := (b + b⁻¹).re * l) hb
    (lt_trans (by positivity) h2) (by simpa [halfWidth, AndersenKashaev.width] using h1) h2 h3
  simp only [chiFigureEight_line hre him (lt_trans (by positivity) h2) h1]
  simpa only [figureEightKernel, figureEightLaplace, mul_assoc, ofReal_mul] using h

/-! ### The knot `5₂` -/

/-- The integral does not depend on the horizontal line. -/
theorem chiFiveTwo_line {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < (b + b⁻¹).re / 2) (x : ℝ) :
    chiFiveTwo b x = exp (-(π * I / 3)) * ∫ t : ℝ,
      exp (π * I * (t - ε * I - x) * (t - ε * I + x)) / (faddeevPhiC b (t - ε * I + x) *
        faddeevPhiC b (t - ε * I - x) * faddeevPhiC b (t - ε * I)) := by
  have hb : IsParameter b := ⟨hre, him⟩
  have hh := hb.halfWidth_pos
  have h2 : ε / halfWidth b < 1 := by
    rw [div_lt_one hh]
    simpa [halfWidth, AndersenKashaev.width] using h1
  have h3 : 0 < ε / halfWidth b := by positivity
  have e : (b + b⁻¹) / 4 = ((halfWidth b / 2 : ℝ) : ℂ) := by
    rw [hb.add_inv_eq]
    push_cast
    ring
  rw [chiFiveTwo, e]
  dsimp only
  rw [integral_fiveTwo_line hb, integral_fiveTwo_line hb,
    show halfWidth b / 2 / halfWidth b = 1 / 2 by field_simp,
    lineIntegral_eq hb (Y := max (ε / halfWidth b) (1 / 2)) (κ := min (ε / halfWidth b) (1 / 2))
      (σ := -(1 / 2)) (σ' := -(ε / halfWidth b)) (max_lt h2 (by norm_num)) (lt_min h3 (by norm_num))]
  · have h4 := le_max_right (ε / halfWidth b) (1 / 2)
    have h5 := min_le_right (ε / halfWidth b) (1 / 2)
    constructor <;> norm_num
  · have h4 := le_max_left (ε / halfWidth b) (1 / 2)
    have h5 := min_le_left (ε / halfWidth b) (1 / 2)
    have h6 : |-(ε / halfWidth b)| = ε / halfWidth b := by rw [abs_neg, abs_of_pos h3]
    constructor <;> (try rw [add_zero]) <;> (try rw [h6]) <;> linarith

/-- The function is the profile of the partition functions of `5₂`. -/
theorem chiFiveTwo_eq {b : ℂ} (hb : IsParameter b) (x : ℝ) : chiFiveTwo b x = waveProfile b x := by
  have hh := hb.halfWidth_pos
  have h : halfWidth b / 2 < (b + b⁻¹).re / 2 := by
    rw [hb.add_inv_eq, ofReal_re]
    linarith
  rw [chiFiveTwo_line hb.re_pos hb.im_add_inv (half_pos hh) h, integral_fiveTwo_line hb, waveProfile,
    show halfWidth b / 2 / halfWidth b = 1 / 2 by field_simp, mul_assoc (exp _)]

/-- The function is even. -/
theorem chiFiveTwo_neg (b : ℂ) (x : ℝ) : chiFiveTwo b (-x) = chiFiveTwo b x := by
  simp only [chiFiveTwo, ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 2
  funext t
  ring_nf

/-- The parameters `b` and `b⁻¹` give the same function. -/
theorem chiFiveTwo_inv {b : ℂ} (hre : 0 < b.re) (him : (b + b⁻¹).im = 0) (x : ℝ) :
    chiFiveTwo b⁻¹ x = chiFiveTwo b x := by
  have h : ∀ z, faddeevPhiC b⁻¹ z = faddeevPhiC b z :=
    AndersenKashaev.faddeevPhiC_inv_apply hre (IsParameter.im_eq_zero_or_normSq_eq_one ⟨hre, him⟩)
  simp only [chiFiveTwo, h, inv_inv, add_comm b⁻¹ b]

/-- At `x = 0` the value is, up to the phase, the conjugate of the state integral `I_{1,3}`. -/
theorem chiFiveTwo_zero {b ε : ℝ} (hb : 0 < b) (h0 : 0 < ε) (h1 : ε < (b + b⁻¹) / 2) :
    chiFiveTwo b 0 = exp (-(π * I / 3)) * conj (value 1 3 b ε) := by
  have h := phiHalfWidth_pos hb
  have e : phiHalfWidth b = (b + b⁻¹) / 2 := rfl
  rw [chiFiveTwo_eq (isParameter_ofReal hb), waveProfile_zero hb,
    value_eq_value one_pos (by norm_num) hb h0 h1 (ε' := phiHalfWidth b / 2) (by linarith)
      (by linarith)]

/-- The function is not zero at `x = 0` for some `b`. -/
theorem exists_chiFiveTwo_zero_ne_zero : ∃ b : ℝ, 0 < b ∧ chiFiveTwo b 0 ≠ 0 := by
  obtain ⟨b, hb, h⟩ := exists_value_one_three_ne_zero
  have hh := phiHalfWidth_pos hb
  refine ⟨b, hb, ?_⟩
  rw [chiFiveTwo_zero hb (half_pos hh) (half_lt_self hh)]
  exact mul_ne_zero (exp_ne_zero _) ((map_ne_zero _).2 (h _ (half_pos hh) (half_lt_self hh)))

/-- **The partition functions of the complement**: on the source's ideal triangulation the Laplace
transform of the function gives the partition functions of the fully balanced shapes. -/
theorem hasPartitionValue_fiveTwoTriangulation :
    let X := FurtherTheory.fiveTwoTriangulation
    ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
      X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
        let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
        Integrable (fun x : ℝ => chiFiveTwo b x * Real.exp (-(x * l α.angle) / √ħ)) ∧
          α.HasPartitionValue b
            (exp (I * (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ) *
              ∫ x : ℝ, chiFiveTwo b x * Real.exp (-(x * l α.angle) / √ħ)) := by
  intro X
  have hX : IsIdealTriangulation X (Equiv.refl (Fin 3)) 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨p, hp, h⟩ := hX.exists_partitionValue
  refine ⟨_, p, hX.isGaugeInvariant, hp, fun b hre him α hα => ?_⟩
  simpa only [signedProfile, if_true, chiFiveTwo_eq ⟨hre, him⟩] using h b ⟨hre, him⟩ α hα

end ChiTest

end FurtherTheorems.AndersenKashaev

end
