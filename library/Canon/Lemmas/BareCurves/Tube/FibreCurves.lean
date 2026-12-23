import Canon.Lemmas.BareCurves.Tube.ModelCurves

/-!
# Curves in the fibres of the model

Over the points `x` of the positive half line with holomorphic curves, the fibre of the model is the
plane `ℂ²` with the linear almost complex structure of some slope `ρ`, and the curves lie in a
quadric `ζ₁ ^ 2 + ζ₂ ^ 2 = c`, where `ζ₁` and `ζ₂` are holomorphic coordinates for `ρ`. The quadric
is parametrised by `w = ζ₁ - i ζ₂`, with `ζ₁ + i ζ₂ = c / w`. The piece of the quadric that is
bounded by the Lagrangians is the ring `|c| ≤ |w| ^ 2 ≤ (2 + 1 / ρ) ^ 2`, which is a disc for
`c = 0`.

## Main definitions

* `BareCurves.fibreCoord`: the coordinate `w`.
* `BareCurves.fibreLevel`: the number `c`.
* `BareCurves.fibrePoint`: the point with coordinate `w`.

## Main results

* `BareCurves.mem_modelPiece_iff_exists`: the piece is the ring.
* `BareCurves.mem_range_modelBrane_iff`: its boundary is the intersection with the Lagrangians.
* `BareCurves.mfderiv_eq_modelStructure`: a curve in the quadric is holomorphic if its coordinate is
  a holomorphic function.
* `BareCurves.isHolomorphicFunction_fibreCoord`: the converse.
-/

open Manifold Set SkeinCount TopologicalSpace
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The coordinate for the inverse slope is the inverse. -/
theorem slopeCoordinate_slopeCoordinate_inv {ρ : ℝ} (hρ : ρ ≠ 0) (z : ℂ) :
    slopeCoordinate ρ (slopeCoordinate ρ⁻¹ z) = z := by
  apply Complex.ext <;> simp [slopeCoordinate_apply, hρ]

/-- Multiplication by `i` in the coordinate. -/
theorem slopeCoordinate_I_mul {ρ : ℝ} (hρ : ρ ≠ 0) (z : ℂ) :
    slopeCoordinate ρ⁻¹ (Complex.I * z) = stretch ρ (slopeCoordinate ρ⁻¹ z) := by
  apply Complex.ext <;> simp [slopeCoordinate_apply, stretch_apply, hρ]

/-- The area form in the coordinate. -/
theorem im_conj_slopeCoordinate (ρ : ℝ) (z w : ℂ) :
    (conj (slopeCoordinate ρ⁻¹ z) * slopeCoordinate ρ⁻¹ w).im = ρ * (conj z * w).im := by
  simp [slopeCoordinate_apply, Complex.mul_im]
  ring

/-- The holomorphic coordinate of the curves in the fibres of the model. -/
def fibreCoord (ρ : ℝ) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  (slopeCoordinate ρ).comp (.proj 1) - Complex.I • (slopeCoordinate ρ).comp (.proj 2)

/-- The number `ζ₁ ^ 2 + ζ₂ ^ 2` for the curves in the fibres of the model. -/
def fibreLevel (ρ : ℝ) : ℝ := 4 - (ρ ^ 2)⁻¹

/-- The curve in the fibre `x` of the model, as a function of the coordinate. -/
def fibrePoint (x ρ : ℝ) (w : ℂ) : Fin 3 → ℂ :=
  ![x, slopeCoordinate ρ⁻¹ ((fibreLevel ρ / w + w) / 2),
    slopeCoordinate ρ⁻¹ (Complex.I * (w - fibreLevel ρ / w) / 2)]

variable {x ρ : ℝ}

/-- The coordinate of the point with coordinate `w`. -/
theorem fibreCoord_fibrePoint (hρ : ρ ≠ 0) (w : ℂ) : fibreCoord ρ (fibrePoint x ρ w) = w := by
  simp [fibreCoord, fibrePoint, slopeCoordinate_slopeCoordinate_inv hρ]
  linear_combination -((w - fibreLevel ρ / w) / 2) * Complex.I_sq

/-- The level is a product. -/
theorem fibreLevel_eq (hρ : ρ ≠ 0) : fibreLevel ρ = (2 + ρ⁻¹) * (2 - ρ⁻¹) := by
  rw [fibreLevel]
  field_simp
  ring

/-- The inner circle of the ring is smaller than the outer one. -/
theorem sqrt_abs_fibreLevel_lt (hρ : 0 < ρ) : √|fibreLevel ρ| < 2 + ρ⁻¹ := by
  have h : 0 < ρ⁻¹ := inv_pos.2 hρ
  refine (Real.sqrt_lt' (by positivity)).2 ?_
  rw [fibreLevel_eq hρ.ne', abs_mul, abs_of_pos (by positivity), sq]
  exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, by linarith⟩) (by positivity)

/-- The product of the coordinate and its partner. -/
theorem fibreLevel_div_mul {w : ℂ} (hw : √|fibreLevel ρ| ≤ ‖w‖) :
    fibreLevel ρ / w * w = fibreLevel ρ := by
  rcases eq_or_ne w 0 with rfl | h
  · rw [norm_zero, Real.sqrt_le_iff] at hw
    have h1 : fibreLevel ρ = 0 := by simpa using hw.2
    rw [mul_zero, h1, Complex.ofReal_zero]
  · exact div_mul_cancel₀ _ h

/-- Outside the inner circle the partner of the coordinate lies inside it. -/
theorem norm_fibreLevel_div_sq {w : ℂ} (hw : √|fibreLevel ρ| ≤ ‖w‖) :
    ‖fibreLevel ρ / w‖ ^ 2 ≤ |fibreLevel ρ| := by
  have h1 : ‖fibreLevel ρ / w‖ * ‖w‖ = |fibreLevel ρ| := by
    rw [← norm_mul, fibreLevel_div_mul hw, Complex.norm_real, Real.norm_eq_abs]
  rcases (Real.sqrt_nonneg |fibreLevel ρ|).eq_or_lt with h2 | h2
  · rw [eq_comm, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at h2
    simp [h2]
  · have h3 := mul_le_mul_of_nonneg_left hw (norm_nonneg (fibreLevel ρ / w))
    rw [h1] at h3
    replace h3 := le_of_mul_le_mul_right (h3.trans_eq (Real.mul_self_sqrt (abs_nonneg _)).symm) h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (Real.sq_sqrt (abs_nonneg _))

/-- **The curve in the fibre** `x` is a ring, or a disc. -/
theorem mem_modelPiece_iff_exists (hρ : 0 < ρ) {z : modelSpace} : z ∈ modelPiece x ρ ↔
    ∃ w : ℂ, ‖w‖ ∈ Icc √|fibreLevel ρ| (2 + ρ⁻¹) ∧ z.1 = fibrePoint x ρ w := by
  have h1 (k : Fin 3) :
      ((z.1 k).re + ρ⁻¹ * (z.1 k).im * Complex.I : ℂ) = slopeCoordinate ρ (z.1 k) := by
    apply Complex.ext <;> simp [slopeCoordinate_apply]
  have h2 : (4 - (ρ ^ 2)⁻¹ : ℝ) = fibreLevel ρ := rfl
  simp only [modelPiece, mem_ofPred_eq, h1, h2]
  constructor
  · rintro ⟨h3, h4, h5, h6⟩
    set a := slopeCoordinate ρ (z.1 1) + Complex.I * slopeCoordinate ρ (z.1 2) with ha
    set w := slopeCoordinate ρ (z.1 1) - Complex.I * slopeCoordinate ρ (z.1 2) with hw
    have h7 : a * w = fibreLevel ρ := by
      rw [← h4, ha, hw]
      linear_combination -(slopeCoordinate ρ (z.1 2) ^ 2) * Complex.I_sq
    have h8 : √|fibreLevel ρ| ≤ ‖w‖ := by
      rcases (abs_nonneg (fibreLevel ρ)).eq_or_lt with h8 | h8
      · rw [← h8, Real.sqrt_zero]
        exact norm_nonneg _
      · have h9 := congrArg norm h7
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h9
        refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
        have h10 : |fibreLevel ρ| ^ 2 ≤ |fibreLevel ρ| * ‖w‖ ^ 2 := by
          rw [← h9, mul_pow, h9]
          exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        rw [sq, mul_le_mul_iff_right₀ h8] at h10
        exact h10
    have h9 : fibreLevel ρ / w = a := by
      rcases eq_or_ne w 0 with h9 | h9
      · rw [h9, mul_zero, eq_comm, Complex.ofReal_eq_zero] at h7
        rw [h7, abs_zero, sq_nonpos_iff, norm_eq_zero] at h5
        rw [h5, h9, div_zero]
      · rw [← h7, mul_div_cancel_right₀ _ h9]
    refine ⟨w, ⟨h8, h6⟩, funext fun k => ?_⟩
    have h10 : (a + w) / 2 = slopeCoordinate ρ (z.1 1) := by
      rw [ha, hw]
      ring
    have h11 : Complex.I * (w - a) / 2 = slopeCoordinate ρ (z.1 2) := by
      rw [ha, hw]
      linear_combination -slopeCoordinate ρ (z.1 2) * Complex.I_sq
    fin_cases k
    · exact h3
    · show z.1 1 = slopeCoordinate ρ⁻¹ ((fibreLevel ρ / w + w) / 2)
      rw [h9, h10]
      simpa using (slopeCoordinate_slopeCoordinate_inv (inv_ne_zero hρ.ne') (z.1 1)).symm
    · show z.1 2 = slopeCoordinate ρ⁻¹ (Complex.I * (w - fibreLevel ρ / w) / 2)
      rw [h9, h11]
      simpa using (slopeCoordinate_slopeCoordinate_inv (inv_ne_zero hρ.ne') (z.1 2)).symm
  · rintro ⟨w, hw, h3⟩
    have h4 : slopeCoordinate ρ (z.1 1) = (fibreLevel ρ / w + w) / 2 := by
      rw [h3]
      exact slopeCoordinate_slopeCoordinate_inv hρ.ne' _
    have h5 : slopeCoordinate ρ (z.1 2) = Complex.I * (w - fibreLevel ρ / w) / 2 := by
      rw [h3]
      exact slopeCoordinate_slopeCoordinate_inv hρ.ne' _
    rw [h4, h5]
    have h6 := fibreLevel_div_mul hw.1
    refine ⟨congrFun h3 0, ?_, ?_, ?_⟩
    · linear_combination h6 + (w - fibreLevel ρ / w) ^ 2 / 4 * Complex.I_sq
    · refine le_of_eq_of_le (congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_) (norm_fibreLevel_div_sq hw.1)
      linear_combination (w - fibreLevel ρ / w) / 2 * Complex.I_sq
    · refine le_of_eq_of_le (congrArg norm ?_) hw.2
      linear_combination -((w - fibreLevel ρ / w) / 2) * Complex.I_sq

/-- The fibres with curves at the times `0` and `1`. -/
theorem fibreLevel_of_mem {t : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t) : 0 < x ∧
    (x = 1 ∧ 0 < fibreLevel (modelSlope t x) ∨ x = 2 ∧ fibreLevel (modelSlope t x) < 0 ∨
      (x ≠ 1 ∧ x ≠ 2) ∧ fibreLevel (modelSlope t x) = 0) := by
  rcases modelPoints_cases ht hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h0, h1, h2, h, -⟩
  · norm_num [h, fibreLevel]
  · norm_num [h, fibreLevel]
  · exact ⟨h0, .inr (.inr ⟨⟨h1, h2⟩, by norm_num [h, fibreLevel]⟩)⟩

/-- **The boundary of the curves in the fibres** consists of the points on the Lagrangians. -/
theorem mem_range_modelBrane_iff (hρ : 0 < ρ) (hx : 0 < x ∧ (x = 1 ∧ 0 < fibreLevel ρ ∨
    x = 2 ∧ fibreLevel ρ < 0 ∨ (x ≠ 1 ∧ x ≠ 2) ∧ fibreLevel ρ = 0)) {z : modelSpace} {w : ℂ}
    (hw : √|fibreLevel ρ| ≤ ‖w‖) (hz : z.1 = fibrePoint x ρ w) : z ∈ range modelBrane ↔
      ‖w‖ = 2 + ρ⁻¹ ∨ 0 < √|fibreLevel ρ| ∧ ‖w‖ = √|fibreLevel ρ| := by
  obtain ⟨hx, hx'⟩ := hx
  have h0 := fibreLevel_div_mul hw
  have hc := fibreLevel_eq hρ.ne'
  have hρ' : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have hρ0 : 0 < ρ⁻¹ := inv_pos.2 hρ
  have h1 : z.1 0 = x := congrFun hz 0
  have h2 : z.1 1 = slopeCoordinate ρ⁻¹ ((fibreLevel ρ / w + w) / 2) := congrFun hz 1
  have h3 : z.1 2 = slopeCoordinate ρ⁻¹ (Complex.I * (w - fibreLevel ρ / w) / 2) := congrFun hz 2
  set a : ℂ := fibreLevel ρ / w
  have h4 : a.re * w.re - a.im * w.im = fibreLevel ρ := by
    simpa using congrArg Complex.re h0
  have h5 : a.re * w.im + a.im * w.re = 0 := by
    simpa using congrArg Complex.im h0
  have h6 : (z.1 1).re = (a.re + w.re) / 2 ∧ (z.1 1).im = ρ * ((a.im + w.im) / 2) ∧
      (z.1 2).re = (a.im - w.im) / 2 ∧ (z.1 2).im = ρ * ((w.re - a.re) / 2) := by
    rw [h2, h3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [slopeCoordinate_apply]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hna : (a.re ^ 2 + a.im ^ 2) * ‖w‖ ^ 2 = fibreLevel ρ ^ 2 := by
    rw [hn]
    linear_combination (a.re * w.re - a.im * w.im + fibreLevel ρ) * h4 +
      (a.re * w.im + a.im * w.re) * h5
  have hs : √|fibreLevel ρ| ^ 2 = |fibreLevel ρ| := Real.sq_sqrt (abs_nonneg _)
  rw [mem_range_modelBrane, h1, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.ofReal_im,
    Complex.ofReal_re]
  simp only [IsOnMeridian, Matrix.cons_val_zero, Matrix.cons_val_one, h6.1, h6.2.1, h6.2.2.1,
    h6.2.2.2]
  constructor
  · rintro (⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨-, -, h8, h9⟩)
    · have h10 : 0 < fibreLevel ρ := by
        rcases hx' with h | h | h
        exacts [h.2, by linarith [h.1], (h.1.1 h7).elim]
      have h11 : a.im = -w.im := by linarith [(mul_eq_zero.1 h8).resolve_left hρ.ne']
      have h12 : a.re = w.re := by linarith [(mul_eq_zero.1 h9).resolve_left hρ.ne']
      refine .inr ⟨Real.sqrt_pos.2 (abs_pos.2 h10.ne'), (Real.sqrt_eq_iff_mul_self_eq
        (abs_nonneg _) (norm_nonneg _)).2 ?_ |>.symm⟩
      rw [abs_of_pos h10, ← sq, hn, ← h4, h11, h12]
      ring
    · have h10 : fibreLevel ρ < 0 := by
        rcases hx' with h | h | h
        exacts [by linarith [h.1], h.2, (h.1.2 h7).elim]
      have h11 : a.re = -w.re := by linarith
      have h12 : a.im = w.im := by linarith
      refine .inr ⟨Real.sqrt_pos.2 (abs_pos.2 h10.ne), (Real.sqrt_eq_iff_mul_self_eq
        (abs_nonneg _) (norm_nonneg _)).2 ?_ |>.symm⟩
      rw [abs_of_neg h10, ← sq, hn, ← h4, h11, h12]
      ring
    · refine .inl ((pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_)
      rw [hn]
      linear_combination 2 * h8 + 2 * ρ⁻¹ * h9 - h4 - hc -
        ((w.re ^ 2 + w.im ^ 2 - a.re ^ 2 - a.im ^ 2) / 2) * hρ'
  · have hna' (h : 0 < ‖w‖) {r : ℝ} (hr : r * ‖w‖ ^ 2 = fibreLevel ρ ^ 2) :
        a.re ^ 2 + a.im ^ 2 = r :=
      mul_right_cancel₀ (pow_pos h 2).ne' (hna.trans hr.symm)
    rintro (h7 | ⟨h7, h8⟩)
    · have h8 : a.re ^ 2 + a.im ^ 2 = (2 - ρ⁻¹) ^ 2 := hna' (by rw [h7]; positivity) (by
        rw [h7, hc]
        ring)
      rw [h7] at hn
      refine .inr (.inr ⟨trivial, hx, ?_, ?_⟩)
      · linear_combination h8 / 4 - hn / 4 + h4 / 2 + hc / 2
      · linear_combination -(ρ / 4) * h8 - (ρ / 4) * hn + 2 * hρ'
    · have h9 : a.re ^ 2 + a.im ^ 2 = |fibreLevel ρ| := hna' (by rwa [h8]) (by
        rw [h8, hs, ← sq, sq_abs])
      rw [h8, hs] at hn
      rcases hx' with ⟨h10, h11⟩ | ⟨h10, h11⟩ | ⟨-, h11⟩
      · rw [abs_of_pos h11] at h9 hn
        have h12 : (w.re - a.re) ^ 2 + (a.im + w.im) ^ 2 = 0 := by linarith
        obtain ⟨h13, h14⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h12
        exact .inl ⟨h10, by simp [pow_eq_zero_iff two_ne_zero |>.1 h14],
          by simp [pow_eq_zero_iff two_ne_zero |>.1 h13]⟩
      · rw [abs_of_neg h11] at h9 hn
        have h12 : (a.re + w.re) ^ 2 + (a.im - w.im) ^ 2 = 0 := by linarith
        obtain ⟨h13, h14⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h12
        exact .inr (.inl ⟨h10, by simp [pow_eq_zero_iff two_ne_zero |>.1 h13],
          by simp [pow_eq_zero_iff two_ne_zero |>.1 h14]⟩)
      · simp [h11] at h7

/-- The parametrisation is smooth, and this is its derivative. -/
theorem exists_hasFDerivAt_fibrePoint (x : ℝ) {w : ℂ} (hw : fibreLevel ρ = 0 ∨ w ≠ 0) :
    ContDiffAt ℝ ∞ (fibrePoint x ρ) w ∧ ∃ L : ℂ →L[ℝ] Fin 3 → ℂ,
      HasFDerivAt (fibrePoint x ρ) L w ∧ ∀ v, L v =
        ![0, slopeCoordinate ρ⁻¹ ((1 - fibreLevel ρ / w ^ 2) / 2 * v),
          slopeCoordinate ρ⁻¹ (Complex.I * ((1 + fibreLevel ρ / w ^ 2) / 2 * v))] := by
  have h1 : HasDerivAt (fun w : ℂ => fibreLevel ρ / w) (-fibreLevel ρ / w ^ 2) w ∧
      ContDiffAt ℂ ∞ (fun w : ℂ => fibreLevel ρ / w) w := by
    rcases hw with h | h
    · simpa [h] using ⟨hasDerivAt_const w (0 : ℂ), contDiffAt_const⟩
    · exact ⟨by simpa [div_eq_mul_inv] using (hasDerivAt_inv h).const_mul (fibreLevel ρ : ℂ),
        contDiffAt_const.div contDiffAt_id h⟩
  have h2 : HasDerivAt (fun w : ℂ => (fibreLevel ρ / w + w) / 2) ((1 - fibreLevel ρ / w ^ 2) / 2)
      w := ((h1.1.add (hasDerivAt_id w)).div_const 2).congr_deriv (by ring)
  have h3 : HasDerivAt (fun w : ℂ => Complex.I * (w - fibreLevel ρ / w) / 2)
      (Complex.I * ((1 + fibreLevel ρ / w ^ 2) / 2)) w :=
    ((((hasDerivAt_id w).sub h1.1).const_mul Complex.I).div_const 2).congr_deriv (by ring)
  have h4 : ContDiffAt ℂ ∞ (fun w : ℂ => (fibreLevel ρ / w + w) / 2) w :=
    (h1.2.add contDiffAt_id).div_const 2
  have h5 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.I * (w - fibreLevel ρ / w) / 2) w :=
    (contDiffAt_const.mul (contDiffAt_id.sub h1.2)).div_const 2
  refine ⟨contDiffAt_pi.2 fun k => ?_, .pi ![0, (slopeCoordinate ρ⁻¹).comp
    (((1 - fibreLevel ρ / w ^ 2) / 2) • .id ℝ ℂ), (slopeCoordinate ρ⁻¹).comp
      ((Complex.I * ((1 + fibreLevel ρ / w ^ 2) / 2)) • .id ℝ ℂ)], hasFDerivAt_pi.2 fun k => ?_,
        fun v => funext fun k => ?_⟩
  · fin_cases k
    · exact contDiffAt_const
    · exact (slopeCoordinate ρ⁻¹).contDiff.contDiffAt.comp w (h4.restrict_scalars ℝ)
    · exact (slopeCoordinate ρ⁻¹).contDiff.contDiffAt.comp w (h5.restrict_scalars ℝ)
  · fin_cases k
    · exact hasFDerivAt_const _ _
    · refine ((slopeCoordinate ρ⁻¹).hasFDerivAt.comp w
        (h2.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
      ext v
      simp [mul_comm]
    · refine ((slopeCoordinate ρ⁻¹).hasFDerivAt.comp w
        (h3.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
      ext v
      simp [mul_comm]
  · fin_cases k <;> simp [mul_assoc]

open FurtherProofs.OoguriVafa (partialDeriv)

section Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {u : S → modelSpace} {f : S → ℂ}

/-- The derivative of a curve in a fibre that is given by the coordinate. -/
theorem mfderiv_of_eq_fibrePoint (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (hf0 : ∀ p, fibreLevel ρ = 0 ∨ f p ≠ 0) (hu : ∀ p, (u p).1 = fibrePoint x ρ (f p)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u ∧ ∀ p (v : EuclideanSpace ℝ (Fin 2)),
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p v) =
        let η : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p v
        ![0, slopeCoordinate ρ⁻¹ ((1 - fibreLevel ρ / f p ^ 2) / 2 * η),
          slopeCoordinate ρ⁻¹ (Complex.I * ((1 + fibreLevel ρ / f p ^ 2) / 2 * η))] := by
  have h1 : (fun p => (u p : Fin 3 → ℂ)) = fibrePoint x ρ ∘ f := funext hu
  have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u := contMDiff_opens_iff.2 (h1 ▸ fun p =>
    (exists_hasFDerivAt_fibrePoint x (hf0 p)).1.contMDiffAt.comp p (hf p))
  refine ⟨h2, fun p v => ?_⟩
  obtain ⟨-, L, h3, h4⟩ := exists_hasFDerivAt_fibrePoint x (hf0 p)
  have h5 := (h3.hasMFDerivAt.comp p (hf.mdifferentiableAt (by simp)).hasMFDerivAt)
    |>.congr_of_eventuallyEq (.of_forall hu : (fun p => (u p : Fin 3 → ℂ)) =ᶠ[nhds p] _)
  have h6 := ((contMDiff_subtype_val (n := ∞) (u p)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p (h2.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [mfderiv_opens_subtype_val] at h6
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => A v)
    (hasMFDerivAt_unique h6 h5)).trans (h4 _)

variable {t : ℝ} (hx : 0 < x) (hρ : modelSlope t x = ρ)

include hx hρ in
/-- The almost complex structure in the fibre. -/
theorem modelStructure_apply {z : modelSpace} (hz : z.1 0 = x) (v : Fin 3 → ℂ) :
    (show Fin 3 → ℂ from modelStructure t z v) =
      ![z.1 0 * stretch 1 ((z.1 0)⁻¹ * v 0), stretch ρ (v 1), stretch ρ (v 2)] := by
  refine (productStructure_apply 1 (modelSlope t) z v).trans ?_
  rw [hz, Complex.norm_real, Real.norm_of_nonneg hx.le, hρ]

include hx hρ in
/-- A curve in a fibre is **holomorphic** if its coordinate is a holomorphic function. -/
theorem mfderiv_eq_modelStructure (hf : IsHolomorphicFunction f)
    (hf0 : ∀ p, fibreLevel ρ = 0 ∨ f p ≠ 0) (hu : ∀ p, (u p).1 = fibrePoint x ρ (f p)) (p : S) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 0 (1 : ℝ)) =
      modelStructure t (u p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 1 (1 : ℝ))) := by
  have h1 : ρ ≠ 0 := hρ ▸ (modelSlope_pos t x).ne'
  obtain ⟨-, h2⟩ := mfderiv_of_eq_fibrePoint hf.1 hf0 hu
  refine (h2 p _).trans (Eq.trans ?_ (congrArg (fun v : Fin 3 → ℂ =>
    (show Fin 3 → ℂ from modelStructure t (u p) v)) (h2 p (EuclideanSpace.single 1 1))).symm)
  refine Eq.trans ?_ (modelStructure_apply hx hρ (congrFun (hu p) 0) _).symm
  funext k
  fin_cases k
  · simp
  · show slopeCoordinate ρ⁻¹ ((1 - fibreLevel ρ / f p ^ 2) / 2 * partialDeriv f 0 p) =
      stretch ρ (slopeCoordinate ρ⁻¹ ((1 - fibreLevel ρ / f p ^ 2) / 2 * partialDeriv f 1 p))
    rw [← slopeCoordinate_I_mul h1, hf.2, mul_left_comm]
  · show slopeCoordinate ρ⁻¹ (Complex.I * ((1 + fibreLevel ρ / f p ^ 2) / 2 * partialDeriv f 0 p)) =
      stretch ρ (slopeCoordinate ρ⁻¹ (Complex.I * ((1 + fibreLevel ρ / f p ^ 2) / 2 *
        partialDeriv f 1 p)))
    rw [← slopeCoordinate_I_mul h1, hf.2, mul_left_comm _ Complex.I]

/-- The coordinate of a holomorphic curve in a fibre is a holomorphic function. -/
theorem isHolomorphicFunction_fibreCoord (hx : 0 < x) {u : BareMap (range modelBrane)}
    (hu : u.IsHolomorphic fun _ => modelStructure t) (hux : ∀ p, (u.toFun p).1 0 = x) :
    IsHolomorphicFunction fun p => fibreCoord (modelSlope t x) (u.toFun p).1 := by
  have h1 (p) : modelSlope t ‖(u.toFun p).1 0‖ = modelSlope t x := by
    rw [hux, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h2 {j : Fin 3} (hj : j ≠ 0) := isHolomorphicFunction_slopeCoordinate hu h1 hj
  have h3 : (fun p => fibreCoord (modelSlope t x) (u.toFun p).1) = fun p =>
      slopeCoordinate (modelSlope t x) ((u.toFun p).1 1) +
        -Complex.I * slopeCoordinate (modelSlope t x) ((u.toFun p).1 2) :=
    funext fun p => by simp [fibreCoord, sub_eq_add_neg]
  rw [h3]
  exact (h2 (j := 1) (by simp)).add ((h2 (j := 2) (by simp)).comp (A := fun z => -Complex.I * z)
    fun p => by fun_prop)

end Curves

end BareCurves
