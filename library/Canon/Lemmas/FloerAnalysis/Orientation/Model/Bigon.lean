/-
The bigon between the real axis and the unit circle is a rigid disk.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.HeegaardFloer.HolomorphicBigon
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon.Basic

/-!
# The rigid bigon

With `E = e^{-π (t + i (1 - s)) / 2}` the bigon is `(1 - E) / (1 + E)` on the strip.  Its velocity
`π E / (1 + E)²` times `cosh (π t / 2)` is a frame, in which the operator has the coefficient
`π/2 tanh (π t / 2)`; so the velocity spans the kernel and the operator is onto.

## Main results

* `FloerAnalysis.Orientation.existsUnique_sign_bigon`: in every system the bigon has one sign.
-/

open Set Filter HeegaardFloer HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Orientation

section UpperHalfDisc

open Complex

open scoped ComplexConjugate

/-- The squared cross term of the two square roots of the bigon map. -/
theorem cross_sq (z : ℂ) :
    ((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))) ^ 2 =
      ((2 * z.re : ℝ) : ℂ) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * I := by
  rw [mul_pow, ← map_pow, cpow_ofNat_inv_pow, cpow_ofNat_inv_pow, Complex.sq_norm,
    Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

/-- If `p` lies in the closed first quadrant and `r` in the closed right half plane, meeting the
imaginary axis only at `0`, and the square of `p * conj r` has non-negative imaginary part, then
`p * conj r` lies in the closed first quadrant. -/
theorem quadrant_of_mul {p r : ℂ} (ha : 0 ≤ p.re) (hb : 0 ≤ p.im) (hc : 0 ≤ r.re)
    (he : r.re = 0 → r.im = 0) {k : ℝ} (hk : 2 * ((p * conj r).re * (p * conj r).im) = k)
    (hk0 : 0 ≤ k) :
    0 ≤ (p * conj r).re ∧ 0 ≤ (p * conj r).im ∧ (0 < k → 0 < (p * conj r).im) := by
  have hre : (p * conj r).re = p.re * r.re + p.im * r.im := by simp
  have him : (p * conj r).im = p.im * r.re - p.re * r.im := by simp; ring
  rw [hre, him] at hk ⊢
  set a := p.re
  set b := p.im
  set c := r.re
  set e := r.im
  have h1 : 0 ≤ a * c + b * e := by
    by_contra h
    push Not at h
    have he0 : e < 0 := by nlinarith [mul_nonneg ha hc]
    have hc0 : 0 < c := hc.lt_of_ne fun h' => he0.ne (he h'.symm)
    have hb0 : 0 < b := by nlinarith [mul_nonneg ha hc]
    have h2 : 0 < b * c - a * e := by nlinarith [mul_pos hb0 hc0]
    nlinarith [mul_neg_of_neg_of_pos h h2]
  have h2 : 0 ≤ b * c - a * e := by
    by_contra h
    push Not at h
    have he0 : 0 < e := by nlinarith [mul_nonneg hb hc]
    have hc0 : 0 < c := hc.lt_of_ne fun h' => he0.ne' (he h'.symm)
    have ha0 : 0 < a := by nlinarith [mul_nonneg hb hc]
    have h2 : 0 < a * c + b * e := by nlinarith [mul_pos ha0 hc0]
    nlinarith [mul_neg_of_pos_of_neg h2 h]
  refine ⟨h1, h2, fun h => h2.lt_of_ne fun h' => ?_⟩
  rw [← h'] at hk
  linarith

/-- Both parts of the cross term are non-negative on the closed disc, and positive inside. -/
theorem cross_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ ((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))).re ∧
      0 ≤ ((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))).im ∧
      (‖z‖ < 1 → 0 < ((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))).im) := by
  have hs := congrArg Complex.im (cross_sq z)
  have him : |z.im| ≤ 1 := (abs_im_le_norm z).trans hz
  have ha : 0 ≤ ((z + I) ^ (2⁻¹ : ℂ)).re := by rw [cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hb : 0 ≤ ((z + I) ^ (2⁻¹ : ℂ)).im := by
    rw [cpow_inv_two_im_eq_sqrt]
    · exact Real.sqrt_nonneg _
    · simp only [add_im, I_im]
      linarith [(abs_le.1 him).1]
  have hc : 0 ≤ ((1 + I * z) ^ (2⁻¹ : ℂ)).re := by rw [cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have he : ((1 + I * z) ^ (2⁻¹ : ℂ)).re = 0 → ((1 + I * z) ^ (2⁻¹ : ℂ)).im = 0 := by
    intro h
    rw [cpow_inv_two_re] at h
    have h1 : 0 ≤ (1 + I * z).re := by simp; linarith [(abs_le.1 him).2]
    have h2 := Real.sqrt_eq_zero'.1 h
    have h3 : 1 + I * z = 0 := norm_le_zero_iff.1 (by linarith)
    rw [h3, zero_cpow (by norm_num)]
    rfl
  have hn : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  obtain ⟨h1, h2, h3⟩ := quadrant_of_mul ha hb hc he
    (show 2 * (((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))).re *
      ((z + I) ^ (2⁻¹ : ℂ) * conj ((1 + I * z) ^ (2⁻¹ : ℂ))).im) = 1 - ‖z‖ ^ 2 by
      simp only [sq, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im] at hs ⊢
      linarith)
    (by linarith)
  exact ⟨h1, h2, fun h => h3 (by nlinarith [norm_nonneg z])⟩

/-- The bigon map sends the closed disc into the upper half of the closed unit disc, and the open
disc into the open upper half plane. -/
theorem bigonMap_mem_upperHalfDisc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bigonMap z‖ ≤ 1 ∧ 0 ≤ (bigonMap z).im ∧ (‖z‖ < 1 → 0 < (bigonMap z).im) := by
  obtain ⟨h1, h2, h3⟩ := cross_nonneg hz
  have hne := bigonMap_denom_ne_zero z
  have hden := Complex.normSq_pos.2 hne
  simp only [mul_re, mul_im, conj_re, conj_im] at h1 h2 h3
  refine ⟨?_, ?_, fun hlt => ?_⟩
  · rw [bigonMap, norm_div, div_le_one (norm_pos_iff.2 hne), ← sq_le_sq₀ (norm_nonneg _)
      (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im]
    nlinarith
  · rw [bigonMap_eq_div_normSq, div_ofReal_im]
    refine div_nonneg ?_ hden.le
    simp only [mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im]
    nlinarith
  · rw [bigonMap_eq_div_normSq, div_ofReal_im]
    refine div_pos ?_ hden
    have := h3 hlt
    simp only [mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im]
    nlinarith

end UpperHalfDisc

/-- The coordinate `t + i (1 - s)`. -/
def endCoord (p : ℝ × ℝ) : ℂ := p.2 + Complex.I * (1 - p.1)

/-- The bigon in the coordinate `w`. -/
def bigonFunction (w : ℂ) : ℂ := (1 - halfExp w) / (1 + halfExp w)

/-- The velocity of the bigon in the coordinate `w`. -/
def bigonSpeed (w : ℂ) : ℂ := π * halfExp w / (1 + halfExp w) ^ 2

theorem contDiff_endCoord : ContDiff ℝ ∞ endCoord :=
  (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
    (contDiff_const.mul (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp contDiff_fst)))

theorem hasFDerivAt_endCoord (p : ℝ × ℝ) :
    HasFDerivAt endCoord ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  refine (h1.add ((h2.const_sub 1).const_mul Complex.I)).congr_fderiv ?_
  ext <;> simp

theorem one_add_halfExp_ne_zero {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    1 + halfExp (endCoord p) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [halfExp, endCoord, Complex.add_re, Complex.one_re, Complex.exp_re,
    Complex.zero_re] at this
  simp at this
  have hc : 0 ≤ Real.cos (π / 2 * (1 - p.1)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hp.1.2], by nlinarith [Real.pi_pos, hp.1.1]⟩
  nlinarith [mul_nonneg (Real.exp_pos (-(π / 2 * p.2))).le hc]

theorem hasDerivAt_halfExp (w : ℂ) : HasDerivAt halfExp (-(π / 2) * halfExp w) w :=
  ((hasDerivAt_id w).const_mul (-((π : ℂ) / 2))).cexp.congr_deriv (by
    simp [halfExp, mul_comm])

theorem hasDerivAt_bigonFunction {w : ℂ} (hw : 1 + halfExp w ≠ 0) :
    HasDerivAt bigonFunction (bigonSpeed w) w := by
  refine (((hasDerivAt_halfExp w).const_sub 1).div ((hasDerivAt_halfExp w).const_add 1)
    hw).congr_deriv ?_
  rw [bigonSpeed]
  field_simp
  ring

theorem contDiff_halfExp : ContDiff ℂ ∞ halfExp := (contDiff_const.mul contDiff_id).cexp

theorem contDiffAt_bigonFunction {w : ℂ} (hw : 1 + halfExp w ≠ 0) :
    ContDiffAt ℂ ∞ bigonFunction w :=
  (contDiffAt_const.sub contDiff_halfExp.contDiffAt).div
    (contDiffAt_const.add contDiff_halfExp.contDiffAt) hw

theorem contDiffAt_bigonSpeed {w : ℂ} (hw : 1 + halfExp w ≠ 0) :
    ContDiffAt ℂ ∞ bigonSpeed w :=
  (contDiffAt_const.mul (contDiff_const.mul contDiff_id).cexp.contDiffAt).div
    (((contDiffAt_const).add (contDiff_const.mul contDiff_id).cexp.contDiffAt).pow 2)
    (pow_ne_zero 2 hw)

/-- The bigon on the strip. -/
def bigonStrip (p : ℝ × ℝ) : ℂ := bigonFunction (endCoord p)

/-- The frame along the bigon. -/
def bigonFrame (p : ℝ × ℝ) : ℂ := bigonSpeed (endCoord p) * (Real.cosh (π / 2 * p.2) : ℂ)

theorem bigonFrame_ne_zero {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) : bigonFrame p ≠ 0 :=
  mul_ne_zero (div_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (Complex.exp_ne_zero _))
    (pow_ne_zero 2 (one_add_halfExp_ne_zero hp)))
    (by exact_mod_cast (Real.cosh_pos _).ne')

theorem contDiffOn_bigonStrip : ContDiffOn ℝ ∞ bigonStrip HeegaardFloer.strip := fun p hp =>
  (ContDiffAt.comp p ((contDiffAt_bigonFunction (one_add_halfExp_ne_zero hp)).restrict_scalars ℝ)
    contDiff_endCoord.contDiffAt).contDiffWithinAt

theorem contDiffOn_bigonFrame : ContDiffOn ℝ ∞ bigonFrame HeegaardFloer.strip := fun p hp =>
  ((ContDiffAt.comp p ((contDiffAt_bigonSpeed (one_add_halfExp_ne_zero hp)).restrict_scalars ℝ)
      contDiff_endCoord.contDiffAt).mul
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_snd))).contDiffAt).contDiffWithinAt

theorem hasFDerivAt_bigonStrip {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    HasFDerivAt bigonStrip ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (bigonSpeed (endCoord p)) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.I * bigonSpeed (endCoord p))) p := by
  refine ((hasDerivAt_bigonFunction (one_add_halfExp_ne_zero hp)).hasFDerivAt.restrictScalars
    ℝ |>.comp p (hasFDerivAt_endCoord p)).congr_fderiv ?_
  ext <;> simp

/-- The frame solves `∂F/∂s + i ∂F/∂t = i a F`. -/
theorem bigonFrame_equation {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    DifferentiableAt ℝ bigonFrame p ∧
      fderiv ℝ bigonFrame p (1, 0) + Complex.I * fderiv ℝ bigonFrame p (0, 1) =
        Complex.I * bigonFun p.2 * bigonFrame p := by
  have h1 := (((contDiffAt_bigonSpeed (one_add_halfExp_ne_zero hp)).differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_endCoord p)
  have hx : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (π / 2)
  have h2 := hx.cosh.ofReal_comp.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := h1.mul h2
  have hd : HasFDerivAt bigonFrame _ p := h
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, bigonFun, Real.tanh_eq_sinh_div_cosh, bigonFrame]
  have hc : (Complex.cosh ((π : ℂ) / 2 * p.2)) ≠ 0 := by
    have := (Real.cosh_pos (π / 2 * p.2)).ne'
    exact_mod_cast this
  simp
  generalize Complex.cosh ((π : ℂ) / 2 * p.2) = C at hc ⊢
  field_simp
  ring

/-- The representative of the bigon. -/
def bigonRep : StripRep 1 (Fin 1 → ℂ) := planeRep bigonStrip bigonFrame bigonFun

theorem bigonMap_stripPoint {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    diskExtension (planeDisk bigonDisk) (stripPoint p) = single (bigonStrip p) := by
  set w : ℂ := (p.1 : ℂ) + p.2 * Complex.I
  have hw0 : 0 ≤ w.re := by simpa [w] using hp.1.1
  have hw1 : w.re ≤ 1 := by simpa [w] using hp.1.2
  have hz := norm_stripMap_le hw0 hw1
  rw [stripPoint_eq_stripMap, diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz)]
  funext k
  show bigonMap (stripMap w) = bigonFunction (endCoord p)
  have hE := exp_pi_I_mul_add_I_ne_zero hw0 hw1
  obtain ⟨hn, him, -⟩ := bigonMap_mem_upperHalfDisc hz
  have hd := one_sub_I_mul_ne_zero (stripMap_ne_neg_I hE)
  set z := stripMap w
  set E := halfExp (endCoord p) with hEdef
  have h1 : 1 + E ≠ 0 := one_add_halfExp_ne_zero hp
  have hsq : E ^ 2 = -halfPlanePoint z := by
    rw [halfPlanePoint_stripMap hE, hEdef, halfExp, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (-((π : ℂ) / 2) * endCoord p) =
        (π : ℂ) * Complex.I * w + -((π : ℂ) * Complex.I) by
          simp only [endCoord, w]; push_cast
          linear_combination -((π : ℂ) * p.2) * Complex.I_mul_I,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hzI : z + Complex.I ≠ 0 := fun h => stripMap_ne_neg_I hE (eq_neg_of_add_eq_zero_left h)
  obtain ⟨P, hP⟩ : ∃ P, (z + Complex.I) ^ (2⁻¹ : ℂ) = P := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (1 + Complex.I * z) ^ (2⁻¹ : ℂ) = R := ⟨_, rfl⟩
  have hP2 : P ^ 2 = z + Complex.I := by rw [← hP]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hR2 : R ^ 2 = 1 + Complex.I * z := by rw [← hR]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hP0 : P ≠ 0 := fun h => hzI (by rw [← hP2, h]; ring)
  have hfac : (R - E * P) * (R + E * P) = 0 := by
    have h2 : halfPlanePoint z * (1 - Complex.I * z) = Complex.I * (1 + Complex.I * z) :=
      div_mul_cancel₀ _ hd
    linear_combination hR2 - E ^ 2 * hP2 - (z + Complex.I) * hsq + Complex.I * h2 +
      (halfPlanePoint z * z + (1 + Complex.I * z)) * Complex.I_mul_I
  rcases mul_eq_zero.1 hfac with h | h
  · rw [bigonMap, bigonFunction, ← hEdef, hP, hR, sub_eq_zero.1 h,
      show P - E * P = (1 - E) * P by ring, show P + E * P = (1 + E) * P by ring,
      mul_div_mul_right _ _ hP0]
  exfalso
  have hval : bigonMap z = (1 + E) / (1 - E) := by
    rw [bigonMap, hP, hR, eq_neg_of_add_eq_zero_left h,
      show P - -(E * P) = (1 + E) * P by ring, show P + -(E * P) = (1 - E) * P by ring,
      mul_div_mul_right _ _ hP0]
  have hden : 1 - E ≠ 0 := fun he => bigonMap_denom_ne_zero z (by
    rw [hP, hR, eq_neg_of_add_eq_zero_left h, ← sub_eq_zero.1 he]
    ring)
  have hre : 0 ≤ E.re := by
    rw [hEdef, halfExp, endCoord, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    simp
    constructor <;> nlinarith [Real.pi_pos, hp.1.1, hp.1.2]
  rcases (show E.im ≤ 0 by
    rw [hEdef, halfExp, endCoord, Complex.exp_im]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_) <;>
      simp <;> nlinarith [Real.pi_pos, hp.1.1, hp.1.2]).lt_or_eq with hlt | heq
  · rw [hval, Complex.div_im] at him
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_add, zero_sub, mul_neg, ← sub_div] at him
    have := (le_div_iff₀ (Complex.normSq_pos.2 hden)).1 him
    linarith
  · have hEr : E = (E.re : ℂ) := Complex.ext rfl (by simp [heq])
    have hre' : 0 < E.re := hre.lt_of_ne fun he => Complex.exp_ne_zero _ (show E = 0 by
      rw [hEr, ← he]; simp)
    rw [hval, norm_div, div_le_one (norm_pos_iff.2 hden), hEr, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + E.re)] at hn
    rcases abs_cases (1 - E.re) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

/-- The rotation `e^{-iπ (1 - s) / 2}`. -/
def endRotation (s : ℝ) : ℂ := Complex.exp (((-(π / 2) * (1 - s) : ℝ) : ℂ) * Complex.I)

theorem contDiff_endRotation : ContDiff ℝ ∞ endRotation :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    contDiff_const).cexp

theorem hasDerivAt_endRotation (s : ℝ) :
    HasDerivAt endRotation (Complex.I * (π / 2) * endRotation s) s := by
  refine (((((hasDerivAt_id s).const_sub 1).const_mul (-(π / 2))).ofReal_comp).mul_const
    Complex.I).cexp.congr_deriv ?_
  simp [endRotation]
  ring

theorem halfExp_endCoord (p : ℝ × ℝ) :
    halfExp (endCoord p) = (Real.exp (-(π / 2) * p.2) : ℂ) * endRotation p.1 := by
  rw [halfExp, endCoord, endRotation, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cosh_eq_exp (t : ℝ) : (Real.cosh (π / 2 * t) : ℂ) =
    ((Real.exp (-(π / 2) * t))⁻¹ + Real.exp (-(π / 2) * t) : ℂ) / 2 := by
  rw [Real.cosh_eq, show -(π / 2) * t = -(π / 2 * t) by ring, Real.exp_neg]
  push_cast
  rw [inv_inv]

theorem bigonFun_eq_exp (t : ℝ) : bigonFun t =
    π / 2 * ((1 - Real.exp (-(π / 2) * t) ^ 2) / (1 + Real.exp (-(π / 2) * t) ^ 2)) := by
  rw [bigonFun, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show -(π / 2) * t = -(π / 2 * t) by ring, Real.exp_neg]
  have := Real.exp_pos (π / 2 * t)
  field_simp

/-- The variables near the ends in which the bigon is smooth. -/
def endDomain : Set (ℝ × ℝ) :=
  {q | 1 + q.2 * endRotation q.1 ≠ 0 ∧ (q.2 : ℂ) + endRotation q.1 ≠ 0}

theorem isOpen_endDomain : IsOpen endDomain := by
  have hc : Continuous fun q : ℝ × ℝ => endRotation q.1 :=
    contDiff_endRotation.continuous.comp continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
  exact (isOpen_ne.preimage (continuous_const.add (h2.mul hc))).inter
    (isOpen_ne.preimage (h2.add hc))

theorem square_subset_endDomain : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ endDomain := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  have hc : 0 ≤ Real.cos (-(π / 2) * (1 - s)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Complex.re h
    simp only [endRotation, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.zero_re] at this
    nlinarith [mul_nonneg hy.1 hc]
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [endRotation, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.zero_re, Complex.zero_im,
      zero_add] at h1 h2
    have h3 := Real.cos_sq_add_sin_sq (-(π / 2) * (1 - s))
    rw [h2] at h3
    nlinarith [hy.1]

/-- The limit of the frame at an end. -/
def endFrame (σ : ℤˣ) (s : ℝ) : ℂ :=
  π / 2 * if σ = 1 then endRotation s else (endRotation s)⁻¹

theorem endRotation_ne_zero (s : ℝ) : endRotation s ≠ 0 := Complex.exp_ne_zero _

theorem contDiff_endFrame (σ : ℤˣ) : ContDiff ℝ ∞ (endFrame σ) := by
  unfold endFrame
  split_ifs
  · exact contDiff_const.mul contDiff_endRotation
  · exact contDiff_const.mul (contDiff_endRotation.inv endRotation_ne_zero)

theorem hasDerivAt_endFrame (σ : ℤˣ) (s : ℝ) :
    HasDerivAt (endFrame σ) (((σ : ℤ) : ℂ) * (Complex.I * (π / 2)) * endFrame σ s) s := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [endFrame, if_pos]
    refine ((hasDerivAt_endRotation s).const_mul ((π : ℂ) / 2)).congr_deriv ?_
    push_cast [Units.val_one]
    ring
  · simp only [endFrame, if_neg (by decide : ¬ (-1 : ℤˣ) = 1)]
    refine (((hasDerivAt_endRotation s).fun_inv (endRotation_ne_zero s)).const_mul
      ((π : ℂ) / 2)).congr_deriv ?_
    have := endRotation_ne_zero s
    push_cast [Units.val_neg, Units.val_one]
    field_simp

/-- The bigon in the variables `(s, e^{-σ π t / 2})`. -/
def endMap (σ : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  if σ = 1 then (1 - q.2 * endRotation q.1) / (1 + q.2 * endRotation q.1)
  else ((q.2 : ℂ) - endRotation q.1) / (q.2 + endRotation q.1)

/-- The frame in these variables. -/
def endFrameMap (σ : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  π / 2 * endRotation q.1 * (1 + (q.2 : ℂ) ^ 2) /
    (if σ = 1 then 1 + q.2 * endRotation q.1 else q.2 + endRotation q.1) ^ 2

/-- The potential in these variables. -/
def endPotential (σ : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  ((σ : ℤ) : ℂ) * (Complex.I * (π / 2)) * (((1 - q.2 ^ 2) / (1 + q.2 ^ 2) : ℝ) : ℂ)

theorem contDiffOn_endMaps (σ : ℤˣ) :
    ContDiffOn ℝ ∞ (endMap σ) endDomain ∧ ContDiffOn ℝ ∞ (endFrameMap σ) endDomain := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => endRotation q.1 :=
    contDiff_endRotation.comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hN : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (π : ℂ) / 2 * endRotation q.1 * (1 + (q.2 : ℂ) ^ 2) :=
    (contDiff_const.mul hw).mul (contDiff_const.add (hy.pow 2))
  have hp1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => 1 + (q.2 : ℂ) * endRotation q.1) endDomain :=
    (contDiff_const.add (hy.mul hw)).contDiffOn
  have hp2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ) + endRotation q.1) endDomain :=
    (hy.add hw).contDiffOn
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨(((contDiff_const (c := (1 : ℂ))).sub (hy.mul hw)).contDiffOn.mul
        (hp1.inv fun q hq => hq.1)).congr
        fun q _ => by simp [endMap, div_eq_mul_inv],
      (hN.contDiffOn.mul ((hp1.pow 2).inv fun q hq => pow_ne_zero 2 hq.1)).congr
        fun q _ => by simp [endFrameMap, div_eq_mul_inv]⟩
  · exact ⟨((hy.sub hw).contDiffOn.mul (hp2.inv fun q hq => hq.2)).congr
        fun q _ => by simp [endMap, div_eq_mul_inv],
      (hN.contDiffOn.mul ((hp2.pow 2).inv fun q hq => pow_ne_zero 2 hq.2)).congr
        fun q _ => by simp [endFrameMap, div_eq_mul_inv]⟩

theorem contDiff_endPotential (σ : ℤˣ) : ContDiff ℝ ∞ (endPotential σ) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.sub (contDiff_snd.pow 2)).div (contDiff_const.add (contDiff_snd.pow 2))
      fun q => by positivity))

theorem endMaps_eq (σ : ℤˣ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    bigonStrip p = endMap σ (expCoords (((σ : ℤ) : ℝ) * (π / 2)) p) ∧
      bigonFrame p = endFrameMap σ (expCoords (((σ : ℤ) : ℝ) * (π / 2)) p) ∧
      Complex.I * bigonFun p.2 = endPotential σ (expCoords (((σ : ℤ) : ℝ) * (π / 2)) p) := by
  have h0 := one_add_halfExp_ne_zero hp
  rw [halfExp_endCoord] at h0
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [bigonStrip, bigonFunction, bigonFrame, bigonSpeed, endMap, endFrameMap,
      endPotential, expCoords, halfExp_endCoord, cosh_eq_exp, bigonFun_eq_exp, if_pos,
      Units.val_one, Int.cast_one, one_mul, true_and]
    have he : (Real.exp (-(π / 2) * p.2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    refine ⟨?_, by push_cast; ring⟩
    field_simp
    push_cast
    field_simp
  · have hexp : Real.exp (-(((-1 : ℤˣ) : ℤ) : ℝ) * (π / 2)) = Real.exp (π / 2) := by norm_num
    have he : (Real.exp (-(π / 2) * p.2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hy : Real.exp (-((((-1 : ℤˣ) : ℤ) : ℝ) * (π / 2)) * p.2) =
        (Real.exp (-(π / 2) * p.2))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    simp only [bigonStrip, bigonFunction, bigonFrame, bigonSpeed, endMap, endFrameMap,
      endPotential, expCoords, halfExp_endCoord, cosh_eq_exp, bigonFun_eq_exp, hy,
      if_neg (by decide : ¬ (-1 : ℤˣ) = 1)]
    generalize hE : Real.exp (-(π / 2) * p.2) = e at he h0 ⊢
    have he' : e ≠ 0 := by exact_mod_cast he
    have h2 : (e : ℂ)⁻¹ + endRotation p.1 ≠ 0 := fun h => h0 (by
      linear_combination (e : ℂ) * h - mul_inv_cancel₀ he)
    have h3 : (0 : ℝ) < e ^ 2 := by positivity
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_div_iff h0 h2]
      field_simp
    · field_simp
      ring
    · have h4 : (1 : ℂ) + (e : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + e ^ 2).ne'
      field_simp
      ring_nf
      field_simp
      ring

theorem hasEnd_bigonRep (σ : ℤˣ) :
    bigonRep.HasEnd (single ((σ : ℤ) : ℂ)) σ := by
  refine hasEnd_planeRep Real.pi_div_two_pos isOpen_endDomain square_subset_endDomain
    (contDiffOn_endMaps σ).1 (contDiffOn_endMaps σ).2 (contDiff_endPotential σ).contDiffOn
    (fun p hp => (endMaps_eq σ hp).1) (fun p hp => (endMaps_eq σ hp).2.1)
    (fun p hp => (endMaps_eq σ hp).2.2) (fun s _ => ?_) (L := endFrame σ) (fun s _ => ?_)
    (fun s => (hasDerivAt_endFrame σ s).differentiableAt) (fun s _ => ?_) fun s _ => ?_
  · have := endRotation_ne_zero s
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap, this]
  · have := endRotation_ne_zero s
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endFrame, this, Real.pi_ne_zero]
  · have := endRotation_ne_zero s
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endFrame, endFrameMap]
    field_simp
  · rw [(hasDerivAt_endFrame σ s).deriv]
    simp [endPotential]

theorem convergesAtEnd_bigonFrame (σ : ℤˣ) :
    ConvergesAtEnd (fun p => scalarMul (bigonFrame p)) (fun s => scalarMul (endFrame σ s)) σ := by
  refine convergesAtEnd_of_eq_comp Real.pi_div_two_pos isOpen_endDomain square_subset_endDomain
    (scalarL.contDiff.comp_contDiffOn (contDiffOn_endMaps σ).2)
    (fun p hp => congrArg scalarMul (endMaps_eq σ hp).2.1) fun s _ => congrArg scalarMul ?_
  have := endRotation_ne_zero s
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endFrame, endFrameMap]
  field_simp

theorem scalarMul_image_realVectors {c : ℂ} (hc : c ≠ 0) :
    scalarMul c '' realVectors 1 = {w | (c⁻¹ * w 0).im = 0} := by
  ext w
  simp only [mem_image, mem_ofPred, realVectors, scalarMul_apply]
  refine ⟨fun ⟨v, hv, e⟩ => e ▸ by simp [hc, hv 0], fun h => ⟨c⁻¹ • w, fun k => ?_, ?_⟩⟩
  · simpa [Subsingleton.elim k 0] using h
  · simp [smul_smul, hc]

theorem tangentVectors_realAxisTorus {z : ℂ} (hz : z.im = 0) :
    tangentVectors realAxisTorus (single z) = {w : Fin 1 → ℂ | (w 0).im = 0} := by
  have e : realAxisTorus = {w : Fin 1 → ℂ | (Complex.imCLM.comp coord) w = 0} := by
    rw [realAxisTorus, torus_eq]
    ext p
    simp
  rw [e]
  exact tangentVectors_line (Complex.imCLM.comp coord) (by simpa using hz)

theorem tangentVectors_puncturedCircleTorus {z : ℂ} (hz : ‖z‖ = 1) (hz' : z ≠ -Complex.I) :
    tangentVectors puncturedCircleTorus (single z) =
      {w : Fin 1 → ℂ | (w 0 * starRingEnd ℂ z).re = 0} := by
  have e : puncturedCircleTorus = {w : Fin 1 → ℂ | ‖w 0‖ = 1 ∧ w 0 ≠ -Complex.I} := by
    rw [puncturedCircleTorus, torus_eq]
    ext p
    simp
  rw [e]
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨c, hc, hsub, hc0, rfl⟩
    have hd : DifferentiableAt ℝ c 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp)).differentiableAt
    have hd0 : HasDerivAt (fun τ => c τ 0) (fderiv ℝ c 0 (1 : ℝ) 0) 0 :=
      (hasDerivAt_pi.1 hd.hasFDerivAt.hasDerivAt) 0
    show ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) 0 *
      starRingEnd ℂ z).re = 0
    rw [mfderiv_eq_fderiv]
    obtain ⟨r, hr⟩ := exists_eq_mul_of_hasDerivAt_of_norm_eq_one hd0
      fun τ => (hsub (mem_range_self τ)).1
    show (fderiv ℝ c 0 (1 : ℝ) 0 * starRingEnd ℂ z).re = 0
    refine (congrArg (fun x => (x * starRingEnd ℂ z).re) hr).trans ?_
    rw [congrFun hc0 0, single_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · have hzc : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).continuousAt
          (x := (0 : ℝ))).eventually_ne (show z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) ≠
            -Complex.I by simpa using hz')))
    set b := (v 0 * starRingEnd ℂ z).im
    have hvb : v 0 = Complex.I * b * z := by
      have e1 : v 0 * starRingEnd ℂ z = Complex.I * b :=
        Complex.ext (by simpa using mem_ofPred.1 hv) (by simp [b])
      linear_combination z * e1 - v 0 * hzc
    set θ : ℝ → ℝ := fun τ => δ / 2 * Real.sin (2 * b / δ * τ)
    have hθ : ∀ τ, dist (θ τ) 0 < δ := fun τ => by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)]
      have := Real.abs_sin_le_one (2 * b / δ * τ)
      nlinarith
    have hθd : HasDerivAt θ b 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * b / δ)).sin).const_mul
        (δ / 2)).congr_deriv ?_
      simp
      field_simp
    refine ⟨fun τ => single (z * Complex.exp ((θ τ : ℂ) * Complex.I)),
      contMDiff_iff_contDiff.2 (single.contDiff.comp (contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const).cexp))),
      ?_, by simp [θ], ?_⟩
    · rintro _ ⟨τ, rfl⟩
      refine ⟨?_, hball (hθ τ)⟩
      simp [hz, Complex.norm_exp_ofReal_mul_I]
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) _ 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      have hder := single.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hθd.ofReal_comp.mul_const Complex.I).cexp).const_mul z)
      refine (DFunLike.congr_fun hder.hasFDerivAt.fderiv (1 : ℝ)).trans ?_
      funext k
      simp [θ, hvb, Subsingleton.elim k 0]
      ring

theorem bigon_edge_one (t : ℝ) :
    scalarMul (bigonFrame (1, t)) '' realVectors 1 =
      tangentVectors realAxisTorus (single (bigonStrip (1, t))) := by
  have hr : endRotation 1 = 1 := by simp [endRotation]
  rw [scalarMul_image_realVectors (bigonFrame_ne_zero (mem_strip ⟨zero_le_one, le_rfl⟩)),
    tangentVectors_realAxisTorus (by
      simp [bigonStrip, bigonFunction, halfExp_endCoord, hr,
        Complex.div_im, Complex.exp_im])]
  set e := Real.exp (-(π / 2) * t) with he
  have hF : bigonFrame (1, t) = ((π * e / (1 + e) ^ 2 * Real.cosh (π / 2 * t) : ℝ) : ℂ) := by
    simp only [bigonFrame, bigonSpeed, halfExp_endCoord, hr, mul_one, ← he]
    push_cast
    ring
  have hk : π * e / (1 + e) ^ 2 * Real.cosh (π / 2 * t) ≠ 0 := by
    have := Real.exp_pos (-(π / 2) * t)
    have := Real.cosh_pos (π / 2 * t)
    positivity
  ext w
  rw [hF, mem_ofPred, mem_ofPred, ← Complex.ofReal_inv, Complex.im_ofReal_mul, mul_eq_zero,
    or_iff_right (inv_ne_zero hk)]

theorem bigon_edge_zero (t : ℝ) :
    scalarMul (bigonFrame (0, t)) '' realVectors 1 =
      tangentVectors puncturedCircleTorus (single (bigonStrip (0, t))) := by
  have hr : endRotation 0 = -Complex.I := by
    rw [endRotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  set e := Real.exp (-(π / 2) * t) with he
  have he0 : 0 < e := Real.exp_pos _
  have hd : (1 : ℂ) - e * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hd' : (1 : ℂ) + e * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hu : bigonStrip (0, t) = (1 + e * Complex.I) / (1 - e * Complex.I) := by
    simp only [bigonStrip, bigonFunction, halfExp_endCoord, hr, ← he]
    ring
  set u := bigonStrip (0, t) with hudef
  have hn : ‖u‖ = 1 := by
    rw [hu, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), Complex.norm_def,
      Complex.norm_def]
    simp [Complex.normSq_apply]
  have hI : u ≠ -Complex.I := fun h => by
    rw [hu, div_eq_iff hd] at h
    have := congrArg Complex.re h
    simp at this
    linarith
  set k := π * e * Real.cosh (π / 2 * t) / (1 + e ^ 2) with hkdef
  have hF : bigonFrame (0, t) = -(k : ℂ) * Complex.I * u := by
    simp only [bigonFrame, bigonSpeed, halfExp_endCoord, hr, ← he, hu, hkdef]
    have h2 : (1 : ℂ) + (e : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + e ^ 2).ne'
    push_cast
    rw [show (1 : ℂ) + (e : ℂ) ^ 2 = (1 + e * Complex.I) * (1 - e * Complex.I) by
      linear_combination ((e : ℂ) ^ 2) * Complex.I_mul_I,
      show (1 : ℂ) + e * -Complex.I = 1 - e * Complex.I by ring]
    generalize Complex.cosh ((π : ℂ) / 2 * t) = C
    generalize hA : (1 : ℂ) + e * Complex.I = A at hd' ⊢
    generalize hB : (1 : ℂ) - e * Complex.I = B at hd ⊢
    field_simp
  have hk : k ≠ 0 := by
    have := Real.cosh_pos (π / 2 * t)
    positivity
  rw [scalarMul_image_realVectors (bigonFrame_ne_zero (mem_strip ⟨le_rfl, zero_le_one⟩)),
    tangentVectors_puncturedCircleTorus hn hI]
  ext w
  rw [mem_ofPred, mem_ofPred, hF, mul_inv, mul_inv, Complex.inv_def u,
    Complex.normSq_eq_norm_sq, hn, Complex.inv_I]
  simp [Complex.mul_im, Complex.mul_re]
  constructor <;> intro h
  · field_simp at h
    linarith
  · field_simp
    linarith

theorem isSmoothlyOver_bigonRep : bigonRep.IsSmoothlyOver bigonClass := by
  refine isSmoothlyOver_planeRep _ isWhitneyDisk_planeDisk_bigonDisk rfl
    (fun p hp => bigonMap_stripPoint hp) contDiffOn_bigonStrip contDiffOn_bigonFrame
    contDiff_bigonFun (fun p hp => bigonFrame_ne_zero hp)
    (fun t => ⟨bigon_edge_one t, bigon_edge_zero t⟩) ?_ ?_
    fun σ => ⟨endFrame σ, contDiff_endFrame σ, convergesAtEnd_bigonFrame σ⟩
  · show bigonRep.HasEnd _ _
    convert hasEnd_bigonRep (-1) using 2
    simp
  · show bigonRep.HasEnd _ _
    convert hasEnd_bigonRep 1 using 2
    simp

theorem isLinearization_bigonRep : bigonRep.IsLinearization standardStructure :=
  isLinearization_planeRep (fun _ hp => bigonFrame_ne_zero hp)
    (fun _ hp => (bigonFrame_equation hp).1) fun _ hp => (bigonFrame_equation hp).2

theorem bigonVelocity_ne_zero : bigonVelocity ≠ 0 := fun h => by
  have h0 := congrFun (congrFun h (0, 0)) 0
  simp [bigonVelocity, toSection, HeegaardFloer.strip] at h0

theorem fderiv_bigonRep_map {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) (bigonRep.map q)) p (0, 1) =
      single (bigonSpeed (endCoord p)) := by
  have e : (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) (bigonRep.map q)) =
      fun q => single (bigonStrip q) := funext fun q => by simp [chartAt_self_eq, bigonRep]
  rw [e]
  refine (DFunLike.congr_fun (single.hasFDerivAt.comp p (hasFDerivAt_bigonStrip hp)).fderiv
    ((0 : ℝ), (1 : ℝ))).trans ?_
  simp

theorem isTranslationVelocity_bigon :
    bigonRep.IsTranslationVelocity standardStructure bigonVelocity := by
  refine ⟨fun p hp => ?_, funext fun p => ?_⟩
  · have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
    rw [fderiv_bigonRep_map hps]
    funext k
    have := (Real.cosh_pos (π / 2 * p.2)).ne'
    simp [bigonRep, bigonVelocity, toSection, hps, bigonFrame]
    rw [mul_assoc, mul_inv_cancel₀, mul_one]
    convert (Complex.ofReal_ne_zero.2 this) using 1
    push_cast
    ring_nf
  · by_cases hp : p ∈ HeegaardFloer.strip
    · funext k
      rw [Subsingleton.elim k 0]
      refine ((isScalarRep_planeRep fun q hq => bigonFrame_ne_zero hq :
        IsScalarRep bigonRep standardStructure bigonFun).operator_apply
          (bigonVelocity_mem.1.2.1.differentiableOn (by simp)) hp).trans ?_
      have he : EqOn (fun q => bigonVelocity q 0)
          (fun q => (((Real.cosh (π / 2 * q.2))⁻¹ : ℝ) : ℂ)) HeegaardFloer.strip := fun q hq => by
        simp [bigonVelocity, toSection, hq]
      have hd := ((hasDerivAt_inv_cosh p.2).ofReal_comp.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_strip p hp)
      simp only [modeOperator, dsWithin, dtWithin, fderivWithin_congr he (he hp)]
      rw [show bigonVelocity p 0 = (((Real.cosh (π / 2 * p.2))⁻¹ : ℝ) : ℂ) from he hp]
      erw [hd]
      simp
    · simp [StripRep.operator, hp]

/-- Only the velocity is one: its negative is not. -/
theorem not_isTranslationVelocity_bigon_neg :
    ¬ bigonRep.IsTranslationVelocity standardStructure (-bigonVelocity) := by
  intro h
  have hp : ((2⁻¹, 0) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨by norm_num, trivial⟩
  have h' := (h.1 _ hp).trans (isTranslationVelocity_bigon.1 _ hp).symm
  have hs : ((2⁻¹, 0) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, trivial⟩
  have := congrFun h' 0
  simp [bigonRep, bigonVelocity, toSection, hs] at this
  exact bigonFrame_ne_zero hs (by linear_combination (-1 / 2 : ℂ) * this)

/-- The operator of the bigon is onto and the velocity spans its kernel. -/
theorem bigon_rigid :
    SurjOn (bigonRep.operator standardStructure) (stripSections 1) (stripTargets 1) ∧
      ∀ ξ ∈ stripSections 1, bigonRep.operator standardStructure ξ = 0 →
        ∃ a : ℝ, ξ = a • bigonVelocity := by
  have h : IsScalarRep bigonRep standardStructure bigonCoefficient.toFun :=
    isScalarRep_planeRep fun q hq => bigonFrame_ne_zero hq
  refine ⟨h.surjOn bigonCoefficient, fun ξ hξ h0 => ?_⟩
  obtain ⟨c, hc, -, rfl⟩ := h.exists_kernel bigonCoefficient hξ h0
  refine ⟨c 0, funext fun p => funext fun k => ?_⟩
  by_cases hp : p ∈ HeegaardFloer.strip
  · simp [toSection, bigonVelocity, hp, bigonCoefficient_eq_mul hc p.2]
  · simp [toSection, bigonVelocity, hp]

/-- The bigon is a holomorphic disk of its class. -/
theorem planeDisk_bigonDisk_mem : planeDisk bigonDisk ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ)
    standardStructure realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) bigonClass :=
  ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_planeDisk_bigonDisk, rfl,
    isHolomorphicDisk_planeDisk_bigonDisk⟩

/-- The corner `-1` as a generator. -/
def bigonStart : ↥(realAxisTorus ∩ puncturedCircleTorus) :=
  ⟨fun _ => -1, by rw [realAxisTorus_inter_puncturedCircleTorus]; exact Or.inl rfl⟩

/-- The corner `1` as a generator. -/
def bigonEnd : ↥(realAxisTorus ∩ puncturedCircleTorus) :=
  ⟨fun _ => 1, by rw [realAxisTorus_inter_puncturedCircleTorus]; exact Or.inr rfl⟩

/-- In every system the bigon has exactly one sign. -/
theorem existsUnique_sign_bigon
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    ∃! ε : ℤ, o.HasDiskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
      {w | IsTranslate (planeDisk bigonDisk) w} ε :=
  existsUnique_hasDiskSign o hJ planeDisk_bigonDisk_mem bigonRep isSmoothlyOver_bigonRep
    (fun _ hp => (bigonMap_stripPoint hp).symm) isLinearization_bigonRep bigonVelocity_mem
    isTranslationVelocity_bigon bigonVelocity_ne_zero bigon_rigid.1 bigon_rigid.2

end FloerAnalysis.Orientation
