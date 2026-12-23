/-
The framed centres of the planes of configurations of smaller discs.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneFrames
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TurnLaws

/-!
# Frames of configurations

A disc `z ↦ a + w z` inside the disc is, read on the plane of the atlas, an embedding of the
plane. It sends the centre with the first coordinate direction to an explicit framed point. For a
positive scale the point is framed to the right, for discs centred on the real axis the points lie
in a row, and two discs side by side are the two planes of a pair.

## Main definitions

* `RibbonGraphB.configFrame`: the framed point.

## Main statements

* `RibbonGraphB.configMap_pair`: discs side by side are the planes of a pair.
* `RibbonGraphB.configMap_frame`: the frame is the image of the centre.
* `RibbonGraphB.isRowPath_configFrame`, `isCrossPath_configFrame`, `configFrame_zero`.
-/

open Set Filter Topology Function Bundle
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The radial factor at the centre of a disc. -/
def configRadius (a : ℂ) : ℝ :=
  √(1 - ‖a‖ ^ 2)

/-- The differential at the centre, applied to the first coordinate direction. -/
def configVec (a w : ℂ) : ℂ :=
  (configRadius a)⁻¹ • (-Complex.I * w) +
    (((a.re * w.im - a.im * w.re) / configRadius a ^ 3 : ℝ) : ℂ) * a

/-- The image of the centre with the first coordinate direction under a disc inside the disc. -/
def configFrame (a w : ℂ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2 - a.im / configRadius a, 1 / 2 + a.re / configRadius a),
    (-(configVec a w).im, (configVec a w).re))

theorem configVec_re (a w : ℂ) : (configVec a w).re = (configRadius a)⁻¹ * w.im +
    (a.re * w.im - a.im * w.re) / configRadius a ^ 3 * a.re := by
  rw [configVec, Complex.add_re, Complex.re_ofReal_mul, Complex.smul_re]
  simp

theorem configVec_im (a w : ℂ) : (configVec a w).im = -((configRadius a)⁻¹ * w.re) +
    (a.re * w.im - a.im * w.re) / configRadius a ^ 3 * a.im := by
  rw [configVec, Complex.add_im, Complex.im_ofReal_mul, Complex.smul_im]
  simp

theorem configRadius_pos {a : ℂ} (h : ‖a‖ < 1) : 0 < configRadius a :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg a])

theorem univUnitBall_symm_eq (v : ℂ) :
    OpenPartialHomeomorph.univUnitBall.symm v = (√(1 - ‖v‖ ^ 2))⁻¹ • v :=
  rfl

theorem norm_lt_one_of_config {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) : ‖a‖ < 1 := by
  linarith [norm_pos_iff.2 hw]

theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Two discs side by side are the planes of a pair.** -/
theorem configMap_pair (i : Fin 2) :
    configMap ((pairSign i / 2 : ℝ) : ℂ) (1 / 2) = pairMap i 0 := by
  funext p
  have hsq : Bridge.squeeze 1 (planeCoord p) = (√(1 + centreSq p))⁻¹ • planeCoord p := by
    rw [Bridge.squeeze, one_smul, norm_sq_eq_re_im, centreSq]
    congr 4
    simp [planeCoord]
    ring
  set q := pairShift i 0 (centreShrink 1 p) with hq
  have hv : ((pairSign i / 2 : ℝ) : ℂ) + (1 / 2) * Bridge.squeeze 1 (planeCoord p) =
      planeCoord q := by
    rw [hsq, hq]
    apply Complex.ext <;> simp [planeCoord, pairShift, centreShrink] <;> ring
  have hn : ‖planeCoord q‖ ^ 2 = centreSq q := by
    rw [norm_sq_eq_re_im, centreSq]
    simp [planeCoord]
    ring
  rw [configMap, spreadMap, hv, univUnitBall_symm_eq, hn, pairMap, SkeinCat.traced.time_zero,
    sub_zero, ← hq, centreExpand]
  simp [planeCoord, Prod.ext_iff]
  constructor <;> ring

/-- The frame is the image of the centre with the first coordinate direction. -/
theorem configMap_frame {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) :
    (configMap a w (1 / 2, 1 / 2), fderiv ℝ (configMap a w) (1 / 2, 1 / 2) (1, 0)) =
      configFrame a w := by
  have ha := norm_lt_one_of_config hw h
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hr := configRadius_pos ha
  have hval : configMap a w (1 / 2, 1 / 2) =
      (1 / 2 - a.im / configRadius a, 1 / 2 + a.re / configRadius a) := by
    rw [configMap, spreadMap, planeCoord_centre, Bridge.squeeze_apply_zero, mul_zero, add_zero,
      univUnitBall_symm_eq]
    show ((1 : ℝ) / 2 - ((√(1 - ‖a‖ ^ 2))⁻¹ • a).im, ((√(1 - ‖a‖ ^ 2))⁻¹ • a).re + 1 / 2) = _
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, configRadius]
    exact Prod.ext (by ring) (by ring)
  refine Prod.ext hval ?_
  -- the curve through the centre in the first coordinate direction
  let z : ℂ := -Complex.I * w
  let φ : ℝ → ℝ := fun s => s * (√(1 + s ^ 2))⁻¹
  let N : ℝ → ℝ := fun s => (a.re + φ s * z.re) ^ 2 + (a.im + φ s * z.im) ^ 2
  let F : ℝ → ℝ × ℝ := fun s => (1 / 2 - (√(1 - N s))⁻¹ * (a.im + φ s * z.im),
    1 / 2 + (√(1 - N s))⁻¹ * (a.re + φ s * z.re))
  have hcurve : ∀ s : ℝ, configMap a w (1 / 2 + s, 1 / 2) = F s := fun s => by
    have hp : planeCoord (1 / 2 + s, 1 / 2) = -(s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [planeCoord]
    have hy : a + w * Bridge.squeeze 1 (planeCoord (1 / 2 + s, 1 / 2)) = a + (φ s : ℂ) * z := by
      rw [hp, Bridge.squeeze, one_smul, show ‖-(s : ℂ) * Complex.I‖ ^ 2 = s ^ 2 by simp]
      simp only [φ, z, Complex.real_smul]
      push_cast
      ring
    rw [configMap, spreadMap, hy, univUnitBall_symm_eq, norm_sq_eq_re_im]
    simp [F, N, planeCoord, add_comm]
    constructor <;> ring
  have hφ : HasDerivAt φ 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (√(1 + s ^ 2))⁻¹) 0 0 := by
      have h0 := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)).inv (by simp)
      exact h0.congr_deriv (by simp)
    exact ((hasDerivAt_id (0 : ℝ)).mul h1).congr_deriv (by simp)
  have hN0 : N 0 = ‖a‖ ^ 2 := by simp [N, φ, norm_sq_eq_re_im]
  have hN : HasDerivAt N (2 * (a.re * z.re + a.im * z.im)) 0 := by
    have h0 := (((hφ.mul_const z.re).const_add a.re).pow 2).add
      (((hφ.mul_const z.im).const_add a.im).pow 2)
    refine h0.congr_deriv ?_
    simp [φ]
    ring
  have hR : HasDerivAt (fun s => (√(1 - N s))⁻¹)
      ((a.re * z.re + a.im * z.im) / configRadius a ^ 3) 0 := by
    have h0 := (((hN.const_sub 1).sqrt (by rw [hN0]; exact hpos.ne')).inv
      (by rw [hN0]; exact (Real.sqrt_pos.2 hpos).ne'))
    refine h0.congr_deriv ?_
    rw [hN0, ← configRadius]
    field_simp
  have hF : HasDerivAt F (-(configVec a w).im, (configVec a w).re) 0 := by
    have h0 := ((hR.mul ((hφ.mul_const z.im).const_add a.im)).const_sub (1 / 2)).prodMk
      ((hR.mul ((hφ.mul_const z.re).const_add a.re)).const_add (1 / 2))
    refine h0.congr_deriv ?_
    rw [hN0, ← configRadius]
    rw [configVec_re, configVec_im]
    simp [φ, z]
    constructor <;> ring
  have hd : DifferentiableAt ℝ (configMap a w) (1 / 2, 1 / 2) :=
    ((contDiff_planeCoord_symm.comp ((isPlaneEmbedding_spreadMap hw h).contDiff.comp
      contDiff_planeCoord)).differentiable (by simp)) _
  have hline : HasDerivAt (fun s : ℝ => ((1 / 2 + s, 1 / 2) : ℝ × ℝ)) (1, 0) 0 :=
    ((hasDerivAt_id 0).const_add _).prodMk (hasDerivAt_const _ _)
  have hd' : HasFDerivAt (configMap a w) (fderiv ℝ (configMap a w) (1 / 2, 1 / 2))
      ((fun s : ℝ => ((1 / 2 + s, 1 / 2) : ℝ × ℝ)) 0) := by
    simpa using hd.hasFDerivAt
  exact (((funext hcurve : configMap a w ∘ (fun s : ℝ => ((1 / 2 + s, 1 / 2) : ℝ × ℝ)) = F) ▸
    hd'.comp_hasDerivAt 0 hline)).unique hF

/-- The frames at the planes of a pair. -/
theorem configFrame_pair (i : Fin 2) :
    configFrame ((pairSign i / 2 : ℝ) : ℂ) (1 / 2) = SkeinCat.pairFrame i := by
  rw [← configMap_frame (by norm_num) (by fin_cases i <;> norm_num [pairSign]),
    configMap_pair]
  rfl

/-- The centre of a disc of centre zero keeps its place and turns with the scale. -/
theorem configFrame_zero (w : ℂ) : configFrame 0 w = ((1 / 2, 1 / 2), (w.re, w.im)) := by
  simp [configFrame, configVec, configRadius]

theorem contDiff_configFrame {a w : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hw : ContDiff ℝ ∞ w)
    (h : ∀ t, ‖a t‖ < 1) : ContDiff ℝ ∞ fun t => configFrame (a t) (w t) := by
  have hre : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => (f t).re := fun hf =>
    Complex.reCLM.contDiff.comp hf
  have him : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => (f t).im := fun hf =>
    Complex.imCLM.contDiff.comp hf
  have hr : ContDiff ℝ ∞ fun t => (configRadius (a t))⁻¹ :=
    (((contDiff_const (c := (1 : ℝ))).sub (ha.norm_sq ℝ)).sqrt fun t => by
      nlinarith [norm_nonneg (a t), h t]).inv fun t => (configRadius_pos (h t)).ne'
  have hr3 : ContDiff ℝ ∞ fun t => (configRadius (a t) ^ 3)⁻¹ := by
    simpa only [inv_pow] using hr.pow 3
  have hv : ContDiff ℝ ∞ fun t => configVec (a t) (w t) :=
    (hr.smul (contDiff_const.mul hw)).add
      ((Complex.ofRealCLM.contDiff.comp
        ((((hre ha).mul (him hw)).sub ((him ha).mul (hre hw))).mul hr3)).mul ha)
  exact ((contDiff_const.sub ((him ha).mul hr)).prodMk
    (contDiff_const.add ((hre ha).mul hr))).prodMk ((him hv).neg.prodMk (hre hv))

theorem injective_configFrame_fst {a a' w w' : ℂ} (h : ‖a‖ < 1) (h' : ‖a'‖ < 1)
    (e : (configFrame a w).1 = (configFrame a' w').1) : a = a' := by
  have hmem : ∀ {v : ℂ}, ‖v‖ < 1 → v ∈ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target :=
    fun hv => mem_ball_zero_iff.2 hv
  refine (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm.injOn (hmem h) (hmem h') ?_
  rw [univUnitBall_symm_eq, univUnitBall_symm_eq]
  simp only [configFrame, configRadius, Prod.ext_iff, sub_right_inj, add_right_inj] at e
  apply Complex.ext <;> simp [← div_eq_inv_mul]
  exacts [e.2, e.1]

theorem configFrame_snd_pos (a : ℂ) {w : ℝ} (h : ‖a‖ < 1) (hw : 0 < w) :
    0 < (configFrame a w).2.1 := by
  have hr := configRadius_pos h
  simp only [configFrame, configVec_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_sub]
  rw [show -(-((configRadius a)⁻¹ * w) + -(a.im * w) / configRadius a ^ 3 * a.im) =
    (configRadius a)⁻¹ * w + w * a.im ^ 2 / configRadius a ^ 3 by ring]
  nlinarith [inv_pos.2 hr, mul_pos (inv_pos.2 hr) hw,
    div_nonneg (mul_nonneg hw.le (sq_nonneg a.im)) (pow_nonneg hr.le 3)]

theorem configFrame_fst_strictMono {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (h : x < y) (w w' : ℂ) :
    (configFrame (x : ℂ) w).1.2 < (configFrame (y : ℂ) w').1.2 := by
  simp only [configFrame, configRadius, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, add_lt_add_iff_left]
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
  have hy' : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.1 hy]
  rw [div_lt_div_iff₀ (Real.sqrt_pos.2 hx') (Real.sqrt_pos.2 hy')]
  rcases le_or_gt 0 x with h0 | h0
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) h0).trans_lt
      (mul_lt_mul_of_pos_right h (Real.sqrt_pos.2 hx'))
  rcases le_or_gt 0 y with h1 | h1
  · exact (mul_neg_of_neg_of_pos h0 (Real.sqrt_pos.2 hy')).trans_le
      (mul_nonneg h1 (Real.sqrt_nonneg _))
  · have hs : √(1 - x ^ 2) ≤ √(1 - y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [Real.sqrt_pos.2 hx', Real.sqrt_pos.2 hy']

variable {n : ℕ}

/-- **Discs centred on the real axis, with positive scales, give points moving in a row.** -/
theorem isRowPath_configFrame {a w : Fin n → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hbound : ∀ i t, |a i t| < 1)
    (hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w i t)
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun i => a i t)
    (hb : ∀ i, ∀ᶠ t in 𝓝 0, a i t = a i 0 ∧ w i t = w i 0)
    (ht : ∀ i, ∀ᶠ t in 𝓝 1, a i t = a i 1 ∧ w i t = w i 1) :
    IsRowPath fun i t => configFrame (a i t : ℂ) (w i t : ℂ) := by
  refine IsRowPath.mk' (fun i => contDiff_configFrame (Complex.ofRealCLM.contDiff.comp (ha i))
      (Complex.ofRealCLM.contDiff.comp (hw i)) fun t => by simpa using hbound i t)
    (fun i => (hb i).mono fun t h => by rw [h.1, h.2])
    (fun i => (ht i).mono fun t h => by rw [h.1, h.2])
    (fun t _ i => by simp [configFrame]) (fun t ht i => ⟨?_, configFrame_snd_pos _ ?_ (hpos i t
        ht)⟩)
    fun t ht i j hij => configFrame_fst_strictMono (hbound i t) (hbound j t) (hmono t ht hij) _ _
  · simp [configFrame, configVec]
  · simpa using hbound i t

/-- **Two discs with positive scales, the first never behind, give crossing points.** -/
theorem isCrossPath_configFrame {a : Fin 2 → ℝ → ℂ} {w : Fin 2 → ℝ → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hbound : ∀ i t, ‖a i t‖ < 1) (hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w i t)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, a 0 t ≠ a 1 t)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1,
      (a 0 t).im / configRadius (a 0 t) ≤ (a 1 t).im / configRadius (a 1 t))
    (hb : ∀ i, ∀ᶠ t in 𝓝 0, a i t = a i 0 ∧ w i t = w i 0)
    (ht : ∀ i, ∀ᶠ t in 𝓝 1, a i t = a i 1 ∧ w i t = w i 1) :
    IsCrossPath fun i t => configFrame (a i t) (w i t : ℂ) where
  isFramePath :=
    { contDiff := fun i => contDiff_configFrame (ha i) (Complex.ofRealCLM.contDiff.comp (hw i))
        (hbound i)
      snd_ne_zero := fun t ht i h =>
        (configFrame_snd_pos _ (hbound i t) (hpos i t ht)).ne' (congrArg Prod.fst h)
      injective := fun t ht i j e => by
        have := injective_configFrame_fst (hbound i t) (hbound j t) e
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd this (hinj t ht) | exact absurd this.symm (hinj t ht)
      bottom := fun i => (hb i).mono fun t h => by rw [h.1, h.2]
      top := fun i => (ht i).mono fun t h => by rw [h.1, h.2] }
  right t ht i := configFrame_snd_pos _ (hbound i t) (hpos i t ht)
  le t ht := sub_le_sub_left (hle t ht) _

end RibbonGraphB

end
