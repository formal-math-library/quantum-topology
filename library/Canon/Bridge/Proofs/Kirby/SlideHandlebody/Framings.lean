/-
Framings of the band sum and of the finger that the push respects.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.FingerIsotopy
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Normal
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.SumPush
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber

/-!
# Framings respected by the push

Near the side the band sum may be framed by the horizontal vector across its shadow without
changing its self-linking.  The push carries this framing to one of the finger with the
self-linking of the vertical framing.

## Main definitions

* `Kirby.SlideHandlebody.SlideWindow.acrossFraming`: the framing of the band sum.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.acrossFraming_props`: its self-linking.
* `Kirby.SlideHandlebody.SlideWindow.pushedFraming_props`: that of its image.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology ComplexConjugate

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A periodic field is nowhere tangent to a periodic curve if it is not on one period. -/
theorem ne_smul_deriv_of_period {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Periodic γ 1)
    (hv : Periodic v 1) (h : ∀ t ∈ Ico (0 : ℝ) 1, ∀ c : ℝ, v t ≠ c • deriv γ t) (t c : ℝ) :
    v t ≠ c • deriv γ t := by
  have hd : deriv γ (Int.fract t) = deriv γ t := by
    have hk : (fun r => γ (r + ⌊t⌋)) = γ := funext fun r => by
      simpa using hγ.int_mul ⌊t⌋ r
    conv_rhs => rw [← Int.fract_add_floor t, ← deriv_comp_add_const, hk]
  have hv' : v (Int.fract t) = v t := by
    simpa [Int.self_sub_floor] using hv.sub_int_mul_eq ⌊t⌋ (x := t)
  have := h _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ c
  rwa [hd, hv'] at this

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- The weight near the side along the band sum. -/
def weight (t : ℝ) : ℝ := sideCut C.η (windowX C.eps t)

/-- The vector across the shadow at coordinates `q`, as a vector of space, cut off by the
weight. -/
def acrossVector (q : ℝ → ℂ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  C.weight t • fderiv ℝ C.cyl (q t) (shadowNormal (deriv C.shadow t))

/-- A field with the share `r` of the weight moved to the vector across the shadow. -/
def blendRaw (f : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ → ℂ × ℝ) (r t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - r * C.weight t) • f t + r • C.acrossVector q t

/-- The same, periodically. -/
def blend (f : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ → ℂ × ℝ) (r : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  periodicContinuation one_pos (C.blendRaw f q r)

/-- The coordinates of the finger near the side. -/
def conjCoord (t : ℝ) : ℂ × ℝ := (conj (C.coord t).1, (C.coord t).2)

/-- The framing of the band sum that is horizontal near the side. -/
def acrossFraming : ℝ → EuclideanSpace ℝ (Fin 3) :=
  C.blend (D.sumFraming (windowCap C.eps) (windowCap C.eps)) C.coord 1

/-- Where the weight is positive the band sum is near the side. -/
theorem weight_props (t : ℝ) :
    C.weight t ∈ Icc (0 : ℝ) 1 ∧ (windowX C.eps t ≤ 1 - 3 * C.η / 4 → C.weight t = 0) ∧
      (1 - 5 * C.η / 8 ≤ windowX C.eps t → C.weight t = 1) :=
  sideCut_props C.η_pos _

/-- The velocity of the coordinates. -/
theorem hasDerivAt_coord {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    HasDerivAt C.coord (⟨(deriv C.shadow t).1, deriv C.rise t⟩, (deriv C.shadow t).2) t ∧
      HasDerivAt C.conjCoord (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2) t ∧
      radial (C.coord t).1 (⟨(deriv C.shadow t).1, deriv C.rise t⟩, (deriv C.shadow t).2) = 0 ∧
      radial (C.conjCoord t).1
        (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2) = 0 := by
  obtain ⟨hs, hr⟩ := C.contDiffAt_shadow h
  have hs' := (hs.differentiableAt (by simp)).hasDerivAt
  have hr' := (hr.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun r => (C.shadow r).1) (deriv C.shadow t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs'
  have h2 : HasDerivAt (fun r => (C.shadow r).2) (deriv C.shadow t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs'
  have hco : HasDerivAt C.coord (⟨(deriv C.shadow t).1, deriv C.rise t⟩, (deriv C.shadow t).2) t :=
    ((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (h1.prodMk hr')).prodMk
      h2).congr_of_eventuallyEq (Eventually.of_forall fun r => C.coord_eq r)
  have hcj : HasDerivAt C.conjCoord
      (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2) t :=
    ((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (h1.prodMk hr'.neg)).prodMk
      h2).congr_of_eventuallyEq (Eventually.of_forall fun r => by
        rw [conjCoord, C.coord_eq r]; rfl)
  have hconst : (C.shadow t).1 * (deriv C.shadow t).1 + C.rise t * deriv C.rise t = 0 := by
    have hsq := (h1.fun_mul h1).fun_add (hr'.fun_mul hr')
    have hz : HasDerivAt (fun r => (C.shadow r).1 * (C.shadow r).1 + C.rise r * C.rise r) 0 t := by
      refine (hasDerivAt_const t (4 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show (2 * cos (2 * π * C.tau r)) * (2 * cos (2 * π * C.tau r)) +
        (2 * sin (2 * π * C.tau r)) * (2 * sin (2 * π * C.tau r)) = 4
      nlinarith [sin_sq_add_cos_sq (2 * π * C.tau r)]
    linarith [hsq.unique hz]
  refine ⟨hco, hcj, ?_, ?_⟩
  · rw [radial, C.coord_eq]; exact hconst
  · rw [radial, conjCoord, C.coord_eq]
    simp only [Complex.conj_re, Complex.conj_im, neg_mul_neg]
    exact hconst

/-- The points of both coordinates are off `Z = 0`. -/
theorem coord_ne_zero (t : ℝ) : (C.coord t).1 ≠ 0 ∧ (C.conjCoord t).1 ≠ 0 := by
  have : (C.coord t).1 ≠ 0 := by simp [coord]
  exact ⟨this, by simpa [conjCoord] using this⟩

/-- The cut off vector across the shadow is smooth. -/
theorem contDiff_acrossVector {q : ℝ → ℂ × ℝ} (hq : ∀ t, (q t).1 ≠ 0)
    (hqs : ∀ t, 1 - C.η < windowX C.eps t → ContDiffAt ℝ ∞ q t) :
    ContDiff ℝ ∞ (C.acrossVector q) := contDiff_iff_contDiffAt.2 fun t => by
  by_cases h : 1 - C.η < windowX C.eps t
  · have hd : ContDiffAt ℝ ∞ (deriv C.shadow) t := by
      obtain ⟨hs, -⟩ := C.contDiffAt_shadow h
      exact ((hs.fderiv_right (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun r => (fderiv_apply_one_eq_deriv).symm)
    have hN : ContDiffAt ℝ ∞ (fun r => shadowNormal (deriv C.shadow r)) t :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t hd.snd.neg).prodMk hd.fst
    exact ((contDiff_sideCut _).comp (contDiff_windowX _)).contDiffAt.smul
      ((((C.contDiffAt_cyl (hq t)).fderiv_right (by norm_num)).comp t (hqs t h)).clm_apply hN)
  · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_windowX C.eps).continuous.continuousAt.eventually
      (eventually_lt_nhds (show windowX C.eps t < 1 - 3 * C.η / 4 by
        linarith [not_lt.1 h, C.η_pos]))] with s hs
    simp [acrossVector, (C.weight_props s).2.1 hs.le]

/-- The coordinates are smooth near the side. -/
theorem contDiffAt_coord {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    ContDiffAt ℝ ∞ C.coord t ∧ ContDiffAt ℝ ∞ C.conjCoord t := by
  obtain ⟨hs, hr⟩ := C.contDiffAt_shadow h
  have hco : ContDiffAt ℝ ∞ C.coord t :=
    ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp t
      (hs.fst.prodMk hr.contDiffAt)).prodMk hs.snd).congr_of_eventuallyEq
      (Eventually.of_forall fun r => C.coord_eq r)
  exact ⟨hco, (Complex.conjCLE.contDiff.contDiffAt.comp t hco.fst).prodMk hco.snd⟩

/-- At the ends of the period the weight vanishes. -/
theorem weight_wrap {t : ℝ} (ht : |t| < 1 / 256) : C.weight (t + 1) = 0 ∧ C.weight t = 0 := by
  obtain ⟨h0, h1⟩ := abs_lt.1 ht
  have hε := C.eps_le
  have hη := C.η_le
  constructor <;> refine (C.weight_props _).2.1 ?_ <;> rw [windowX_of_outside C.eps_pos.le] <;>
    first | linarith | exact .inl (by linarith) | exact .inr (by linarith)

/-- Mixed fields are smooth. -/
theorem contDiff_blend {f : ℝ → E3} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f 1)
    {q : ℝ → ℂ × ℝ} (hq : ∀ t, (q t).1 ≠ 0)
    (hqs : ∀ t, 1 - C.η < windowX C.eps t → ContDiffAt ℝ ∞ q t) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (uncurry fun u => C.blend f q (σ u)) := by
  refine contDiff_uncurry_periodicContinuation (f := fun u => C.blendRaw f q (σ u)) ?_
    (δ := 1 / 256) (by norm_num) fun u t ht => ?_
  · exact ((contDiff_const.sub ((hσ.comp contDiff_fst).mul
      (((contDiff_sideCut _).comp (contDiff_windowX _)).comp contDiff_snd))).smul
      (hf.comp contDiff_snd)).add ((hσ.comp contDiff_fst).smul
        ((C.contDiff_acrossVector hq hqs).comp contDiff_snd))
  · obtain ⟨e1, e0⟩ := C.weight_wrap ht
    simp [blendRaw, acrossVector, e1, e0, hfp t]

/-- A mixed field with a fixed share is smooth. -/
theorem contDiff_blend_const {f : ℝ → E3} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f 1)
    {q : ℝ → ℂ × ℝ} (hq : ∀ t, (q t).1 ≠ 0)
    (hqs : ∀ t, 1 - C.η < windowX C.eps t → ContDiffAt ℝ ∞ q t) (r : ℝ) :
    ContDiff ℝ ∞ (C.blend f q r) := by
  have h := (C.contDiff_blend hf hfp hq hqs (σ := fun _ => r) contDiff_const).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id (𝕜 := ℝ) (E := ℝ)))
  simpa only [Function.comp_def, uncurry_apply_pair, id] using h

/-- On one period a mixed field is given by the formula. -/
theorem blend_eq (f : ℝ → E3) (q : ℝ → ℂ × ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    C.blend f q r t = C.blendRaw f q r t := periodicContinuation_eq one_pos _ ht

/-- With no share the field is unchanged. -/
theorem blend_zero {f : ℝ → E3} (hfp : Periodic f 1) (q : ℝ → ℂ × ℝ) : C.blend f q 0 = f :=
  funext fun t => by
    simp only [blend, periodicContinuation, blendRaw, zero_mul, sub_zero, one_smul, zero_smul,
      add_zero, toIcoMod_eq_fract_mul, div_one, mul_one]
    simpa [Int.self_sub_floor] using hfp.sub_int_mul_eq ⌊t⌋ (x := t)

/-- A mixed field is nowhere tangent, if the field points out of the level near the side. -/
theorem blend_ne_smul {f γ : ℝ → E3} {q : ℝ → ℂ × ℝ} {δ : ℂ × ℝ} {t r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hf : ∀ c : ℝ, f t ≠ c • deriv γ t)
    (hnear : 1 - C.η < windowX C.eps t → (q t).1 ≠ 0 ∧ deriv γ t = fderiv ℝ C.cyl (q t) δ ∧
      (δ.1.re, δ.2) = deriv C.shadow t ∧ radial (q t).1 δ = 0 ∧ (q t).1.re = (C.shadow t).1 ∧
      ∀ W, fderiv ℝ C.cyl (q t) W = f t → 0 < radial (q t).1 W) (c : ℝ) :
    C.blend f q r t ≠ c • deriv γ t := by
  rw [C.blend_eq f q r ht]
  intro e
  rcases le_or_gt (windowX C.eps t) (1 - C.η) with h | h
  · have hw := (C.weight_props t).2.1 (by linarith [C.η_pos])
    simp only [blendRaw, acrossVector, hw, mul_zero, sub_zero, one_smul, zero_smul, smul_zero,
      add_zero] at e
    exact hf c e
  obtain ⟨hq, hd, hδ, hlev, hre, hW⟩ := hnear h
  obtain ⟨W, hW'⟩ := (C.bijective_fderiv_cyl hq).2 (f t)
  obtain ⟨hd0, hN⟩ := C.deriv_shadow h
  obtain ⟨⟨hw0, hw1⟩, -, -⟩ := C.weight_props t
  simp only [blendRaw, acrossVector, ← hW', smul_smul, ← map_smul, ← map_add, hd] at e
  have e' := (C.bijective_fderiv_cyl hq).1 e
  have := (independent_mix hd0 hδ hlev (hW W hW') (hre ▸ hN)
    (r := r * C.weight t) ⟨mul_nonneg hr.1 hw0, mul_le_one₀ hr.2 hw0 hw1⟩
    (a := -c) (b := 1) (by rw [one_smul, e', neg_smul, neg_add_cancel])).2
  norm_num at this

/-- The time of the parameter. -/
theorem rho_tau (t : ℝ) : C.rho.toFun (C.tau t) = windowTime t := C.rho.toFun_symm _

/-- **The framing of the band sum points out of the level.** -/
theorem radial_sumFraming {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 1 - C.η < windowX C.eps t)
    {W : ℂ × ℝ} (hW : fderiv ℝ C.cyl (C.coord t) W =
      D.sumFraming (windowCap C.eps) (windowCap C.eps) t) :
    0 < radial (C.coord t).1 W := by
  refine C.radial_pos (C.tau t) (C.abs_windowX_sub_one h) (fun δ hδ => ?_) hW
  rw [C.rho_tau] at hδ
  rcases (C.sum_of_near ht h).2 with ⟨hx, e⟩ | ⟨k, hk, e⟩ <;> rw [e] at hδ
  · rw [hx, sub_self, ← C.fderiv_G_across] at hδ
    have hw := D.width_pos
    have hη := C.η_pos
    rw [C.regular_G _ D.width ⟨by linarith, by linarith⟩ 0 (by simp [hη.le]) hδ]
    exact one_pos
  · exact C.vertical_pos k hk (C.abs_windowX_sub_one h) hδ

/-- **The vertical of the finger points out of the level.** -/
theorem radial_fingerFraming {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 1 - C.η < windowX C.eps t)
    {W : ℂ × ℝ} (hW : fderiv ℝ C.cyl (C.conjCoord t) W = C.fingerFraming t) :
    0 < radial (C.conjCoord t).1 W := by
  obtain ⟨he, hy, hT⟩ := C.reflect_facts h
  obtain ⟨h0, -⟩ := C.mem_of_near h
  have hv : C.fingerFraming t =
      chartVertical D.φ (bandPoint (windowX C.eps t) (C.fingerY t)) := by
    rw [fingerFraming, detourFraming, periodicContinuation_eq one_pos _ ht,
      detourFramingRaw_of_abs_le (by linarith [C.abs_fingerY_le (t := t) (by linarith) ht.2.le])]
  rw [conjCoord] at hW ⊢
  rw [← he] at hW ⊢
  refine C.radial_pos _ (C.abs_windowX_sub_one h) (fun δ hδ => ?_) hW
  rw [show C.rho.toFun (C.rho.symm.toFun (C.reflect (windowTime t))) = C.reflect (windowTime t)
    from C.rho.toFun_symm _, hv, hy] at hδ
  exact C.vertical_pos 0 (by push_cast; exact ⟨by linarith [hT.1], by linarith [hT.2]⟩)
    (C.abs_windowX_sub_one h) hδ

/-- Near the side the velocities are those of the coordinates. -/
theorem deriv_of_near {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    deriv (D.sumCurve (windowCap C.eps) (windowCap C.eps)) t =
        fderiv ℝ C.cyl (C.coord t)
          (⟨(deriv C.shadow t).1, deriv C.rise t⟩, (deriv C.shadow t).2) ∧
      deriv C.fingerCurve t = fderiv ℝ C.cyl (C.conjCoord t)
          (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2) := by
  obtain ⟨h0, h1⟩ := C.mem_of_near h
  obtain ⟨hc, hj, -, -⟩ := C.hasDerivAt_coord h
  obtain ⟨q0, q1⟩ := C.coord_ne_zero t
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ico (0 : ℝ) 1 ∧ 1 - C.η < windowX C.eps s :=
    (Filter.Eventually.and (Ico_mem_nhds (by linarith) (by linarith))
      ((contDiff_windowX C.eps).continuous.continuousAt.eventually (eventually_gt_nhds h)))
  constructor
  · refine ((((C.contDiffAt_cyl q0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      hc).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hev] with s hs using (C.sum_of_near hs.1 hs.2).1
  · refine ((((C.contDiffAt_cyl q1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      hj).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hev] with s hs using C.finger_of_near hs.1 hs.2

/-- The band sum is an embedded loop. -/
theorem isEmbeddedLoop_sum :
    IsEmbeddedLoop (D.sumCurve (windowCap C.eps) (windowCap C.eps)) where
  smooth := D.contDiff_sumCurve C.isBandCap_cap C.isBandCap_cap
  periodic := D.periodic_sumCurve
  deriv_ne_zero t := (D.linearIndependent_sum C.isBandCap_cap C.isBandCap_cap t).ne_zero 0
  eq_imp := D.sumCurve_eq_imp C.isBandCap_cap C.isBandCap_cap

/-- Mixed framings of the band sum are framings. -/
theorem isFraming_blend_sum {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsFraming (D.sumCurve (windowCap C.eps) (windowCap C.eps))
      (C.blend (D.sumFraming (windowCap C.eps) (windowCap C.eps)) C.coord r) where
  smooth := C.contDiff_blend_const (D.contDiff_sumFraming C.isBandCap_cap C.isBandCap_cap)
    D.periodic_sumFraming (fun t => (C.coord_ne_zero t).1) (fun t h => (C.contDiffAt_coord h).1) r
  periodic := periodicContinuation_periodic _ _
  ne_smul_deriv := ne_smul_deriv_of_period D.periodic_sumCurve
    (periodicContinuation_periodic _ _) fun t ht c => by
    refine C.blend_ne_smul (δ := (⟨(deriv C.shadow t).1, deriv C.rise t⟩, (deriv C.shadow t).2))
      hr ht (fun c e => ?_) (fun h => ?_) c
    · have := (LinearIndependent.pair_iff.1
        (D.linearIndependent_sum C.isBandCap_cap C.isBandCap_cap t) c (-1)
        (by rw [e]; module)).2
      norm_num at this
    · obtain ⟨-, -, hlev, -⟩ := C.hasDerivAt_coord h
      exact ⟨(C.coord_ne_zero t).1, (C.deriv_of_near h).1, rfl, hlev, by rw [C.coord_eq],
        fun W => C.radial_sumFraming ht h⟩

/-- Mixed framings of the finger are framings. -/
theorem isFraming_blend_finger {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hfr : IsFraming C.fingerCurve C.fingerFraming) :
    IsFraming C.fingerCurve (C.blend C.fingerFraming C.conjCoord r) where
  smooth := C.contDiff_blend_const hfr.smooth hfr.periodic (fun t => (C.coord_ne_zero t).2)
    (fun t h => (C.contDiffAt_coord h).2) r
  periodic := periodicContinuation_periodic _ _
  ne_smul_deriv := ne_smul_deriv_of_period (periodicContinuation_periodic _ _)
    (periodicContinuation_periodic _ _) fun t ht c => by
    refine C.blend_ne_smul (δ := (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2))
      hr ht (hfr.ne_smul_deriv t) (fun h => ?_) c
    obtain ⟨-, -, -, hlev⟩ := C.hasDerivAt_coord h
    exact ⟨(C.coord_ne_zero t).2, (C.deriv_of_near h).2, rfl, hlev,
      by rw [conjCoord, C.coord_eq]; rfl, fun W => C.radial_fingerFraming ht h⟩

/-- **The framing of the band sum** is one with the self-linking of the vertical one. -/
theorem acrossFraming_props :
    IsFraming (D.sumCurve (windowCap C.eps) (windowCap C.eps)) C.acrossFraming ∧
      ∀ k, HasPushOffLinking (D.sumCurve (windowCap C.eps) (windowCap C.eps))
          (D.sumFraming (windowCap C.eps) (windowCap C.eps)) k →
        HasPushOffLinking (D.sumCurve (windowCap C.eps) (windowCap C.eps)) C.acrossFraming k := by
  refine ⟨C.isFraming_blend_sum ⟨zero_le_one, le_rfl⟩, fun k hk => ?_⟩
  have hγ := C.isEmbeddedLoop_sum
  have hμ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have := HasPushOffLinking.of_family (Γ := fun _ => D.sumCurve (windowCap C.eps) (windowCap C.eps))
    (W := fun u => C.blend (D.sumFraming (windowCap C.eps) (windowCap C.eps)) C.coord
      (smoothTransition u))
    (hγ.smooth.comp contDiff_snd)
    (C.contDiff_blend (D.contDiff_sumFraming C.isBandCap_cap C.isBandCap_cap)
      D.periodic_sumFraming (fun t => (C.coord_ne_zero t).1) (fun t h => (C.contDiffAt_coord h).1)
      smoothTransition.contDiff)
    (fun _ => hγ.periodic) (fun _ => hγ.eq_imp) (fun _ => hγ.deriv_ne_zero)
    (fun u => C.isFraming_blend_sum (hμ u)) (k := k)
    (by simp only [smoothTransition.zero, C.blend_zero D.periodic_sumFraming]; exact hk)
  simpa [acrossFraming, smoothTransition.one] using this

variable {F : ℝ × ℝ → ℝ} {I : DiscIsotopy}
  (hF : ∀ t, 1 - C.η < windowX C.eps t → F (C.shadow t) = C.rise t)
  (hzero : ∀ t, 1 - C.η < windowX C.eps t → windowX C.eps t < 1 - C.η / 2 →
    ∀ᶠ p in 𝓝 (C.shadow t), F p = 0)
  (hkeep : ∀ t Z u, (I.toFun t (Z, u)).1.re = Z.re ∧ (I.toFun t (Z, u)).2 = u)
  (hfix : ∀ t Z u, F (Z.re, u) = 0 → I.toFun t (Z, u) = (Z, u))
  (hshear : ∀ Z u, |Z.im| ≤ 3 → I.toFun 1 (Z, u) = (⟨Z.re, Z.im - 2 * F (Z.re, u)⟩, u))
  {R : ℝ} (hR : ∀ q ∈ I.support, coordRadius q < R)

include hkeep in
/-- The last stage of a shear keeps horizontal parts of vectors. -/
theorem fderiv_shear (q δ : ℂ × ℝ) :
    (fderiv ℝ (I.toFun 1) q δ).1.re = δ.1.re ∧ (fderiv ℝ (I.toFun 1) q δ).2 = δ.2 := by
  have hI : ContDiff ℝ ∞ (I.toFun 1) := I.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hd := (hI.differentiable (by simp) q).hasFDerivAt
  constructor
  · have h := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp q hd
    exact DFunLike.congr_fun (h.unique ((Complex.reCLM.comp
      (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun p => (hkeep 1 p.1 p.2).1))) δ
  · have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp q hd
    exact DFunLike.congr_fun (h.unique ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun p => (hkeep 1 p.1 p.2).2))) δ

include hF hzero hkeep hfix hshear hR in
/-- **The image of the framing of the band sum** is a framing of the finger with the self-linking
of its vertical one. -/
theorem pushedFraming_props :
    IsFraming C.fingerCurve (fun t => fderiv ℝ (C.spacePush I)
        (D.sumCurve (windowCap C.eps) (windowCap C.eps) t) (C.acrossFraming t)) ∧
      ∀ k, HasPushOffLinking C.fingerCurve C.fingerFraming k →
        HasPushOffLinking C.fingerCurve (fun t => fderiv ℝ (C.spacePush I)
          (D.sumCurve (windowCap C.eps) (windowCap C.eps) t) (C.acrossFraming t)) k := by
  obtain ⟨H, W, α, -, -, hHl, hWf, hH1, hW1, -⟩ := C.exists_fingerMotion
  have hγ : IsEmbeddedLoop C.fingerCurve := hH1 ▸ hHl 1
  have hfr : IsFraming C.fingerCurve C.fingerFraming := hH1 ▸ hW1 ▸ hWf 1
  have hv := (C.acrossFraming_props).1
  set γs := D.sumCurve (windowCap C.eps) (windowCap C.eps)
  set w : ℝ → E3 := fun t => fderiv ℝ (C.spacePush I) (γs t) (C.acrossFraming t)
  set w₁ : ℝ → E3 := C.blend C.fingerFraming C.conjCoord 1
  have hmem : ∀ t, γs t ∈ C.goodSet I R := fun t => by
    rw [show γs t = γs (Int.fract t) by
      simpa [γs, Int.self_sub_floor] using
        ((D.periodic_sumCurve (c := windowCap C.eps) (d := windowCap C.eps)).sub_int_mul_eq
          ⌊t⌋ (x := t)).symm]
    exact (C.spacePush_sum hF hshear hR ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).1
  have hws : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun t =>
    (((C.contDiffAt_spacePush hR (hmem t)).1.fderiv_right (by norm_num)).comp t
      (C.isEmbeddedLoop_sum.smooth.contDiffAt)).clm_apply hv.smooth.contDiffAt
  have hwp : Periodic w 1 := fun t => by
    simp only [w, γs, D.periodic_sumCurve t, hv.periodic t]
  have hw₁ : IsFraming C.fingerCurve w₁ := C.isFraming_blend_finger ⟨zero_le_one, le_rfl⟩ hfr
  -- the two agree away from the side and have horizontal parts across the shadow near it
  have key : ∀ t ∈ Ico (0 : ℝ) 1, w t = w₁ t ∨ (1 - C.η < windowX C.eps t ∧
      ∃ E : ℂ × ℝ, E.1.re = -(deriv C.shadow t).2 ∧ E.2 = (deriv C.shadow t).1 ∧
        w t = fderiv ℝ C.cyl (C.conjCoord t) E ∧
        w₁ t = fderiv ℝ C.cyl (C.conjCoord t) (shadowNormal (deriv C.shadow t))) := by
    intro t ht
    simp only [w, w₁, acrossFraming, C.blend_eq _ _ _ ht]
    rcases lt_or_ge (windowX C.eps t) (1 - 5 * C.η / 8) with h | h
    · left
      have hη := C.η_pos
      rw [(C.spacePush_near_sum hF hshear hR hzero hfix ht (by linarith)).fderiv_eq, fderiv_id]
      have hout : 480 * t ≤ 233 ∨ 471 ≤ 480 * t := by
        by_contra hc
        push Not at hc
        linarith [C.near_of_mem ⟨hc.1.le, hc.2.le⟩]
      have hfe : D.sumFraming (windowCap C.eps) (windowCap C.eps) t = C.fingerFraming t := by
        rw [fingerFraming, detourFraming, periodicContinuation_eq one_pos _ ht]
        rcases le_or_gt (480 * t) 224 with h4 | h4
        · have hε := C.eps_le
          rw [(C.sum_left ht h4).2, detourFramingRaw_of_eq (windowX_of_outside C.eps_pos.le
            (.inl (by linarith)))]
        · rw [(C.sum_outer ht h4 hout).2,
            detourFramingRaw_of_abs_le (by linarith [C.abs_fingerY_le h4.le ht.2.le])]
      have hq : C.conjCoord t = C.coord t := by
        rw [conjCoord, C.coord_eq]
        refine Prod.ext (Complex.ext rfl ?_) rfl
        simp [(C.rise_props t).2.2 hout]
      show blendRaw C _ C.coord 1 t = _
      simp only [blendRaw, acrossVector, hfe, hq]
    · right
      have hn : 1 - C.η < windowX C.eps t := by linarith [C.η_pos]
      obtain ⟨e, hg⟩ := C.shear_coord hF hshear hn
      obtain ⟨q0, q1⟩ := C.coord_ne_zero t
      obtain ⟨e1, e2⟩ := fderiv_shear hkeep (C.coord t) (shadowNormal (deriv C.shadow t))
      refine ⟨hn, fderiv ℝ (I.toFun 1) (C.coord t) (shadowNormal (deriv C.shadow t)),
        by rw [e1]; rfl, by rw [e2]; rfl, ?_, ?_⟩
      · have hI : ContDiff ℝ ∞ (I.toFun 1) := I.contDiff.comp (contDiff_const.prodMk contDiff_id)
        have hev : C.spacePush I ∘ C.cyl =ᶠ[𝓝 (C.coord t)] C.cyl ∘ I.toFun 1 := by
          filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds q0)] with p hp
          exact C.spacePush_cyl hp
        have hgood : C.cyl (C.coord t) ∈ C.goodSet I R := .inr (mem_image_of_mem _ hg)
        have hI1 : I.toFun 1 (C.coord t) = C.conjCoord t := e
        have h' := DFunLike.congr_fun (hev.fderiv_eq (𝕜 := ℝ)) (shadowNormal (deriv C.shadow t))
        rw [fderiv_comp _ ((C.contDiffAt_spacePush hR hgood).1.differentiableAt (by simp))
            ((C.contDiffAt_cyl q0).differentiableAt (by simp)),
          fderiv_comp _ (by rw [hI1]; exact (C.contDiffAt_cyl q1).differentiableAt (by simp))
            (hI.differentiable (by simp) _), hI1] at h'
        simp only [γs, (C.sum_of_near ht hn).1, blendRaw, acrossVector,
          (C.weight_props t).2.2 h, mul_one, sub_self, zero_smul, one_smul, zero_add]
        exact h'
      · simp only [blendRaw, acrossVector, (C.weight_props t).2.2 h, mul_one, sub_self, zero_smul,
          one_smul, zero_add]
  have hind : ∀ s : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ c : ℝ,
      (1 - s) • w₁ t + s • w t ≠ c • deriv C.fingerCurve t := by
    intro s t ht c e
    rcases key t ht with h | ⟨hn, E, hE1, hE2, hwE, hw1E⟩
    · rw [h, ← add_smul, sub_add_cancel, one_smul] at e
      exact hw₁.ne_smul_deriv t c e
    · rw [hwE, hw1E, (C.deriv_of_near hn).2, ← map_smul, ← map_smul, ← map_smul,
        ← map_add] at e
      have e' := (C.bijective_fderiv_cyl (C.coord_ne_zero t).2).1 e
      have h1 := (C.deriv_shadow hn).1
      have := (independent_flat h1
        (E := (1 - s) • shadowNormal (deriv C.shadow t) + s • E)
        (δ := (⟨(deriv C.shadow t).1, -deriv C.rise t⟩, (deriv C.shadow t).2)) rfl
        ⟨by simp [shadowNormal, hE1]; ring, by simp [shadowNormal, hE2]; ring⟩
        (a := -c) (b := 1) (by rw [one_smul, e', neg_smul, neg_add_cancel])).2
      norm_num at this
  have hw : IsFraming C.fingerCurve w := ⟨hws, hwp, ne_smul_deriv_of_period hγ.periodic hwp
    fun t ht c e => hind 1 t ht c (by simpa using e)⟩
  refine ⟨hw, fun k hk => ?_⟩
  have hμ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have h1 := HasPushOffLinking.of_family (Γ := fun _ => C.fingerCurve)
    (W := fun u => C.blend C.fingerFraming C.conjCoord (smoothTransition u))
    (hγ.smooth.comp contDiff_snd)
    (C.contDiff_blend hfr.smooth hfr.periodic (fun t => (C.coord_ne_zero t).2)
      (fun t h => (C.contDiffAt_coord h).2) smoothTransition.contDiff)
    (fun _ => hγ.periodic) (fun _ => hγ.eq_imp) (fun _ => hγ.deriv_ne_zero)
    (fun u => C.isFraming_blend_finger (hμ u) hfr) (k := k)
    (by simp only [smoothTransition.zero, C.blend_zero hfr.periodic]; exact hk)
  simp only [smoothTransition.one] at h1
  have h2 := HasPushOffLinking.of_family (Γ := fun _ => C.fingerCurve)
    (W := fun u t => (1 - u) • w₁ t + u • w t)
    (hγ.smooth.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).smul (hw₁.smooth.comp contDiff_snd)).add
      (contDiff_fst.smul (hws.comp contDiff_snd)))
    (fun _ => hγ.periodic) (fun _ => hγ.eq_imp) (fun _ => hγ.deriv_ne_zero)
    (fun u => ⟨(hw₁.smooth.const_smul (1 - u)).add (hws.const_smul u),
      fun t => by simp only [hw₁.periodic t, hwp t],
      ne_smul_deriv_of_period hγ.periodic (fun t => by simp only [hw₁.periodic t, hwp t])
        (hind u)⟩) (k := k) (by simpa using h1)
  simpa using h2

end SlideWindow

end Kirby.SlideHandlebody

end
