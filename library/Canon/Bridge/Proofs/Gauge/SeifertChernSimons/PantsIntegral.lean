import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurl
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Curls on a pair of pants

A one-form on the plane less the points `±2` which is a multiple of the angle near the two points
and far out has a curl whose integral over the pair of pants is `2π` times the outer multiple less
the two inner ones.  A function of three variables which is a function of the first two plus the
derivative along the third of a periodic one integrates over the pants times a period like the
function of two variables.

## Main results

* `Gauge.setIntegral_planeCurl_pants`.
* `Gauge.setIntegral_pantsSlab`.
-/

noncomputable section

open MeasureTheory Filter Set Complex
open scoped ContDiff Topology

namespace Gauge

/-- The pair of pants: the disc of radius `8` less the discs of radius `1/2` about `±2`. -/
def pantsRegion : Set ℂ :=
  Metric.closedBall 0 8 \ (Metric.ball (-2) (1 / 2) ∪ Metric.ball 2 (1 / 2))

theorem isCompact_pantsRegion : IsCompact pantsRegion :=
  (isCompact_closedBall (0 : ℂ) 8).diff (Metric.isOpen_ball.union Metric.isOpen_ball)

theorem ne_of_mem_pantsRegion {z : ℂ} (hz : z ∈ pantsRegion) : z ≠ -2 ∧ z ≠ 2 :=
  ⟨fun h => hz.2 (Or.inl (by simp [h])), fun h => hz.2 (Or.inr (by simp [h]))⟩

/-- The profile that is `0` near a hole and `1` from the radius `1/2` on. -/
private def holeProfile (s : ℝ) : ℝ := Real.smoothTransition (9 * s - 1)

private theorem holeProfile_eq_one {s : ℝ} (h : 2 / 9 ≤ s) : holeProfile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem isProfile_holeProfile : Canon.IsProfile holeProfile where
  contDiff := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  eventually_zero := (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 9)).mono fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  one := (eventually_gt_nhds (by norm_num : (2 / 9 : ℝ) < 1)).mono fun c hc s hs =>
    holeProfile_eq_one (by linarith)

private theorem profileDensity_holeProfile {z : ℂ} (h : 2 / 9 < normSq z) :
    Canon.profileDensity holeProfile z = 0 := by
  have he : holeProfile =ᶠ[𝓝 (normSq z)] fun _ => (1 : ℝ) :=
    (eventually_gt_nhds h).mono fun s hs => holeProfile_eq_one hs.le
  simp [Canon.profileDensity, he.deriv_eq]

private theorem holeProfile_of_half_le {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : 2 / 9 < normSq z := by
  rw [normSq_eq_norm_sq]
  nlinarith

/-- The profile form, on a vector. -/
private def holeForm (z w : ℂ) : ℝ :=
  w.re * Canon.profileFormRe holeProfile z + w.im * Canon.profileFormIm holeProfile z

private theorem holeProfile_mul_im_div (z w : ℂ) :
    holeProfile (normSq z) * (w / z).im = holeForm z w := by
  simp only [holeForm, Canon.profileFormRe, Canon.profileFormIm, Canon.profileQuotient, div_im]
  ring

private theorem planeCurl_const_mul_holeForm (C : ℝ) (a z : ℂ) :
    Canon.planeCurl (fun y w => C * holeForm (y - a) w) z =
      C * Canon.profileDensity holeProfile (z - a) := by
  have hR : DifferentiableAt ℝ (Canon.profileFormRe holeProfile) (z - a) :=
    isProfile_holeProfile.contDiff_profileFormRe.differentiable (by simp) _
  have hI : DifferentiableAt ℝ (Canon.profileFormIm holeProfile) (z - a) :=
    isProfile_holeProfile.contDiff_profileFormIm.differentiable (by simp) _
  have e1 : (fun y => C * holeForm (y - a) 1) =
      fun y => C * Canon.profileFormRe holeProfile (y - a) := by
    funext y
    simp [holeForm]
  have eI : (fun y => C * holeForm (y - a) I) =
      fun y => C * Canon.profileFormIm holeProfile (y - a) := by
    funext y
    simp [holeForm]
  have hI' : DifferentiableAt ℝ (fun y => Canon.profileFormIm holeProfile (y - a)) z :=
    DifferentiableAt.comp (f := fun y => y - a) z hI (differentiableAt_id.sub_const a)
  have hR' : DifferentiableAt ℝ (fun y => Canon.profileFormRe holeProfile (y - a)) z :=
    DifferentiableAt.comp (f := fun y => y - a) z hR (differentiableAt_id.sub_const a)
  rw [Canon.planeCurl, e1, eI, fderiv_const_mul hI', fderiv_const_mul hR', fderiv_comp_sub,
    fderiv_comp_sub, ← isProfile_holeProfile.curl_profileForm]
  simp only [smul_apply, smul_eq_mul]
  ring

variable {f : ℂ → ℂ → ℝ} {C₁ C₂ C₃ : ℝ}

/-- **Stokes' theorem on the pair of pants.** -/
theorem setIntegral_planeCurl_pants
    (hf : ∀ v, ContDiffOn ℝ ∞ (fun z => f z v) {z | z ≠ -2 ∧ z ≠ 2})
    (h₁ : ∀ z w, z ≠ -2 → ‖z + 2‖ < 1 → f z w = C₁ * (w / (z + 2)).im)
    (h₂ : ∀ z w, z ≠ 2 → ‖z - 2‖ < 1 → f z w = C₂ * (w / (z - 2)).im)
    (h₃ : ∀ z w, 7 ≤ ‖z‖ → f z w = C₃ * (w / (z + 2)).im) :
    ∫ z in pantsRegion, Canon.planeCurl f z = 2 * Real.pi * (C₃ - C₁ - C₂) := by
  set χ := fun z : ℂ => holeProfile (normSq (z + 2)) * holeProfile (normSq (z - 2))
  set F := fun z w : ℂ => χ z * f z w
  have far : ∀ z : ℂ, 1 / 2 ≤ ‖z + 2‖ → 1 / 2 ≤ ‖z - 2‖ →
      F =ᶠ[𝓝 z] f := fun z ha hb => by
    have hn : ∀ᶠ y in 𝓝 z, 2 / 9 < normSq (y + 2) ∧ 2 / 9 < normSq (y - 2) :=
      ((continuous_normSq.comp (continuous_id.add continuous_const)).continuousAt.eventually_const_lt
        (holeProfile_of_half_le ha)).and
      ((continuous_normSq.comp (continuous_id.sub continuous_const)).continuousAt.eventually_const_lt
        (holeProfile_of_half_le hb))
    exact hn.mono fun y hy => funext fun w => by
      simp [F, χ, holeProfile_eq_one hy.1.le, holeProfile_eq_one hy.2.le]
  have near : ∀ (z : ℂ), (‖z + 2‖ < 1 → F =ᶠ[𝓝 z] fun y w => C₁ * holeForm (y - -2) w) ∧
      (‖z - 2‖ < 1 → F =ᶠ[𝓝 z] fun y w => C₂ * holeForm (y - 2) w) := fun z => by
    constructor <;> intro h
    · filter_upwards [((continuous_id.add continuous_const).norm.continuousAt.eventually_lt_const
        h)] with y hy
      simp only [Pi.add_apply, id_eq] at hy
      funext w
      have hb : 2 / 9 < normSq (y - 2) := holeProfile_of_half_le (by
        have := norm_sub_le (y + 2) (y - 2)
        norm_num [show (y + 2) - (y - 2) = 4 by ring] at this
        linarith)
      rw [← holeProfile_mul_im_div, sub_neg_eq_add]
      simp only [F, χ, holeProfile_eq_one hb.le, mul_one]
      rcases eq_or_ne y (-2) with rfl | hne
      · simp [isProfile_holeProfile.eventually_zero.self_of_nhds]
      · rw [h₁ y w hne hy]; ring
    · filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const
        h)] with y hy
      simp only [Pi.sub_apply, id_eq] at hy
      funext w
      have hb : 2 / 9 < normSq (y + 2) := holeProfile_of_half_le (by
        have := norm_sub_le (y + 2) (y - 2)
        norm_num [show (y + 2) - (y - 2) = 4 by ring] at this
        linarith)
      rw [← holeProfile_mul_im_div]
      simp only [F, χ, holeProfile_eq_one hb.le, one_mul]
      rcases eq_or_ne y 2 with rfl | hne
      · simp [isProfile_holeProfile.eventually_zero.self_of_nhds]
      · rw [h₂ y w hne hy]; ring
  have hFs : ∀ v, ContDiff ℝ ∞ fun z => F z v := fun v =>
    contDiff_iff_contDiffAt.2 fun z => by
      have hh : ∀ a : ℂ, ContDiffAt ℝ ∞ (fun y => C₁ * holeForm (y - a) v) z ∧
          ContDiffAt ℝ ∞ (fun y => C₂ * holeForm (y - a) v) z := fun a => by
        have h : ContDiff ℝ ∞ fun y : ℂ => holeForm (y - a) v :=
          (contDiff_const.mul (isProfile_holeProfile.contDiff_profileFormRe.comp
            (contDiff_id.sub contDiff_const))).add
          (contDiff_const.mul (isProfile_holeProfile.contDiff_profileFormIm.comp
            (contDiff_id.sub contDiff_const)))
        exact ⟨(contDiff_const.mul h).contDiffAt, (contDiff_const.mul h).contDiffAt⟩
      by_cases ha : ‖z + 2‖ < 1
      · exact (hh (-2)).1.congr_of_eventuallyEq (((near z).1 ha).mono fun y hy => congrFun hy v)
      by_cases hb : ‖z - 2‖ < 1
      · exact (hh 2).2.congr_of_eventuallyEq (((near z).2 hb).mono fun y hy => congrFun hy v)
      rw [not_lt] at ha hb
      have hmem : z ≠ -2 ∧ z ≠ 2 :=
        ⟨fun e => by simp [e] at ha; linarith, fun e => by simp [e] at hb; linarith⟩
      exact ((hf v).contDiffAt ((isOpen_ne.inter isOpen_ne).mem_nhds hmem)).congr_of_eventuallyEq
        ((far z (by linarith) (by linarith)).mono fun y hy => congrFun hy v)
  have hsum : ∀ z, Canon.planeCurl F z = pantsRegion.indicator (Canon.planeCurl f) z +
      C₁ * Canon.profileDensity holeProfile (z - -2) +
      C₂ * Canon.profileDensity holeProfile (z - 2) := fun z => by
    by_cases hz : z ∈ pantsRegion
    · have h2 := hz.2
      simp only [mem_union, Metric.mem_ball, dist_eq_norm, not_or, not_lt, sub_neg_eq_add] at h2
      rw [indicator_of_mem hz,
        Canon.planeCurl_congr (far z h2.1 h2.2),
        profileDensity_holeProfile (holeProfile_of_half_le (by rw [sub_neg_eq_add]; exact h2.1)),
        profileDensity_holeProfile (holeProfile_of_half_le h2.2)]
      ring
    rw [indicator_of_notMem hz, zero_add]
    replace hz : ‖z‖ ≤ 8 → ‖z + 2‖ < 1 / 2 ∨ ‖z - 2‖ < 1 / 2 := fun h => by
      by_contra h'
      rw [not_or] at h'
      exact hz ⟨by simpa using h, by simpa [Metric.mem_ball, dist_eq_norm] using h'⟩
    have htri := norm_sub_le (z + 2) (z - 2)
    norm_num [show (z + 2) - (z - 2) = 4 by ring] at htri
    by_cases ha : ‖z + 2‖ < 1
    · rw [Canon.planeCurl_congr ((near z).1 ha), planeCurl_const_mul_holeForm,
        profileDensity_holeProfile (z := z - 2) (holeProfile_of_half_le (by linarith))]
      ring
    by_cases hb : ‖z - 2‖ < 1
    · rw [Canon.planeCurl_congr ((near z).2 hb), planeCurl_const_mul_holeForm,
        profileDensity_holeProfile (z := z - -2)
          (holeProfile_of_half_le (by rw [sub_neg_eq_add]; linarith))]
      ring
    rw [not_lt] at ha hb
    have h8 : 8 < ‖z‖ := by
      by_contra h
      rcases hz (not_lt.1 h) with h' | h' <;> linarith
    have he : f =ᶠ[𝓝 z] fun y w => C₃ * holeForm (y - -2) w := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt h8] with y hy
      funext w
      have h2 : 6 ≤ ‖y + 2‖ := by
        have := norm_sub_le (y + 2) (2 : ℂ)
        norm_num at this
        linarith
      rw [sub_neg_eq_add, ← holeProfile_mul_im_div,
        holeProfile_eq_one (holeProfile_of_half_le (by linarith)).le, one_mul,
        h₃ y w (by linarith)]
    rw [Canon.planeCurl_congr ((far z (by linarith) (by linarith)).trans he),
      planeCurl_const_mul_holeForm,
      profileDensity_holeProfile (z := z - -2)
        (holeProfile_of_half_le (by rw [sub_neg_eq_add]; linarith)),
      profileDensity_holeProfile (z := z - 2) (holeProfile_of_half_le (by linarith))]
    ring
  have hfar : ∀ z w, 7 ≤ ‖z‖ → F z w = C₃ * (w / (z + 2)).im := fun z w hz => by
    have ha : 1 / 2 ≤ ‖z + 2‖ := by
      have := norm_sub_le (z + 2) (2 : ℂ)
      norm_num at this
      linarith
    have hb : 1 / 2 ≤ ‖z - 2‖ := by
      have := norm_add_le (z - 2) (2 : ℂ)
      norm_num at this
      linarith
    rw [← h₃ z w hz, ← congrFun (far z ha hb).self_of_nhds w]
  have hi : ∀ (C : ℝ) (a : ℂ),
      Integrable fun z => C * Canon.profileDensity holeProfile (z - a) := fun C a =>
    (((Canon.continuous_profileDensity isProfile_holeProfile).integrable_of_hasCompactSupport
      (Canon.hasCompactSupport_profileDensity isProfile_holeProfile)).comp_sub_right a).const_mul C
  have hcont : Continuous (Canon.planeCurl F) :=
    (((hFs I).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.sub
      ((((hFs 1).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hFc : HasCompactSupport (Canon.planeCurl F) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 8) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hn : z ∉ pantsRegion := fun h => by
      simp [pantsRegion] at h
      linarith [h.1]
    have ha : 1 / 2 ≤ ‖z + 2‖ := by
      have := norm_sub_le (z + 2) (2 : ℂ)
      norm_num at this
      linarith
    have hb : 1 / 2 ≤ ‖z - 2‖ := by
      have := norm_add_le (z - 2) (2 : ℂ)
      norm_num at this
      linarith
    rw [hsum, indicator_of_notMem hn,
      profileDensity_holeProfile (holeProfile_of_half_le (by rw [sub_neg_eq_add]; exact ha)),
      profileDensity_holeProfile (holeProfile_of_half_le hb)]
    ring
  have htot : ∫ z, Canon.planeCurl F z = 2 * Real.pi * C₃ := by
    rw [← integral_sub_right_eq_self (Canon.planeCurl F) (2 : ℂ)]
    have e : (fun z => Canon.planeCurl F (z - 2)) =
        Canon.planeCurl (fun y w => F (y - 2) w) := funext fun z => by
      simp only [Canon.planeCurl]
      rw [fderiv_comp_sub (f := fun y => F y I), fderiv_comp_sub (f := fun y => F y 1)]
    rw [e]
    refine Canon.integral_planeCurl (R := 9)
      (fun v => ((hFs v).of_le (by simp)).comp (contDiff_id.sub contDiff_const)) fun z w hz => ?_
    have := norm_sub_norm_le z (2 : ℂ)
    rw [RCLike.norm_ofNat] at this
    simp [hfar (z - 2) w (by linarith)]
  have hF' : Integrable (Canon.planeCurl F) := hcont.integrable_of_hasCompactSupport hFc
  rw [← integral_indicator isCompact_pantsRegion.measurableSet,
    show pantsRegion.indicator (Canon.planeCurl f) = fun z => Canon.planeCurl F z -
        C₁ * Canon.profileDensity holeProfile (z - -2) -
        C₂ * Canon.profileDensity holeProfile (z - 2) from funext fun z => by rw [hsum]; ring,
    integral_sub
      (f := fun z => Canon.planeCurl F z - C₁ * Canon.profileDensity holeProfile (z - -2))
      (hF'.sub (hi C₁ _)) (hi C₂ _), integral_sub hF' (hi C₁ _), htot,
    integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (Canon.profileDensity holeProfile),
    integral_sub_right_eq_self (Canon.profileDensity holeProfile),
    Canon.integral_profileDensity isProfile_holeProfile]
  ring

/-- The plane part of a point of three-space. -/
def planeProj : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight I

/-- Space as the plane times the line of the third coordinate. -/
def spaceSplit : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (2 : Fin 3)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)

theorem spaceSplit_apply (t : Fin 3 → ℝ) : spaceSplit t = (t 2, planeProj t) := by
  refine Prod.ext rfl ?_
  simp [spaceSplit, planeProj, Complex.measurableEquivPi_symm_apply, Fin.removeNth,
    MeasurableEquiv.prodCongr, Fin.succAbove, Fin.lt_def]

theorem volume_preserving_spaceSplit : MeasurePreserving spaceSplit :=
  ((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (2 : Fin 3))

/-- The pants times a period. -/
def pantsSlab : Set (Fin 3 → ℝ) := {t | planeProj t ∈ pantsRegion ∧ t 2 ∈ Icc (0 : ℝ) 1}

/-- **Fubini on the pants times a period.** -/
theorem setIntegral_pantsSlab {F : ℂ → ℝ} {G : (Fin 3 → ℝ) → ℝ}
    (hF : ContinuousOn F pantsRegion)
    (hG : ContDiffOn ℝ 1 G (planeProj ⁻¹' {z | z ≠ -2 ∧ z ≠ 2}))
    (hper : ∀ t, G (t + Pi.single 2 1) = G t) :
    ∫ t in pantsSlab, (F (planeProj t) - fderiv ℝ G t (Pi.single 2 1)) =
      ∫ z in pantsRegion, F z := by
  set O := planeProj ⁻¹' {z : ℂ | z ≠ -2 ∧ z ≠ 2}
  have hO : IsOpen O := (isOpen_ne.inter isOpen_ne).preimage planeProj.continuous
  set D := fun p : ℝ × ℂ => fderiv ℝ G (spaceSplit.symm p) (Pi.single 2 1)
  have hcoord : ∀ p : ℝ × ℂ, spaceSplit.symm p 2 = p.1 ∧ planeProj (spaceSplit.symm p) = p.2 :=
    fun p => by
      have h := spaceSplit_apply (spaceSplit.symm p)
      rw [MeasurableEquiv.apply_symm_apply] at h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have hpre : pantsSlab = spaceSplit ⁻¹' (Icc (0 : ℝ) 1 ×ˢ pantsRegion) := by
    ext t
    simp [pantsSlab, spaceSplit_apply, and_comm]
  have hsymm : Continuous spaceSplit.symm := by
    have : (spaceSplit.symm : ℝ × ℂ → Fin 3 → ℝ) = fun p => ![p.2.re, p.2.im, p.1] := by
      funext p i
      obtain ⟨h1, h2⟩ := hcoord p
      fin_cases i
      · simpa [planeProj] using congrArg Complex.re h2
      · simpa [planeProj] using congrArg Complex.im h2
      · simpa using h1
    rw [this]
    exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have hmaps : MapsTo spaceSplit.symm (Icc (0 : ℝ) 1 ×ˢ pantsRegion) O := fun p hp => by
    simp only [O, Set.mem_preimage, (hcoord p).2]
    exact ne_of_mem_pantsRegion hp.2
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ pantsRegion) :=
    ((((hG.fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn).clm_apply continuousOn_const).comp
      hsymm.continuousOn hmaps)
  have hFc : ContinuousOn (fun p : ℝ × ℂ => F p.2) (Icc (0 : ℝ) 1 ×ˢ pantsRegion) :=
    hF.comp continuousOn_snd fun p hp => hp.2
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ pantsRegion) := isCompact_Icc.prod isCompact_pantsRegion
  rw [hpre, ← volume_preserving_spaceSplit.setIntegral_preimage_emb
    spaceSplit.measurableEmbedding (fun p => F p.2 - D p) (Icc 0 1 ×ˢ pantsRegion) |>.trans
      (?_ : _ = ∫ z in pantsRegion, F z)]
  · refine setIntegral_congr_fun
      (spaceSplit.measurable (measurableSet_Icc.prod isCompact_pantsRegion.measurableSet))
      fun t _ => ?_
    simp only [D, MeasurableEquiv.symm_apply_apply]
    rw [spaceSplit_apply]
  rw [integral_sub (hFc.integrableOn_compact hK) (hDc.integrableOn_compact hK)]
  have h1 : ∫ p in Icc (0 : ℝ) 1 ×ˢ pantsRegion, F p.2 = ∫ z in pantsRegion, F z := by
    rw [Measure.volume_eq_prod]
    simpa using setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
      (fun _ => (1 : ℝ)) F (Icc (0 : ℝ) 1) pantsRegion
  have h2 : ∫ p in Icc (0 : ℝ) 1 ×ˢ pantsRegion, D p = 0 := by
    have hI := hDc.integrableOn_compact hK (μ := volume)
    rw [Measure.volume_eq_prod] at hI ⊢
    rw [setIntegral_prod _ hI, integral_integral_swap (by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hI)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    set c := fun s : ℝ => spaceSplit.symm (s, z)
    have hc : ∀ s, c s = c 0 + s • Pi.single 2 (1 : ℝ) := fun s => by
      apply spaceSplit.injective
      rw [spaceSplit_apply, spaceSplit_apply]
      have h0 : planeProj (Pi.single 2 (1 : ℝ)) = 0 := by simp [planeProj]
      simp only [c, map_add, map_smul, h0, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
        (hcoord _).1, (hcoord _).2]
      simp
    have hd : ∀ s, HasDerivAt (fun s => G (c s)) (D (s, z)) s := fun s => by
      have hmem : c s ∈ O := by
        simp only [O, Set.mem_preimage, c, (hcoord _).2]
        exact ne_of_mem_pantsRegion hz
      have hline : HasDerivAt c (Pi.single 2 (1 : ℝ)) s := by
        rw [funext hc]
        simpa using ((hasDerivAt_id s).smul_const (Pi.single 2 (1 : ℝ))).const_add (c 0)
      exact (((hG.differentiableOn one_ne_zero).differentiableAt
        (hO.mem_nhds hmem)).hasFDerivAt).comp_hasDerivAt s hline
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((hDc.comp (f := fun s : ℝ => (s, z)) (by fun_prop)
          fun s hs => ⟨by simpa using hs, hz⟩).intervalIntegrable)]
    rw [show c 1 = c 0 + Pi.single 2 (1 : ℝ) by rw [hc, one_smul], hper, sub_self]
  rw [h1, h2, sub_zero]

end Gauge

end
