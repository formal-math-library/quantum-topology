/-
Injective maps of the plane that are nearly conformal, and their limits.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Limits of nearly conformal maps of the plane

The integral of an injective map over the boundary of a rectangle is bounded by the area of its
image and its distortion.  By Morera's theorem the limits of injective maps whose distortion tends
to zero are holomorphic.

## Main results

* `BareCurves.norm_wedgeIntegral_add_le`: the bound for the integral over the boundary.
* `BareCurves.differentiableOn_of_tendsto`: the limits are holomorphic.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate Interval

noncomputable section

namespace BareCurves

private theorem det_eq_re_mul_im_sub (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, basisOneI]

/-- A nearly conformal linear map stretches areas as much as lengths. -/
theorem sq_norm_le_two_mul_det {L : ℂ →L[ℝ] ℂ} {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ‖L I - I * L 1‖ ≤ r * ‖L 1‖) : ‖L 1‖ ^ 2 ≤ 2 * L.det := by
  have h1 : L.det = ‖L 1‖ ^ 2 + ((conj (L 1)) * (L I - I * L 1)).im := by
    rw [det_eq_re_mul_im_sub, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have h2 := (abs_im_le_norm ((conj (L 1)) * (L I - I * L 1)))
  rw [norm_mul, norm_conj] at h2
  have h3 : ‖L 1‖ * ‖L I - I * L 1‖ ≤ ‖L 1‖ * (1 / 2 * ‖L 1‖) := by
    gcongr
    exact h.trans (by gcongr)
  have h4 := neg_abs_le ((conj (L 1)) * (L I - I * L 1)).im
  nlinarith

private theorem norm_integral_integral_le {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F (Rectangle z w)) :
    ‖∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im, F (x + y * I)‖ ≤
      ∫ p in Rectangle z w, ‖F p‖ := by
  have hRc : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hi : IntegrableOn (fun p => ‖F p‖) (Rectangle z w) := (hF.integrableOn_compact hRc).norm
  have hs : MeasurableSet (Ι z.re w.re ×ˢ Ι z.im w.im) := measurableSet_uIoc.prod measurableSet_uIoc
  have he := volume_preserving_equiv_real_prod.symm
  have hsub : measurableEquivRealProd.symm '' (Ι z.re w.re ×ˢ Ι z.im w.im) ⊆ Rectangle z w := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨uIoc_subset_uIcc hq.1, uIoc_subset_uIcc hq.2⟩
  have h1 : IntegrableOn (fun q : ℝ × ℝ => ‖F (q.1 + q.2 * I)‖) (Ι z.re w.re ×ˢ Ι z.im w.im)
      (volume.prod volume) := by
    have h2 := (he.integrableOn_image measurableEquivRealProd.symm.measurableEmbedding).1
      (hi.mono_set hsub)
    refine h2.congr_fun (fun q _ => ?_) hs
    simp [mk_eq_add_mul_I]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have h3 : ∫ x in Ι z.re w.re, ‖∫ y in z.im..w.im, F (x + y * I)‖ ≤
      ∫ x in Ι z.re w.re, ∫ y in Ι z.im w.im, ‖F (x + y * I)‖ := by
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ?_ (.of_forall fun x =>
      intervalIntegral.norm_integral_le_integral_norm_uIoc)
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    exact h1.integral_prod_left
  refine h3.trans ?_
  rw [← setIntegral_prod _ h1]
  have h4 : ∫ q in Ι z.re w.re ×ˢ Ι z.im w.im, ‖F (q.1 + q.2 * I)‖ ∂(volume.prod volume) =
      ∫ p in measurableEquivRealProd.symm '' (Ι z.re w.re ×ˢ Ι z.im w.im), ‖F p‖ := by
    rw [he.setIntegral_image_emb measurableEquivRealProd.symm.measurableEmbedding]
    refine setIntegral_congr_fun hs fun q _ => ?_
    simp [mk_eq_add_mul_I]
  rw [h4]
  exact setIntegral_mono_set hi (.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE

/-- The integral over the boundary of a rectangle is small for a nearly conformal map. -/
theorem norm_wedgeIntegral_add_le {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hinj : InjOn f U) {B r : ℝ} (hB : ∀ z ∈ U, ‖f z‖ ≤ B) (hr : r ∈ Icc (0 : ℝ) (1 / 2))
    (hc : ∀ z ∈ U, ‖fderiv ℝ f z I - I * fderiv ℝ f z 1‖ ≤ r * ‖fderiv ℝ f z 1‖) {z w : ℂ}
    (hR : Rectangle z w ⊆ U) :
    ‖wedgeIntegral z w f + wedgeIntegral w z f‖ ≤
      r * (volume.real (Rectangle z w) + 2 * volume.real (closedBall (0 : ℂ) B)) := by
  set R := Rectangle z w with hRdef
  have hRc : IsCompact R := by
    rw [hRdef, Rectangle]
    exact isCompact_uIcc.reProdIm isCompact_uIcc
  have hfd : ContinuousOn (fderiv ℝ f) R := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR
  have hd : DifferentiableOn ℝ f R := (hf.differentiableOn one_ne_zero).mono hR
  have hF : ContinuousOn (fun z => I • fderiv ℝ f z 1 - fderiv ℝ f z I) R := by fun_prop
  rw [wedgeIntegral_add_wedgeIntegral_eq, integral_boundary_rect_of_differentiableOn_real f z w hd
    (hF.integrableOn_compact hRc)]
  have hRm : MeasurableSet R := hRc.isClosed.measurableSet
  refine (norm_integral_integral_le (F := fun z => I • fderiv ℝ f z 1 - fderiv ℝ f z I) hF).trans ?_
  have h1 : ∫⁻ p in R, ENNReal.ofReal |(fderiv ℝ f p).det| = volume (f '' R) :=
    lintegral_abs_det_fderiv_eq_addHaar_image volume hRm (fun p hp =>
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hR hp))).hasFDerivAt.hasFDerivWithinAt) (hinj.mono hR)
  have hdet : ContinuousOn (fun p => |(fderiv ℝ f p).det|) R := by
    simp only [det_eq_re_mul_im_sub]
    fun_prop
  have h2 : ∫ p in R, |(fderiv ℝ f p).det| ≤ volume.real (closedBall (0 : ℂ) B) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => abs_nonneg _)
      (hdet.aestronglyMeasurable hRm), h1]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (by
      rintro _ ⟨p, hp, rfl⟩
      simpa using hB p (hR hp)))
  calc ∫ p in R, ‖I • fderiv ℝ f p 1 - fderiv ℝ f p I‖
      ≤ ∫ p in R, r * (1 + 2 * |(fderiv ℝ f p).det|) := by
        refine setIntegral_mono_on (hF.integrableOn_compact hRc).norm
          (((continuousOn_const.add (continuousOn_const.mul hdet)).const_mul r).integrableOn_compact
            hRc) hRm fun p hp => ?_
        have h3 := hc p (hR hp)
        have h4 := sq_norm_le_two_mul_det hr.2 h3
        have h5 := le_abs_self (fderiv ℝ f p).det
        rw [smul_eq_mul, norm_sub_rev]
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hr.1)
        nlinarith [sq_nonneg (‖fderiv ℝ f p 1‖ - 1)]
    _ = r * (volume.real R + 2 * ∫ p in R, |(fderiv ℝ f p).det|) := by
        have h6 : Integrable (fun _ => (1 : ℝ)) (volume.restrict R) :=
          continuousOn_const.integrableOn_compact hRc
        rw [integral_const_mul, integral_add h6 ((hdet.integrableOn_compact hRc).const_mul 2),
          integral_const_mul]
        simp
    _ ≤ _ := by
        have := hr.1
        gcongr

/-- **Limits of injective maps that are nearly conformal are holomorphic.** -/
theorem differentiableOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℂ → ℂ}
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ᶠ n in l, ContDiffOn ℝ 1 (f n) U ∧ InjOn (f n) U) {B : ℝ}
    (hB : ∀ᶠ n in l, ∀ z ∈ U, ‖f n z‖ ≤ B) (hc : ∀ r > 0, ∀ᶠ n in l, ∀ z ∈ U,
      ‖fderiv ℝ (f n) z I - I * fderiv ℝ (f n) z 1‖ ≤ r * ‖fderiv ℝ (f n) z 1‖)
    (hlim : TendstoLocallyUniformlyOn f g l U) : DifferentiableOn ℂ g U := by
  have hg : ContinuousOn g U := hlim.continuousOn (hf.mono fun n hn => hn.1.continuousOn).frequently
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hR => ?_, hg⟩
  have hRc : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hRc).1 (hlim.mono hR)
  rw [← add_eq_zero_iff_eq_neg, ← norm_le_zero_iff]
  set D := |w.re - z.re| + |w.im - z.im|
  set A := volume.real (Rectangle z w) + 2 * volume.real (closedBall (0 : ℂ) B)
  refine ge_of_tendsto (f := fun r : ℝ => r * (A + 2 * D)) (x := 𝓝[>] 0) ?_ ?_
  · have h0 : Tendsto (fun r : ℝ => r * (A + 2 * D)) (𝓝 0) (𝓝 (0 * (A + 2 * D))) :=
      tendsto_id.mul_const _
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  obtain ⟨n, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    (hf.and (hB.and ((hc r hr.1).and (Metric.tendstoUniformlyOn_iff.1 hu r hr.1)))).exists
  have h6 := norm_wedgeIntegral_add_le hU h1 h2 h3 ⟨hr.1.le, hr.2.le⟩ h4 hR
  have h7 : ‖(wedgeIntegral z w g + wedgeIntegral w z g) -
      (wedgeIntegral z w (f n) + wedgeIntegral w z (f n))‖ ≤ r * (2 * D) := by
    have key {a b : ℝ} {c : ℝ → ℂ} (hc : Continuous c) (hcR : MapsTo c [[a, b]] (Rectangle z w)) :
        ‖(∫ x in a..b, g (c x)) - ∫ x in a..b, f n (c x)‖ ≤ r * |b - a| := by
      rw [← intervalIntegral.integral_sub (f := fun x => g (c x)) (g := fun x => f n (c x))
        ((hg.mono hR).comp hc.continuousOn hcR).intervalIntegrable
        ((h1.continuousOn.mono hR).comp hc.continuousOn hcR).intervalIntegrable]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [← dist_eq_norm]
      exact (h5 _ (hcR (uIoc_subset_uIcc hx))).le
    have k1 := key (a := z.re) (b := w.re) (c := fun x => x + z.im * I) (by fun_prop) fun x hx =>
      ⟨by simpa using hx, by simp⟩
    have k2 := key (a := z.re) (b := w.re) (c := fun x => x + w.im * I) (by fun_prop) fun x hx =>
      ⟨by simpa using hx, by simp⟩
    have k3 := key (a := z.im) (b := w.im) (c := fun y => w.re + y * I) (by fun_prop) fun x hx =>
      ⟨by simp, by simpa using hx⟩
    have k4 := key (a := z.im) (b := w.im) (c := fun y => z.re + y * I) (by fun_prop) fun x hx =>
      ⟨by simp, by simpa using hx⟩
    rw [wedgeIntegral_add_wedgeIntegral_eq, wedgeIntegral_add_wedgeIntegral_eq]
    have hsub (a b c d a' b' c' d' : ℂ) : a - b + I • c - I • d - (a' - b' + I • c' - I • d') =
        (a - a') - (b - b') + I * (c - c') - I * (d - d') := by
      simp only [smul_eq_mul]
      ring
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
    rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
    linarith
  have h8 := norm_le_norm_add_norm_sub' (wedgeIntegral z w g + wedgeIntegral w z g)
    (wedgeIntegral z w (f n) + wedgeIntegral w z (f n))
  linarith

end BareCurves
