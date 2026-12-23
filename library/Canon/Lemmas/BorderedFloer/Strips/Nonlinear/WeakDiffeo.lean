/-
Weak derivatives under a diffeomorphism of open subsets of the plane.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TRI.Substitution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weak derivatives under a change of variables in the plane

Let `F` be a diffeomorphism of an open set `U` of the plane onto `U'` that preserves the
orientation.  If `gs` and `gt` are the weak partial derivatives of `f` on `U'`, then `f ∘ F` has the
weak derivative `(dF e)₁ gs ∘ F + (dF e)₂ gt ∘ F` along `e`.  The field that the Jacobian produces
out of `e` has no divergence because second derivatives are symmetric.  Composition with `F` also
keeps maps that are locally in `L^p` and properties that hold almost everywhere.

## Main results

* `BorderedFloer.Strips.hasWeakPartial_comp_diffeo`: the chain rule.
* `BorderedFloer.Strips.memLp_comp_diffeo`: local integrability.
* `BorderedFloer.Strips.ae_comp_diffeo`: properties almost everywhere.
-/

open MeasureTheory Set Filter Topology FloerAnalysis
open scoped ContDiff ENNReal

noncomputable section

namespace BorderedFloer.Strips

/-- The determinant of a linear map of the plane. -/
theorem det_plane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- Cramer's rule for a linear map of the plane. -/
theorem det_mul_eq_of_apply_eq (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) {a e : ℝ × ℝ} (h : L a = e) :
    L.det * a.1 = e.1 * (L (0, 1)).2 - e.2 * (L (0, 1)).1 ∧
      L.det * a.2 = e.2 * (L (1, 0)).1 - e.1 * (L (1, 0)).2 := by
  have hL : L a = a.1 • L (1, 0) + a.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  subst h
  rw [det_plane, hL]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

/-- A function smooth on an open set and zero there off a compact subset is, extended by zero, a
test function. -/
private theorem exists_test_extension {O K : Set (ℝ × ℝ)} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {k : ℝ × ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k O) (hk0 : ∀ q ∈ O, q ∉ K → k q = 0) :
    ContDiff ℝ ∞ (O.indicator k) ∧ HasCompactSupport (O.indicator k) ∧
      tsupport (O.indicator k) ⊆ O := by
  have h0 : ∀ q ∉ K, O.indicator k q = 0 := fun q hq => by
    by_cases hqO : q ∈ O
    · rw [indicator_of_mem hqO, hk0 q hqO hq]
    · exact indicator_of_notMem hqO _
  have hsupp : tsupport (O.indicator k) ⊆ K :=
    closure_minimal (fun q hq => by_contra fun hqK => hq (h0 q hqK)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hKO⟩
  by_cases hq : q ∈ O
  · exact ((hk q hq).contDiffAt (hO.mem_nhds hq)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hO.mem_nhds hq) fun r hr => indicator_of_mem hr k)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hqK => hq (hKO hqK)) h0)

variable {F G : ℝ × ℝ → ℝ × ℝ} {U U' : Set (ℝ × ℝ)}

/-- The derivatives of a map and of its inverse are inverse. -/
theorem fderiv_comp_inverse (hU : IsOpen U) (hU' : IsOpen U') (hF : ContDiffOn ℝ ∞ F U)
    (hG : ContDiffOn ℝ ∞ G U') (hGU : MapsTo G U' U) (hFG : LeftInvOn F G U') {q : ℝ × ℝ}
    (hq : q ∈ U') (e : ℝ × ℝ) : fderiv ℝ F (G q) (fderiv ℝ G q e) = e := by
  have h1 := ((hF.contDiffAt (hU.mem_nhds (hGU hq))).differentiableAt (by simp)).hasFDerivAt.comp q
    ((hG.contDiffAt (hU'.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (fun x => F (G x)) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [(eventuallyEq_of_mem (hU'.mem_nhds hq) fun r hr => hFG hr :
      (fun x => F (G x)) =ᶠ[𝓝 q] id).fderiv_eq, fderiv_id]
  have h3 : fderiv ℝ (fun x => F (G x)) q e = fderiv ℝ F (G q) (fderiv ℝ G q e) := by
    rw [show fderiv ℝ (fun x => F (G x)) q = _ from h1.fderiv]
    rfl
  rw [← h3, h2]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Chain rule for weak derivatives.** -/
theorem hasWeakPartial_comp_diffeo [CompleteSpace V] (hU : IsOpen U) (hU' : IsOpen U')
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U') (hFU : MapsTo F U U')
    (hGU : MapsTo G U' U) (hGF : LeftInvOn G F U) (hFG : LeftInvOn F G U')
    (hpos : ∀ q ∈ U', 0 < (fderiv ℝ G q).det) {f gs gt : ℝ × ℝ → V}
    (hs : HasWeakPartial U' (1, 0) f gs) (ht : HasWeakPartial U' (0, 1) f gt) (e : ℝ × ℝ) :
    HasWeakPartial U e (fun z => f (F z))
      fun z => (fderiv ℝ F z e).1 • gs (F z) + (fderiv ℝ F z e).2 • gt (F z) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  intro w hw hwc hwU
  rw [hU.interior_eq] at hwU
  set dG := fderiv ℝ G
  have hdG : ContDiffOn ℝ ∞ dG U' := hG.fderiv_of_isOpen hU' (m := ∞) (by simp)
  have hdG' : ∀ q ∈ U', HasFDerivAt G (dG q) q := fun q hq =>
    ((hG.contDiffAt (hU'.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  set A : ℝ × ℝ → ℝ := fun q => e.1 * (dG q (0, 1)).2 - e.2 * (dG q (0, 1)).1
  set B : ℝ × ℝ → ℝ := fun q => e.2 * (dG q (1, 0)).1 - e.1 * (dG q (1, 0)).2
  have hA : ContDiffOn ℝ ∞ A U' :=
    (contDiffOn_const.mul (hdG.clm_apply contDiffOn_const).snd).sub
      (contDiffOn_const.mul (hdG.clm_apply contDiffOn_const).fst)
  have hB : ContDiffOn ℝ ∞ B U' :=
    (contDiffOn_const.mul (hdG.clm_apply contDiffOn_const).fst).sub
      (contDiffOn_const.mul (hdG.clm_apply contDiffOn_const).snd)
  set χ : ℝ × ℝ → ℝ := fun q => w (G q)
  have hχ : ContDiffOn ℝ ∞ χ U' := hw.comp_contDiffOn hG
  have hK : IsCompact (F '' tsupport w) :=
    hwc.image_of_continuousOn (hF.continuousOn.mono hwU)
  have hKU : F '' tsupport w ⊆ U' := (hFU.mono_left hwU).image_subset
  have hχ0 : ∀ q ∈ U', q ∉ F '' tsupport w → χ q = 0 := fun q hq hqK =>
    image_eq_zero_of_notMem_tsupport (f := w) fun hmem => hqK ⟨G q, hmem, hFG hq⟩
  obtain ⟨hΦ₁, hΦ₁c, hΦ₁U⟩ := exists_test_extension hU' hK hKU (hA.mul hχ)
    fun q hq hqK => by simp [hχ0 q hq hqK]
  obtain ⟨hΦ₂, hΦ₂c, hΦ₂U⟩ := exists_test_extension hU' hK hKU (hB.mul hχ)
    fun q hq hqK => by simp [hχ0 q hq hqK]
  obtain ⟨i₁, j₁, e₁⟩ := hs _ hΦ₁ hΦ₁c (hΦ₁U.trans hU'.interior_eq.ge)
  obtain ⟨i₂, j₂, e₂⟩ := ht _ hΦ₂ hΦ₂c (hΦ₂U.trans hU'.interior_eq.ge)
  have himg : G '' U' = U := hGU.image_subset.antisymm fun z hz => ⟨F z, hFU hz, hGF hz⟩
  have hd : ∀ q ∈ U', HasFDerivWithinAt G (dG q) U' q := fun q hq =>
    (hdG' q hq).hasFDerivWithinAt
  have hint : ∀ H : ℝ × ℝ → V,
      (IntegrableOn H U ↔ IntegrableOn (fun q => |(dG q).det| • H (G q)) U') ∧
        ∫ x in U, H x = ∫ q in U', |(dG q).det| • H (G q) := fun H => ⟨by
      simpa only [himg] using integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume hU'.measurableSet hd hFG.injOn H, by
      simpa only [himg] using integral_image_eq_integral_abs_det_fderiv_smul
        volume hU'.measurableSet hd hFG.injOn H⟩
  have hval : EqOn (fun q => |(dG q).det| • (w (G q) •
      ((fderiv ℝ F (G q) e).1 • gs (F (G q)) + (fderiv ℝ F (G q) e).2 • gt (F (G q)))))
      (fun q => U'.indicator (fun q => A q * χ q) q • gs q +
        U'.indicator (fun q => B q * χ q) q • gt q) U' := fun q hq => by
    have hC := det_mul_eq_of_apply_eq (dG q) (a := fderiv ℝ F (G q) e) (e := e) (by
      have h := fderiv_comp_inverse hU' hU hG hF hFU hGF (hGU hq) e
      rwa [hFG hq] at h)
    simp only [indicator_of_mem hq, hFG hq, abs_of_pos (show 0 < (dG q).det from hpos q hq),
      smul_add, smul_smul, A, B, χ, ← hC.1, ← hC.2]
    congr 1 <;> (congr 1; ring)
  have hdiv : EqOn (fun q => |(dG q).det| • (fderiv ℝ w (G q) e • f (F (G q))))
      (fun q => fderiv ℝ (U'.indicator fun q => A q * χ q) q (1, 0) • f q +
        fderiv ℝ (U'.indicator fun q => B q * χ q) q (0, 1) • f q) U' := fun q hq => by
    have hev : ∀ k : ℝ × ℝ → ℝ, U'.indicator k =ᶠ[𝓝 q] k := fun k =>
      eventuallyEq_of_mem (hU'.mem_nhds hq) fun r hr => indicator_of_mem hr k
    have hD : HasFDerivAt dG (fderiv ℝ dG q) q :=
      ((hdG.contDiffAt (hU'.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hDv : ∀ v, HasFDerivAt (fun r => dG r v)
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).comp (fderiv ℝ dG q)) q := fun v =>
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).hasFDerivAt.comp q hD
    have hAd : HasFDerivAt A _ q := ((hDv (0, 1)).snd.const_mul e.1).sub
      ((hDv (0, 1)).fst.const_mul e.2)
    have hBd : HasFDerivAt B _ q := ((hDv (1, 0)).fst.const_mul e.2).sub
      ((hDv (1, 0)).snd.const_mul e.1)
    have hχd : HasFDerivAt χ ((fderiv ℝ w (G q)).comp (dG q)) q :=
      ((hw.differentiable (by simp)).differentiableAt.hasFDerivAt).comp q (hdG' q hq)
    have hsym : fderiv ℝ dG q (1, 0) (0, 1) = fderiv ℝ dG q (0, 1) (1, 0) :=
      (hG.contDiffAt (hU'.mem_nhds hq)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) (1, 0) (0, 1)
    have hlin : ∀ L : ℝ × ℝ →L[ℝ] ℝ, ∀ v : ℝ × ℝ, L v = v.1 * L (1, 0) + v.2 * L (0, 1) :=
      fun L v => by
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
        simp
    simp only [(hev _).fderiv_eq, hFG hq, abs_of_pos (show 0 < (dG q).det from hpos q hq),
      (hAd.fun_mul hχd).fderiv, (hBd.fun_mul hχd).fderiv, ← add_smul, smul_smul]
    congr 1
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      sub_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, hsym, A, B]
    rw [det_plane, hlin _ (dG q (1, 0)), hlin _ (dG q (0, 1)), hlin _ e]
    ring
  refine ⟨(hint _).1.2 (((i₁.add i₂)).congr_fun hval.symm hU'.measurableSet),
    (hint _).1.2 ((j₁.add j₂).congr_fun hdiv.symm hU'.measurableSet), ?_⟩
  rw [(hint _).2, (hint _).2, setIntegral_congr_fun hU'.measurableSet hval,
    setIntegral_congr_fun hU'.measurableSet hdiv, integral_add i₁ i₂, integral_add j₁ j₂, e₁, e₂,
    neg_add]

omit [NormedSpace ℝ V] in
/-- Composition with a diffeomorphism keeps maps that are locally in `L^p`. -/
theorem memLp_comp_diffeo {p : ℝ≥0∞} (hU : IsOpen U) (hU' : IsOpen U')
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U') (hFU : MapsTo F U U')
    (hGF : LeftInvOn G F U) {g : ℝ × ℝ → V}
    (hg : ∀ K ⊆ U', IsCompact K → MemLp g p (volume.restrict K)) {K : Set (ℝ × ℝ)} (hKU : K ⊆ U)
    (hK : IsCompact K) : MemLp (fun z => g (F z)) p (volume.restrict K) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ z ∈ K, HasFDerivWithinAt F (fderiv ℝ F z) K z := fun z hz =>
    ((hF.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hne : ∀ z ∈ U, (fderiv ℝ F z).det ≠ 0 := fun z hz h0 => by
    have hinv : Function.LeftInverse (fderiv ℝ G (F z)) (fderiv ℝ F z) := fun e =>
      fderiv_comp_inverse hU' hU hG hF hFU hGF hz e
    exact LinearMap.bot_lt_ker_of_det_eq_zero h0 |>.ne' (LinearMap.ker_eq_bot.2 hinv.injective)
  obtain rfl | hne' := K.eq_empty_or_nonempty
  · simp
  have hcont : ContinuousOn (fun z => |(fderiv ℝ F z).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)).abs
  obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hne' hcont
  have hδ := abs_pos.2 (hne z₁ (hKU hz₁))
  have hKU' : F '' K ⊆ U' := (hFU.mono_left hKU).image_subset
  have hle := map_restrict_le_smul_of_le_det (μ := volume) hK.measurableSet hd
    (hGF.injOn.mono hKU) (mapsTo_image F K) hδ fun z hz => hmin hz
  exact (((hg _ hKU' (hK.image_of_continuousOn (hF.continuousOn.mono hKU))).smul_measure
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne')).mono_measure hle).comp_of_map
      ((hF.continuousOn.mono hKU).aemeasurable hK.measurableSet)

/-- A diffeomorphism pulls null sets back to null sets. -/
theorem ae_comp_diffeo (hU : IsOpen U) (hU' : IsOpen U') (hG : ContDiffOn ℝ ∞ G U')
    (hFU : MapsTo F U U') (hGF : LeftInvOn G F U) {P : ℝ × ℝ → Prop}
    (hP : ∀ᵐ q ∂volume.restrict U', P q) : ∀ᵐ z ∂volume.restrict U, P (F z) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [ae_restrict_iff' hU'.measurableSet] at hP
  rw [ae_restrict_iff' hU.measurableSet]
  have h0 : volume (G '' {q | q ∈ U' ∧ ¬P q}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hG.differentiableOn (by simp)).mono fun q hq => hq.1)
      (by rw [← hP]; congr 1; ext q; simp)
  refine measure_mono_null (fun z hz => ?_) h0
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hz
  exact ⟨F z, ⟨hFU hz.1, hz.2⟩, hGF hz.1⟩

end BorderedFloer.Strips
