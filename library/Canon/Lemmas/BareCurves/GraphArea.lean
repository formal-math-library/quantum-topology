/-
The area of the graphs of a tame map over the logarithm of a conformal coordinate.
-/
import Canon.Lemmas.BareCurves.AreaMeasure
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.ImageSlices
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The area of graphs over an annulus

Let `q` be a conformal coordinate on a part of the domain of a tame map `u`, with values in an
annulus.  For a linear function `l` the image of `(log |q|, l (w ∘ u))` in the plane has an area of
at most a mean of the area of `u` and the conformal area of the annulus, with any weights.

## Main results

* `BareCurves.IsHalf.mdifferentiableAt_inverse`: conformal coordinates on a half of a surface.
* `BareCurves.lintegral_annulus`: the conformal area of an annulus.
* `BareCurves.IsTameMap.volume_image_le`: the area of the image.
-/

open Filter Manifold MeasureTheory Module Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open StableMappingClass.Moduli (ring)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The inverse of a holomorphic embedding, on a half of the surface: its derivative is complex
linear. -/
theorem IsHalf.mdifferentiableAt_inverse {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [RiemannSurface D] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {τ : D → D} {ι : S → D} (hι : IsHalf τ ι) {φ : ℂ → D} {U : Set ℂ} (hU : IsOpen U)
    (hi : InjOn φ U) (hφ : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) {q : S → ℂ}
    (hq : ∀ s, ι s ∈ φ '' U → q s ∈ U ∧ φ (q s) = ι s) {s : S} (hs : ι s ∈ φ '' U) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q s ∧
      partialDeriv q 0 s = Complex.I * partialDeriv q 1 s := by
  obtain ⟨hsU, hsφ⟩ := hq s hs
  have hd := StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hU
    (fun z hz => (hφ z hz).mdifferentiableWithinAt) hi hsU
  have h1 := (hd.localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hsφ] at h1
  set M : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) hd.localInverse (ι s)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hd.localInverse (ι s) (M.restrictScalars ℝ) :=
    ⟨h1.1, h1.2.restrictScalars ℝ⟩
  have h3 := h2.comp s ((hι.contMDiff s).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : q =ᶠ[𝓝 s] hd.localInverse ∘ ι := by
    have h5 := hι.contMDiff.continuous.continuousAt (x := s)
    have h6 : ContinuousAt (fun t => hd.localInverse (ι t)) s := h3.1
    have h7 : hd.localInverse (ι s) ∈ U := by
      rwa [← hsφ, hd.localInverse_left_inv hd.localInverse_mem_target]
    filter_upwards [h5.eventually (hsφ ▸ hd.localInverse_eventuallyEq_right),
      h6.preimage_mem_nhds (hU.mem_nhds h7)] with t ht htU
    obtain ⟨h8, h9⟩ := hq t ⟨_, htU, ht⟩
    exact hi h8 htU (h9.trans ht.symm)
  have h5 := h3.congr_of_eventuallyEq h4
  refine ⟨h5.mdifferentiableAt, ?_⟩
  rw [partialDeriv, partialDeriv, h5.mfderiv]
  exact (congrArg M (hι.mfderiv_eq s)).trans (M.map_smul Complex.I _)

/-- The coordinates of a complex function and its Jacobian, when it is conformal. -/
theorem mdifferentiableAt_reIm {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {q : S → ℂ} {s : S}
    (hq : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q s)
    (hqI : partialDeriv q 0 s = Complex.I * partialDeriv q 1 s) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun s => WithLp.toLp 2 ![(q s).re, (q s).im]) s ∧
      |(mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun s => WithLp.toLp 2 ![(q s).re, (q s).im]) s :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det| =
            ‖partialDeriv q 1 s‖ ^ 2 := by
  have h1 := Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp s hq.hasMFDerivAt
  have h2 := Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp s hq.hasMFDerivAt
  obtain ⟨h3, h4⟩ := mdifferentiableAt_toLp h1.mdifferentiableAt h2.mdifferentiableAt
  refine ⟨h3, (congrArg abs h4).trans ?_⟩
  have h5 : ∀ j, partialDeriv (Complex.reCLM ∘ q) j s = (partialDeriv q j s).re := fun j =>
    DFunLike.congr_fun h1.mfderiv _
  have h6 : ∀ j, partialDeriv (Complex.imCLM ∘ q) j s = (partialDeriv q j s).im := fun j =>
    DFunLike.congr_fun h2.mfderiv _
  rw [h5, h5, h6, h6, hqI, Complex.sq_norm, Complex.normSq_apply, ← abs_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [abs_of_nonneg] <;>
    nlinarith [sq_nonneg (partialDeriv q 1 s).re, sq_nonneg (partialDeriv q 1 s).im]

/-- The conformal area of an annulus. -/
theorem lintegral_annulus {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] (hP : finrank ℝ P = 2) (μ : Measure P) [μ.IsAddHaarMeasure]
    {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∫⁻ x in {x : P | r < ‖x‖ ∧ ‖x‖ < R}, ENNReal.ofReal (‖x‖⁻¹ ^ 2) ∂μ =
      ENNReal.ofReal (2 * μ.real (Metric.ball 0 1) * Real.log (R / r)) := by
  have : Nontrivial P := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : FiniteDimensional ℝ P := .of_finrank_pos (by omega)
  let f : ℝ → ℝ := (Ioo r R).indicator fun y => y⁻¹ ^ 2
  have hf : ∀ x : P, ENNReal.ofReal (f ‖x‖) =
      {x : P | r < ‖x‖ ∧ ‖x‖ < R}.indicator (fun x => ENNReal.ofReal (‖x‖⁻¹ ^ 2)) x := fun x => by
    by_cases hx : r < ‖x‖ ∧ ‖x‖ < R
    · rw [indicator_of_mem (s := {x : P | r < ‖x‖ ∧ ‖x‖ < R}) hx]
      exact congrArg _ (indicator_of_mem (s := Ioo r R) hx _)
    · rw [indicator_of_notMem (s := {x : P | r < ‖x‖ ∧ ‖x‖ < R}) hx]
      exact (congrArg _ (indicator_of_notMem (s := Ioo r R) hx _)).trans ENNReal.ofReal_zero
  have hm : MeasurableSet {x : P | r < ‖x‖ ∧ ‖x‖ < R} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have h1 : ∀ y ∈ Ioi (0 : ℝ), y ^ (finrank ℝ P - 1) • f y = (Ioo r R).indicator (fun y => y⁻¹) y :=
    fun y hy => by
      by_cases hyr : y ∈ Ioo r R
      · simp only [f, indicator_of_mem hyr, hP, smul_eq_mul]
        have : y ≠ 0 := (mem_Ioi.1 hy).ne'
        norm_num
        field_simp
      · simp only [f, indicator_of_notMem hyr, smul_zero]
  have h2 : Ioi (0 : ℝ) ∩ Ioo r R = Ioo r R := inter_eq_right.2 fun y hy => hr.trans hy.1
  have h3 : Integrable (fun x : P => f ‖x‖) μ := by
    rw [integrable_fun_norm_addHaar, integrableOn_congr_fun h1 measurableSet_Ioi, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioo, IntegrableOn, Measure.restrict_restrict
        measurableSet_Ioo, inter_comm, h2]
    exact ((continuousOn_inv₀.mono fun y hy => (hr.trans_le hy.1).ne').integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← lintegral_indicator hm, ← lintegral_congr hf, ← ofReal_integral_eq_lintegral_ofReal h3
    (.of_forall fun x => indicator_nonneg (fun _ _ => by positivity) _), integral_fun_norm_addHaar,
    setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ioo, h2,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_inv_of_pos hr (hr.trans hR), hP]
  simp [mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {C : ℝ}

/-- The Jacobian of the logarithm of a conformal coordinate `q` and a linear function of a tame map
is at most the sum of the two areas, with weights. -/
theorem IsTameMap.exists_abs_sub_le (h : IsTameMap σ u w C) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (l : V →L[ℝ] ℝ) {q : u.carrier → ℂ} {s : u.carrier}
    (hq : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q s)
    (hqI : partialDeriv q 0 s = Complex.I * partialDeriv q 1 s) (hs : q s ≠ 0) {t : ℝ}
    (ht : 0 < t) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun s => Real.log ‖q s‖) s ∧
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun s => l (w (u.toFun s))) s ∧
      |partialDeriv (fun s => Real.log ‖q s‖) 0 s * partialDeriv (fun s => l (w (u.toFun s))) 1 s -
        partialDeriv (fun s => Real.log ‖q s‖) 1 s *
          partialDeriv (fun s => l (w (u.toFun s))) 0 s| ≤
      t⁻¹ * (‖partialDeriv q 1 s‖ / ‖q s‖) ^ 2 + t * (‖l‖ ^ 2 * C * areaDensity σ u s) := by
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ (w ∘ u.toFun) := hw.comp h.contMDiff
  have h1 : HasFDerivAt (fun z : ℂ => Real.log ‖z‖) ((‖q s‖)⁻¹ • fderiv ℝ norm (q s)) (q s) :=
    ((contDiffAt_norm ℝ hs (n := 1)).differentiableAt (by simp)).hasFDerivAt.log
      (norm_ne_zero_iff.2 hs)
  have ha := h1.hasMFDerivAt.comp s hq.hasMFDerivAt
  have hb := l.hasFDerivAt.hasMFDerivAt.comp s ((hf s).mdifferentiableAt (by simp)).hasMFDerivAt
  have ha' (j) : |partialDeriv (fun s => Real.log ‖q s‖) j s| ≤
      ‖partialDeriv q 1 s‖ / ‖q s‖ := by
    have h2 : partialDeriv (fun s => Real.log ‖q s‖) j s =
      (‖q s‖)⁻¹ * fderiv ℝ norm (q s) (partialDeriv q j s) := DFunLike.congr_fun ha.mfderiv _
    have h3 : ‖partialDeriv q j s‖ = ‖partialDeriv q 1 s‖ := by
      fin_cases j
      · simpa using congrArg norm hqI
      · rfl
    rw [h2, abs_mul, abs_inv, abs_norm, div_eq_inv_mul, ← h3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine ((fderiv ℝ norm (q s)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact norm_fderiv_le_of_lipschitz (C := 1) ℝ lipschitzWith_one_norm
  have hb' (j) : |partialDeriv (fun s => l (w (u.toFun s))) j s| ≤
      ‖l‖ * ‖partialDeriv (w ∘ u.toFun) j s‖ := by
    have h2 : partialDeriv (fun s => l (w (u.toFun s))) j s = l (partialDeriv (w ∘ u.toFun) j s) :=
      DFunLike.congr_fun hb.mfderiv _
    exact h2 ▸ l.le_opNorm _
  refine ⟨ha.mdifferentiableAt, hb.mdifferentiableAt, (abs_sub _ _).trans ?_⟩
  rw [abs_mul, abs_mul]
  set x := ‖partialDeriv q 1 s‖ / ‖q s‖
  have hx : 0 ≤ x := by positivity
  have h2 := mul_le_mul (ha' 0) (hb' 1) (abs_nonneg _) hx
  have h3 := mul_le_mul (ha' 1) (hb' 0) (abs_nonneg _) hx
  have h4 := mul_le_mul_of_nonneg_left (h.sq_norm_le s) (by positivity : 0 ≤ t * ‖l‖ ^ 2)
  set y₀ := ‖partialDeriv (w ∘ u.toFun) 0 s‖
  set y₁ := ‖partialDeriv (w ∘ u.toFun) 1 s‖
  have h5 : x * (‖l‖ * (y₀ + y₁)) ≤ t⁻¹ * x ^ 2 + t * (‖l‖ * (y₀ + y₁)) ^ 2 / 4 := by
    have h6 : 0 ≤ t⁻¹ * (x - t * (‖l‖ * (y₀ + y₁)) / 2) ^ 2 := by positivity
    have h7 : t⁻¹ * (x - t * (‖l‖ * (y₀ + y₁)) / 2) ^ 2 =
        t⁻¹ * x ^ 2 + t * (‖l‖ * (y₀ + y₁)) ^ 2 / 4 - x * (‖l‖ * (y₀ + y₁)) := by
      field_simp
      ring
    linarith
  nlinarith [mul_nonneg (mul_nonneg ht.le (sq_nonneg ‖l‖)) (sq_nonneg (y₀ - y₁)),
    mul_nonneg (mul_nonneg ht.le (sq_nonneg ‖l‖)) (add_nonneg (sq_nonneg y₀) (sq_nonneg y₁))]

/-- The bound for the area of the image, for small parts of the domain. -/
theorem IsTameMap.exists_nhds_addHaar_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) (l : V →L[ℝ] ℝ) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) {q : u.carrier → ℂ} {O : Set u.carrier}
    (hi : InjOn q O) (h0 : ∀ s ∈ O, q s ≠ 0)
    (hq : ∀ s ∈ O, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q s ∧
      partialDeriv q 0 s = Complex.I * partialDeriv q 1 s) {t : ℝ} (ht : 0 < t)
    (p : u.carrier) : ∃ N ∈ 𝓝 p, ∀ A ⊆ N, MeasurableSet A → A ⊆ O →
      MeasurableSet ((fun s => WithLp.toLp 2 ![(q s).re, (q s).im]) '' A) ∧
      planeBasis.addHaar ((fun s => WithLp.toLp 2 ![Real.log ‖q s‖, l (w (u.toFun s))]) '' A) ≤
        ENNReal.ofReal (t * (‖l‖ ^ 2 * C)) * μ A + ENNReal.ofReal t⁻¹ *
          ∫⁻ x in (fun s => WithLp.toLp 2 ![(q s).re, (q s).im]) '' A,
            ENNReal.ofReal (‖x‖⁻¹ ^ 2) ∂planeBasis.addHaar := by
  obtain ⟨N, hN, hNp, hNμ⟩ := h.exists_nhds_measure_eq hμ p
  refine ⟨N, hN, fun A hAN hA hAO => ?_⟩
  set φ := extChartAt (𝓡∂ 2) p
  have hAp : A ⊆ φ.source := hAN.trans hNp
  have hB : MeasurableSet (φ.target ∩ φ.symm ⁻¹' A) := by
    have h5 := (measurableSet_extChartAt_target (𝓡∂ 2) p).subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_extChartAt_symm p)).measurable hA)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h5
  -- the coordinate in the chart
  set g : u.carrier → EuclideanSpace ℝ (Fin 2) := fun s => WithLp.toLp 2 ![(q s).re, (q s).im]
    with hg
  have hgi : InjOn (g ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' A) := fun y hy y' hy' hyy => by
    have h1 := congrFun (congrArg WithLp.ofLp hyy)
    refine φ.symm.injOn hy.1 hy'.1 (hi (hAO hy.2) (hAO hy'.2) (Complex.ext ?_ ?_))
    exacts [h1 0, h1 1]
  have himg : (g ∘ φ.symm) '' (φ.target ∩ φ.symm ⁻¹' A) = g '' A := by
    rw [image_comp, φ.symm_image_target_inter_eq', φ.source_inter_preimage_inv_preimage,
      inter_eq_right.2 hAp]
  have hgd : ∀ y ∈ φ.target ∩ φ.symm ⁻¹' A, HasFDerivWithinAt (g ∘ φ.symm)
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (φ.symm y) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (tangentCoordChange (𝓡∂ 2) p (φ.symm y) (φ.symm y))) (φ.target ∩ φ.symm ⁻¹' A) y :=
    fun y hy => by
      have h1 := StatementNotions.CurveArea.hasFDerivWithinAt_comp_extChartAt_symm (c := p)
        (mdifferentiableAt_reIm (hq _ (hAO hy.2)).1 (hq _ (hAO hy.2)).2).1 (φ.map_target hy.1)
      rw [φ.right_inv hy.1] at h1
      exact h1.mono (inter_subset_left.trans (extChartAt_target_subset_range p))
  refine ⟨himg ▸ measurable_image_of_fderivWithin hB hgd hgi, ?_⟩
  -- the two parts of the bound for the Jacobian
  have hcont : ContinuousOn (fun y => chartJac (𝓡∂ 2) p (φ.symm y) *
      areaDensity σ u (φ.symm y)) φ.target := by
    have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
    have h1 := isContinuousDensity_formDensity (𝓡∂ 2)
      (BorderedRiemannSurface.orientation u.carrier) (h.isSmoothForm.continuousInCharts _) hk
        planeBasis p
    rw [show formDensity (𝓡∂ 2) _ _ hk planeBasis = areaDensity σ u from
      funext fun q => formDensity_planeBasis hk q] at h1
    exact h1.comp (continuousOn_extChartAt_symm p) φ.symm.mapsTo
  have h1 := StatementNotions.CurveArea.measure_image_le_lintegral_chart planeBasis.addHaar
    (f := fun s => WithLp.toLp 2 ![Real.log ‖q s‖, l (w (u.toFun s))]) (A := A)
    (fun s hs => ?_) (D := fun s => t⁻¹ * (‖partialDeriv q 1 s‖ / ‖q s‖) ^ 2 +
      t * (‖l‖ ^ 2 * C * areaDensity σ u s)) (fun s hs => ?_) p hAp hB
  · refine h1.trans ?_
    rw [hNμ A hAN hA, ← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hB hgd hgi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left'
        (((hcont.mono inter_subset_left).aemeasurable hB).ennreal_ofReal.const_mul _)]
    refine (setLIntegral_congr_fun hB fun y hy => ?_).le
    have h2 : |((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (φ.symm y) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (tangentCoordChange (𝓡∂ 2) p (φ.symm y) (φ.symm y))).det| =
            ‖partialDeriv q 1 (φ.symm y)‖ ^ 2 * chartJac (𝓡∂ 2) p (φ.symm y) := by
      rw [← (mdifferentiableAt_reIm (hq _ (hAO hy.2)).1 (hq _ (hAO hy.2)).2).2, chartJac, ← abs_mul]
      exact congrArg abs (LinearMap.det_comp _ _)
    have h3 : ‖(g ∘ φ.symm) y‖ = ‖q (φ.symm y)‖ := by
      simp [hg, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    have h4 : 0 ≤ chartJac (𝓡∂ 2) p (φ.symm y) := abs_nonneg _
    have h5 := h.density_nonneg (φ.symm y)
    rw [h2, h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · obtain ⟨h2, h3, -⟩ := h.exists_abs_sub_le hw l (hq s (hAO hs)).1 (hq s (hAO hs)).2
      (h0 s (hAO hs)) ht
    exact (mdifferentiableAt_toLp h2 h3).1
  · obtain ⟨h2, h3, h4⟩ := h.exists_abs_sub_le hw l (hq s (hAO hs)).1 (hq s (hAO hs)).2
      (h0 s (hAO hs)) ht
    rw [(mdifferentiableAt_toLp h2 h3).2]
    exact h4

/-- **The area of a graph**: the image of the logarithm of a conformal coordinate and a linear
function of a tame map has an area of at most a mean, with any weights, of the area of the map and
the conformal area of the annulus. -/
theorem IsTameMap.volume_image_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) (l : V →L[ℝ] ℝ) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) {q : u.carrier → ℂ} {O : Set u.carrier} (hO : IsOpen O)
    (hi : InjOn q O) {r R : ℝ} (hr : 0 < r) (hR : r < R) (hqr : ∀ s ∈ O, q s ∈ ring r R)
    (hq : ∀ s ∈ O, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q s ∧
      partialDeriv q 0 s = Complex.I * partialDeriv q 1 s) {t : ℝ} (ht : 0 < t) :
    volume ((fun s => (Real.log ‖q s‖, l (w (u.toFun s)))) '' O) ≤
      ENNReal.ofReal (t * (‖l‖ ^ 2 * C)) * μ O + ENNReal.ofReal t⁻¹ *
        ENNReal.ofReal (2 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r)) := by
  have h0 : ∀ s ∈ O, q s ≠ 0 := fun s hs => norm_pos_iff.1 (hr.trans (hqr s hs).1)
  set g : u.carrier → EuclideanSpace ℝ (Fin 2) := fun s => WithLp.toLp 2 ![(q s).re, (q s).im]
  have hg : InjOn g O := fun s hs s' hs' hss => by
    have h1 := congrFun (congrArg WithLp.ofLp hss)
    exact hi hs hs' (Complex.ext (h1 0) (h1 1))
  -- the bound holds for small parts, so for all parts
  let P (T : Set u.carrier) : Prop := ∃ T', T ⊆ T' ∧ MeasurableSet T' ∧ ∀ A ⊆ T', MeasurableSet A →
    A ⊆ O → MeasurableSet (g '' A) ∧
      planeBasis.addHaar ((fun s => WithLp.toLp 2 ![Real.log ‖q s‖, l (w (u.toFun s))]) '' A) ≤
        ENNReal.ofReal (t * (‖l‖ ^ 2 * C)) * μ A + ENNReal.ofReal t⁻¹ *
          ∫⁻ x in g '' A, ENNReal.ofReal (‖x‖⁻¹ ^ 2) ∂planeBasis.addHaar
  have hP : P univ := by
    refine isCompact_univ.induction_on
      ⟨∅, Subset.rfl, MeasurableSet.empty, fun A hA _ _ => by simp [subset_empty_iff.1 hA]⟩
      (fun S T hST ⟨T', hT, h⟩ => ⟨T', hST.trans hT, h⟩) ?_ fun p _ => ?_
    · rintro S T ⟨S', hS, hSm, h1⟩ ⟨T', hT, hTm, h2⟩
      refine ⟨S' ∪ T', union_subset_union hS hT, hSm.union hTm, fun A hA hAm hAO => ?_⟩
      obtain ⟨h3, h4⟩ := h1 (A ∩ S') inter_subset_right (hAm.inter hSm)
        (inter_subset_left.trans hAO)
      obtain ⟨h5, h6⟩ := h2 (A \ S') (fun s hs => (hA hs.1).resolve_left hs.2) (hAm.diff hSm)
        (sdiff_subset.trans hAO)
      have h7 : Disjoint (g '' (A ∩ S')) (g '' (A \ S')) :=
        disjoint_sdiff_inter.symm.image hg (inter_subset_left.trans hAO) (sdiff_subset.trans hAO)
      rw [← inter_union_sdiff A S', image_union, image_union]
      refine ⟨h3.union h5, (measure_union_le _ _).trans ((add_le_add h4 h6).trans_eq ?_)⟩
      rw [measure_union disjoint_sdiff_inter.symm (hAm.diff hSm), lintegral_union h5 h7, mul_add,
        mul_add]
      ring
    · obtain ⟨N, hN, h1⟩ := h.exists_nhds_addHaar_le hw hC l hμ hi h0 hq ht p
      exact ⟨interior N, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hN), interior N,
        Subset.rfl, isOpen_interior.measurableSet, fun A hA => h1 A (hA.trans interior_subset)⟩
  obtain ⟨T, hT, hTm, h1⟩ := hP
  rw [volume_image_eq_addHaar]
  refine (h1 O ((subset_univ O).trans hT) hO.measurableSet Subset.rfl).2.trans ?_
  gcongr
  rw [← lintegral_annulus finrank_euclideanSpace_fin _ hr hR]
  refine lintegral_mono_set (image_subset_iff.2 fun s hs => ?_)
  have h2 : ‖g s‖ = ‖q s‖ := by
    simp [g, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  show r < ‖g s‖ ∧ ‖g s‖ < R
  exact h2 ▸ hqr s hs

end BareCurves
