/-
The area form of a Hermitian metric on a Riemann surface and the area formula for maps of plane
domains into the surface.
-/
import Canon.Lemmas.FloerAnalysis.EN.AreaFormula
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Pulling back the area form of a surface

For a Hermitian metric `g` on a Riemann surface with Kähler form `η v w = g (i v) w`, the pullback
of `η` by a map `f` of the plane is the density `η (f_x, f_y)`, which in a chart of the surface is
the area density of the chart times the Jacobian.  The area formula then computes its positive
and its negative part by counting preimages, chart by chart.

## Main results

* `FloerAnalysis.areaJacobian_eq_chartArea_mul`: the pullback in a chart.
* `FloerAnalysis.lintegral_areaJacobian_eq`: the area formula for one piece in one chart.
* `FloerAnalysis.exists_area_partition`: a closed surface is cut into finitely many pieces of
  finite area, each inside a chart.
-/

noncomputable section

open MeasureTheory Set Function Complex
open scoped ENNReal NNReal Topology Manifold ContDiff ComplexConjugate
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace FloerAnalysis

/-- A symmetric form invariant under multiplication by `i` is a multiple of the Euclidean one. -/
theorem eq_mul_re_of_invariant (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hI : ∀ v w, B (I * v) (I * w) = B v w) (v w : ℂ) :
    B v w = B 1 1 * (conj v * w).re := by
  have hII : B I I = B 1 1 := by simpa using hI 1 1
  have h1I : B 1 I = 0 := by
    have h := hI 1 I
    simp only [mul_one, I_mul_I, map_neg] at h
    linarith [hsymm 1 I]
  have h : ∀ x : ℂ, x = x.re • (1 : ℂ) + x.im • I := fun x => by
    simp
  conv_lhs => rw [h v, h w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hsymm I 1, h1I, hII, Complex.mul_re, conj_re, conj_im]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-- Multiplication by `i` is an isometry of the metric `g`. -/
def IsInvariantI : Prop :=
  ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w

/-- The metric at a point, on the tangent space identified with the plane by the chart there. -/
def metricAt (p : S) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner p

/-- The derivative of a map of the plane into a surface, in the chart at the image. -/
def derivAt (f : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z

/-- The density `η (f_x, f_y)` of the pullback by `f` of the form `η v w = g (i v) w`. -/
def areaJacobian (f : ℂ → S) (z : ℂ) : ℝ :=
  metricAt g (f z) (I * derivAt f z 1) (derivAt f z I)

/-- The area density of the metric in the chart at `c`. -/
def chartArea (c : S) (y : ℂ) : ℝ :=
  chartMetric g.inner (chartAt ℂ c) y 1 1

variable {g}

/-- The squared length of the tangent vector `1` is positive. -/
theorem inner_one_pos (p : S) : 0 < metricAt g p 1 1 :=
  g.pos p (1 : ℂ) (one_ne_zero (α := ℂ))

/-- The form `η` in terms of the squared length of `1`. -/
theorem inner_I_mul_eq (hg : IsInvariantI g) (p : S) (v w : ℂ) :
    metricAt g p (I * v) w = metricAt g p 1 1 * (conj v * w).im := by
  refine (eq_mul_re_of_invariant (metricAt g p) (g.symm p) (hg p)
    (I * v) w).trans ?_
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The squared length of any tangent vector in terms of that of `1`. -/
theorem inner_self_eq (hg : IsInvariantI g) (p : S) (v : ℂ) :
    metricAt g p v v = metricAt g p 1 1 * normSq v := by
  refine (eq_mul_re_of_invariant (metricAt g p) (g.symm p) (hg p) v v).trans ?_
  congr 1
  simp [Complex.normSq_apply, Complex.mul_re]

/-- The pullback density is the squared length of `1` times the determinant of the derivative. -/
theorem areaJacobian_eq_inner_mul_det (hg : IsInvariantI g) (f : ℂ → S) (z : ℂ) :
    areaJacobian g f z = metricAt g (f z) 1 1 * (derivAt f z).det := by
  rw [det_eq_im_conj_mul]
  exact inner_I_mul_eq hg _ _ _

/-- The pullback density has the sign of the determinant of the derivative. -/
theorem areaJacobian_pos_iff (hg : IsInvariantI g) (σ : ℝ) (f : ℂ → S) (z : ℂ) :
    0 < σ * areaJacobian g f z ↔
      0 < σ * (derivAt f z).det := by
  rw [areaJacobian_eq_inner_mul_det hg, mul_left_comm]
  exact mul_pos_iff_of_pos_left (inner_one_pos _)

/-- The area density of a chart is continuous on its target. -/
theorem continuousOn_chartArea (c : S) :
    ContinuousOn (chartArea g c) (chartAt ℂ c).target :=
  (((Riemannian.contDiffOn_chartMetric g (chart_mem_atlas ℂ c)).continuousOn.clm_apply
    continuousOn_const).clm_apply continuousOn_const : ContinuousOn
      (fun y => chartMetric g.inner (chartAt ℂ c) y 1 1) (chartAt ℂ c).target)

/-- The area density of a chart is positive on its target. -/
theorem chartArea_pos (c : S) {y : ℂ} (hy : y ∈ (chartAt ℂ c).target) : 0 < chartArea g c y :=
  (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas ℂ c)).pos y hy 1 one_ne_zero

/-- The area density of a chart, extended by zero, is measurable. -/
theorem measurable_indicator_chartArea (c : S) :
    Measurable ((chartAt ℂ c).target.indicator fun y => ENNReal.ofReal (chartArea g c y)) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_chartArea c))
    continuousOn_const (chartAt ℂ c).open_target.measurableSet

/-- **The pullback density in a chart.** -/
theorem areaJacobian_eq_chartArea_mul (hg : IsInvariantI g) {f : ℂ → S} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) {c : S} (hc : f z ∈ (chartAt ℂ c).source) :
    areaJacobian g f z = chartArea g c (chartAt ℂ c (f z)) *
      (fderiv ℝ (fun w => chartAt ℂ c (f w)) z).det := by
  set x := f z with hx
  set e := chartAt ℂ x with he
  set φ := chartAt ℂ c with hφ
  obtain ⟨hd, hne⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) c) (mem_chart_source ℂ x) hc
  set τ : ℂ := deriv (φ ∘ e.symm) (e x) with hτ
  have hT : HasFDerivAt (φ ∘ e.symm)
      ((ContinuousLinearMap.mul ℝ ℂ) τ) (e x) := by
    convert! hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext a; simp [hτ, he, hφ, mul_comm]
  -- the derivative of the chart at the point
  have hB : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ) = (ContinuousLinearMap.mul ℝ ℂ) τ := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x :=
      (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hc
    rw [hm.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      Function.id_comp, Function.comp_id, Set.range_id, fderivWithin_univ]
    exact hT.fderiv
  set L : ℂ →L[ℝ] ℂ := derivAt f z with hL
  have hM : HasFDerivAt (fun w => φ (f w)) (((ContinuousLinearMap.mul ℝ ℂ) τ).comp L) z := by
    refine (hT.comp z
      (HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp hf hL)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually
      (e.open_source.mem_nhds (mem_chart_source ℂ x))] with w hw
    exact congrArg φ (e.left_inv hw).symm
  have hρ : chartArea g c (φ x) * normSq τ = metricAt g x 1 1 := by
    have h := Riemannian.chartMetric_apply_mfderiv g (chart_mem_atlas ℂ c) hc
      (τ⁻¹ : ℂ) (τ⁻¹ : ℂ)
    rw [show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) x : ℂ →L[ℝ] ℂ) = _ from hB] at h
    have h1 : (ContinuousLinearMap.mul ℝ ℂ) τ τ⁻¹ = 1 := mul_inv_cancel₀ hne
    have h' : chartMetric g.inner (chartAt ℂ c) (φ x) (1 : ℂ) (1 : ℂ) =
        g.inner x (τ⁻¹ : ℂ) (τ⁻¹ : ℂ) :=
      (congrArg (fun a : ℂ => chartMetric g.inner (chartAt ℂ c) (φ x) a a) h1.symm).trans h
    rw [chartArea, h', show g.inner x (τ⁻¹ : ℂ) (τ⁻¹ : ℂ) = metricAt g x τ⁻¹ τ⁻¹ from rfl,
      inner_self_eq hg, map_inv₀, mul_assoc,
      inv_mul_cancel₀ (normSq_eq_zero.not.2 hne), mul_one]
  rw [areaJacobian_eq_inner_mul_det hg, hM.fderiv, det_eq_im_conj_mul, det_eq_im_conj_mul, ← hρ,
    ← hL]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.mul_im,
    conj_re, conj_im, Complex.mul_re, normSq_apply]
  ring

/-- The expression of a differentiable map in a chart is differentiable. -/
theorem hasFDerivAt_chart_comp {f : ℂ → S} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) {c : S} (hc : f z ∈ (chartAt ℂ c).source) :
    HasFDerivAt (fun w => chartAt ℂ c (f w)) (fderiv ℝ (fun w => chartAt ℂ c (f w)) z) z :=
  (mdifferentiableAt_iff_differentiableAt.1
    (((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hc).comp z hf)).hasFDerivAt

omit [RiemannSurface S] in
/-- The set of the points where the determinant of the chart expression has a given sign is
measurable. -/
theorem measurableSet_det_sign (f : ℂ → S) (c : S) (σ : ℝ) :
    MeasurableSet {z | 0 < σ * (fderiv ℝ (fun w => chartAt ℂ c (f w)) z).det} :=
  measurableSet_lt measurable_const
    (measurable_const.mul (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ (fun w => chartAt ℂ c (f w)))))

/-- **The area formula for one piece in one chart**: the positive, or negative, part of the
pullback of the area form is the count of the preimages of that sign. -/
theorem lintegral_areaJacobian_eq (hg : IsInvariantI g) {f : ℂ → S} {c : S} {s : Set ℂ}
    (hs : MeasurableSet s) (hd : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hmem : ∀ z ∈ s, f z ∈ (chartAt ℂ c).source) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∫⁻ z in s, ENNReal.ofReal (σ * areaJacobian g f z) =
      ∫⁻ y, ({z | z ∈ s ∧ chartAt ℂ c (f z) = y ∧ 0 < σ * areaJacobian g f z}.encard : ℝ≥0∞) *
        (chartAt ℂ c).target.indicator (fun y => ENNReal.ofReal (chartArea g c y)) y := by
  classical
  set h : ℂ → ℂ := fun w => chartAt ℂ c (f w) with hh
  set P : Set ℂ := {z | 0 < σ * (fderiv ℝ h z).det} with hP
  have hP' : MeasurableSet P := measurableSet_det_sign f c σ
  have hdiff : ∀ z ∈ s, HasFDerivWithinAt h (fderiv ℝ h z) (s ∩ P) z := fun z hz =>
    (hasFDerivAt_chart_comp (hd z hz) (hmem z hz)).hasFDerivWithinAt
  have key : ∀ z ∈ s, σ * areaJacobian g f z =
      chartArea g c (h z) * (σ * (fderiv ℝ h z).det) := fun z hz => by
    rw [areaJacobian_eq_chartArea_mul hg (hd z hz) (hmem z hz)]
    ring
  have hpos : ∀ z ∈ s, 0 < chartArea g c (h z) := fun z hz =>
    chartArea_pos c ((chartAt ℂ c).map_source (hmem z hz))
  have hset : ∀ y, {z | z ∈ s ∧ h z = y ∧ 0 < σ * areaJacobian g f z} = (s ∩ P) ∩ h ⁻¹' {y} := by
    intro y
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hP]
    constructor
    · rintro ⟨hz, hy, hp⟩
      rw [key z hz] at hp
      exact ⟨⟨hz, (mul_pos_iff_of_pos_left (hpos z hz)).1 hp⟩, hy⟩
    · rintro ⟨⟨hz, hp⟩, hy⟩
      exact ⟨hz, hy, by rw [key z hz]; exact mul_pos (hpos z hz) hp⟩
  simp_rw [show ∀ z, chartAt ℂ c (f z) = h z from fun z => rfl, hset]
  rw [← lintegral_abs_det_mul_eq_lintegral_encard_mul volume (hs.inter hP')
    (fun z hz => hdiff z hz.1) (measurable_indicator_chartArea c),
    ← lintegral_indicator hs, ← lintegral_indicator (hs.inter hP')]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s
  · by_cases hp : z ∈ P
    · have habs : |(fderiv ℝ h z).det| = σ * (fderiv ℝ h z).det := by
        rcases hσ with rfl | rfl
        · rw [one_mul, abs_of_pos]
          simpa [hP] using hp
        · rw [neg_one_mul, abs_of_neg]
          simpa [hP] using hp
      rw [indicator_of_mem hz, indicator_of_mem (show z ∈ s ∩ P from ⟨hz, hp⟩),
        indicator_of_mem ((chartAt ℂ c).map_source (hmem z hz)), habs, key z hz,
        ← ENNReal.ofReal_mul (le_of_lt (by simpa [hP] using hp)), mul_comm]
    · rw [indicator_of_mem hz, indicator_of_notMem (fun h : z ∈ s ∩ P => hp h.2), key z hz]
      refine ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (hpos z hz).le ?_)
      simpa [hP] using hp
  · rw [indicator_of_notMem hz, indicator_of_notMem fun h : z ∈ s ∩ P => hz h.1]

/-- The number of preimages of one sign in one chart is almost everywhere measurable. -/
theorem aemeasurable_encard_areaJacobian (hg : IsInvariantI g) {f : ℂ → S} {c : S} {s : Set ℂ}
    (hs : MeasurableSet s) (hd : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hmem : ∀ z ∈ s, f z ∈ (chartAt ℂ c).source) (σ : ℝ) :
    AEMeasurable (fun y =>
      ({z | z ∈ s ∧ chartAt ℂ c (f z) = y ∧ 0 < σ * areaJacobian g f z}.encard : ℝ≥0∞)) := by
  refine (aemeasurable_encard_preimage volume (hs.inter (measurableSet_det_sign f c σ))
    (f := fun w => chartAt ℂ c (f w)) (f' := fderiv ℝ fun w => chartAt ℂ c (f w))
    fun z hz => (hasFDerivAt_chart_comp (hd z hz.1) (hmem z hz.1)).hasFDerivWithinAt).congr
    (Filter.Eventually.of_forall fun y => congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞)) ?_)
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz, hp⟩, hy⟩
    refine ⟨hz, hy, ?_⟩
    rw [areaJacobian_eq_chartArea_mul hg (hd z hz) (hmem z hz), mul_left_comm]
    exact mul_pos (chartArea_pos c ((chartAt ℂ c).map_source (hmem z hz))) hp
  · rintro ⟨hz, hy, hp⟩
    rw [areaJacobian_eq_chartArea_mul hg (hd z hz) (hmem z hz), mul_left_comm] at hp
    exact ⟨⟨hz, (mul_pos_iff_of_pos_left
      (chartArea_pos c ((chartAt ℂ c).map_source (hmem z hz)))).1 hp⟩, hy⟩

variable (g) in
/-- A closed surface is the disjoint union of finitely many pieces, each a difference of open
sets inside a chart, of finite area. -/
theorem exists_area_partition [CompactSpace S] :
    ∃ (m : ℕ) (c : Fin m → S) (A B : Fin m → Set S),
      (∀ j, IsOpen (A j) ∧ IsOpen (B j) ∧ A j ⊆ (chartAt ℂ (c j)).source) ∧
      (∀ x, ∃! j, x ∈ A j \ B j) ∧
      ∀ j, ∫⁻ y in chartAt ℂ (c j) '' (A j \ B j),
        ENNReal.ofReal (chartArea g (c j) y) < (⊤ : ℝ≥0∞) := by
  classical
  have hK : ∀ x : S, ∃ O : Set S, IsOpen O ∧ x ∈ O ∧ ∃ K : Set ℂ,
      IsCompact K ∧ K ⊆ (chartAt ℂ x).target ∧ O ⊆ (chartAt ℂ x).source ∧
        chartAt ℂ x '' O ⊆ K := fun x => by
    obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_closedBall.mem_iff).1
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
    refine ⟨(chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' Metric.ball (chartAt ℂ x x) r,
      (chartAt ℂ x).isOpen_inter_preimage Metric.isOpen_ball,
      ⟨mem_chart_source ℂ x, Metric.mem_ball_self hr⟩, _, isCompact_closedBall _ r, hball,
      inter_subset_left, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact Metric.ball_subset_closedBall ha.2
  choose O hO hxO K hK hKt hOs hOK using hK
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  let c : Fin T.card → S := fun j => (T.equivFin.symm j).1
  refine ⟨T.card, c, fun j => O (c j), fun j => ⋃ i : {i // i < j}, O (c i.1),
    fun j => ⟨hO _, isOpen_iUnion fun i => hO _, hOs _⟩, fun x => ?_, fun j => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT (mem_univ x))
    have hne : {j : Fin T.card | x ∈ O (c j)}.Nonempty := ⟨T.equivFin ⟨a, ha⟩, by simpa [c]⟩
    obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min _ hne
    refine ⟨j, ⟨hj, fun h => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 h
      exact hmin i hxi hi
    · rcases lt_trichotomy i j with h | h | h
      · exact absurd h (hmin i hi.1)
      · exact h
      · exact absurd (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩) hi.2
  · obtain ⟨M, hM⟩ := (hK (c j)).bddAbove_image
      ((continuousOn_chartArea (g := g) (c j)).mono (hKt (c j)))
    calc ∫⁻ y in chartAt ℂ (c j) '' (O (c j) \ ⋃ i : {i // i < j}, O (c i.1)),
          ENNReal.ofReal (chartArea g (c j) y)
        ≤ ∫⁻ y in K (c j), ENNReal.ofReal (chartArea g (c j) y) :=
          lintegral_mono_set ((image_mono sdiff_subset).trans (hOK (c j)))
      _ ≤ ∫⁻ y in K (c j), ENNReal.ofReal M :=
          setLIntegral_mono measurable_const fun y hy =>
            ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hy))
      _ < (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK (c j)).measure_lt_top

end FloerAnalysis
