/-
Functionals on forms with values in a bundle with flat frames, and global sections.
-/
import Canon.Lemmas.BareCurves.Linear.FlatDensity

/-!
# The section of a functional that kills the range of an operator

The pairing of forms and fields in a chart does not depend on the chart and determines the field. So
the sections of a functional near the points of a surface are restrictions of one section.

## Main definition

* `BareCurves.fieldSpace`: the smooth fields along a curve.

## Main results

* `BareCurves.eq_of_chartPairing_eq`: fields with the same pairings are equal.
* `BareCurves.exists_section`: the section of a functional.
-/

open Manifold Filter MeasureTheory Metric Set SkeinCount SingularInstanton
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : S → X} {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

/-- The pairing does not depend on the chart. -/
theorem chartPairing_congr (hu : IsBorderedCurve J i u) (hΩ : IsRealVolume J i u Ω) {q q' : S}
    {f : formSpace hu π} (hf : tsupport f.1 ⊆ (extChartAt (𝓡∂ 2) q).source ∩
      (extChartAt (𝓡∂ 2) q').source) (w : S → E) :
    chartPairing u Ω q f.1 w = chartPairing u Ω q' f.1 w := by
  refine chartArea_congr (fun p v a b => ?_) fun p hp v => ?_
  · have h1 : curveDeriv u p (a • v + b • turn v) =
        a • curveDeriv (E := E) u p v + b • structureAt J (u p) (curveDeriv u p v) := by
      rw [map_add, map_smul, map_smul, hu.isHolomorphic]
    have h2 : f.1 p (a • v + b • turn v) =
        a • f.1 p v + -b • structureAt J (u p) (f.1 p v) := by
      rw [map_add, map_smul, map_smul, (f.2.2 p v).2, smul_neg, neg_smul]
    have h3 := apply_update_smul (hΩ.map_structure p) ![0, f.1 p (a • v + b • turn v), w p] 0
      (curveDeriv u p v) ⟨a, b⟩
    have h4 := apply_update_smul (hΩ.map_structure p) ![curveDeriv u p v, 0, w p] 1 (f.1 p v)
      ⟨a, -b⟩
    have h5 (x y : E) : Function.update ![0, y, w p] 0 x = ![x, y, w p] := by
      funext l
      fin_cases l <;> rfl
    have h6 (x y : E) : Function.update ![x, 0, w p] 1 y = ![x, y, w p] := by
      funext l
      fin_cases l <;> rfl
    rw [h5, h5] at h3
    rw [h6, h6] at h4
    have h7 : (⟨a, b⟩ : ℂ) * ⟨a, -b⟩ = (a ^ 2 + b ^ 2 : ℝ) := by
      apply Complex.ext
      · rw [Complex.mul_re, Complex.ofReal_re]
        ring
      · rw [Complex.mul_im, Complex.ofReal_im]
        ring
    rw [h1, h3, h2, h4, ← mul_assoc, h7, Complex.re_ofReal_mul]
  · have h0 : f.1 p v = 0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
      (image_eq_zero_of_notMem_tsupport fun h => hp (hf h))
    rw [(Ω p).map_coord_zero 1 h0, Complex.zero_re]

/-- The smooth fields along a curve. -/
def fieldSpace (hu : IsBorderedCurve J i u) : Submodule ℝ (S → E) where
  carrier := {w | IsSmoothAlong u w}
  add_mem' := contMDiff_field_add
  zero_mem' := contMDiff_field_zero hu.contMDiff
  smul_mem' c _ := contMDiff_field_smul c

/-- **The pairing in a chart is bilinear** on forms with small support. -/
theorem exists_chartPairing_eq [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hΩ : IsRealVolume J i u Ω) (q : S) :
    ∃ B : fieldSpace hu →ₗ[ℝ] formSpace hu π →ₗ[ℝ] ℝ, ∃ N ∈ 𝓝 q,
      N ⊆ (extChartAt (𝓡∂ 2) q).source ∧
        ∀ w f, tsupport f.1 ⊆ N → B w f = chartPairing u Ω q f.1 w.1 := by
  obtain ⟨x, hx, hxs, hxq⟩ := exists_eventually_eq_unitVector q
  let F (w : fieldSpace hu) (f : formSpace hu π) (p : S) : ℝ :=
    (Ω p ![curveDeriv u p (x p), f.1 p (x p), w.1 p]).re
  have hF (w f) : IntegrableOn (fun z => F w f (chartPoint q z))
      (planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target) := by
    refine integrableOn_chartPoint (Complex.continuous_re.comp (contMDiff_volume hΩ
      (isSmoothAlong_curveDeriv hu.contMDiff hx) (f.2.1.comp hx) w.2).continuous)
      ((closure_mono (t := x.support) fun p hp h => Function.mem_support.1 hp ?_).trans hxs)
    have h0 : curveDeriv (E := E) u p (x p) = 0 := by rw [h, map_zero]
    simp only [F]
    rw [(Ω p).map_coord_zero 0 h0, Complex.zero_re]
  have h1 (a b y : E) (p : S) : Ω p ![a, b, y] =
      (Ω p).toContinuousMultilinearMap.toContinuousLinearMap ![a, b, 0] 2 y := by
    refine congrArg (Ω p) (funext fun k => ?_)
    fin_cases k <;> rfl
  have h2 (a b y : E) (p : S) : Ω p ![a, y, b] =
      (Ω p).toContinuousMultilinearMap.toContinuousLinearMap ![a, 0, b] 1 y := by
    refine congrArg (Ω p) (funext fun k => ?_)
    fin_cases k <;> rfl
  refine ⟨LinearMap.mk₂ ℝ (fun w f => ∫ z in planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target,
    F w f (chartPoint q z)) (fun w w' f => ?_) (fun c w f => ?_) (fun w f f' => ?_)
      (fun c w f => ?_), _, Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡∂ 2) q) hxq,
    inter_subset_left, fun w f hf => integral_congr_ae (.of_forall fun z => ?_)⟩
  · rw [← integral_add (hF w f) (hF w' f)]
    exact integral_congr_ae (.of_forall fun z => by simp [F, h1])
  · rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun z => by simp [F, h1])
  · rw [← integral_add (hF w f) (hF w f')]
    exact integral_congr_ae (.of_forall fun z => by simp [F, h2])
  · rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun z => by simp [F, h2])
  · simp only [F]
    by_cases hz : chartPoint q z ∈ tsupport f.1
    · have h3 : x (chartPoint q z) = unitVector q (chartPoint q z) := (hf hz).2
      rw [h3]
    · have h0 (v : EuclideanSpace ℝ (Fin 2)) : f.1 (chartPoint q z) v = 0 :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
          (image_eq_zero_of_notMem_tsupport hz)
      rw [(Ω _).map_coord_zero 1 (h0 _), (Ω _).map_coord_zero 1 (h0 _)]

/-- **Fields with the same pairings** near an interior point are equal there. -/
theorem eq_of_chartPairing_eq [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hπu : ∀ p v, π p (curveDeriv u p v) = 0)
    (hΩ : IsRealVolume J i u Ω) {p : S} (hp : p ∈ (𝓡∂ 2).interior S) {e : Fin 2 → S → E}
    (hes : ∀ k, IsSmoothAlong u (e k)) (hep : ∀ k p, π p (e k p) = e k p)
    (hΩe : ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv p p v)
    {w w' : S → E} (hw : IsSmoothAlong u w) (hw' : IsSmoothAlong u w') (hπw : π p (w p) = w p)
    (hπw' : π p (w' p) = w' p) {N : Set S} (hN : N ∈ 𝓝 p)
    (h : ∀ f : formSpace hu π, tsupport f.1 ⊆ N →
      chartPairing u Ω p f.1 w = chartPairing u Ω p f.1 w') : w p = w' p := by
  obtain ⟨B, N', hN', -, hB⟩ := exists_chartPairing_eq (π := π) hu hΩ p
  obtain ⟨x, hx, -, hxp⟩ := exists_eventually_eq_unitVector p
  obtain ⟨r, hr, hrp, hrN⟩ := exists_closedBall_subset_chartRegion p
    (Filter.inter_mem (Filter.inter_mem hN hN') hxp)
  set δ : S → E := w - w' with hδ
  have hδs : IsSmoothAlong u δ := (fieldSpace hu).sub_mem hw hw'
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  let c : Fin 2 → ℂ := frameCoefficients Ω (fun p => curveDeriv u p (x p)) e p (δ p)
  let s : Fin 2 → ℂ := ![star (c 1), -star (c 0)]
  let F (r : S) : ℝ := (Ω r ![curveDeriv u r (x r), pairMap J u e r s, δ r]).re
  have hF : Continuous F := Complex.continuous_re.comp (contMDiff_volume hΩ
    (isSmoothAlong_curveDeriv hu.contMDiff hx) (isSmoothAlong_pairMap hu hes s) hδs).continuous
  have hxp' : x p = unitVector p p := hxp.self_of_nhds
  have hF0 : F p = 0 := by
    set U := ball (chartCoord p p) r ∩
      BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) p) with hU
    have hUo : IsOpen U := isOpen_ball.inter (BorderedRiemannSurface.isOpen_insideTarget _)
    have hpU : chartCoord p p ∈ U := ⟨mem_ball_self hr,
      BorderedRiemannSurface.toComplex_mem_insideTarget (chart_mem_atlas _ p)
        (mem_chart_source _ p) hp⟩
    have hcont : ContinuousOn (fun z => F (chartPoint p z)) U := hF.comp_continuousOn fun z hz =>
      (contMDiffAt_chartPoint hz.2).continuousAt.continuousWithinAt
    have hae := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (hcont.locallyIntegrableOn hUo.measurableSet) fun g hg hgc hgs => ?_
    · have h1 := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ))
        ((ae_restrict_iff' hUo.measurableSet).2 hae) hUo hcont continuousOn_const hpU
      exact (congrArg F (chartPoint_chartCoord hps)).symm.trans h1
    have hgU : tsupport (fun z => g z • s) ⊆ U := (tsupport_smul_subset_left g fun _ => s).trans hgs
    have hgs' : (fun z => g z • s) ∈ smoothTests (Fin 2 → ℂ) (chartRegion p) :=
      ⟨hg.smul contDiff_const, hgc.smul_right, hgU.trans (inter_subset_left.trans
        (ball_subset_closedBall.trans hrp))⟩
    set f := pairForm hu hπ hes hep (formsOfChart p ⟨_, hgs'⟩) with hf
    have hfU : tsupport f.1 ⊆ (extChartAt (𝓡∂ 2) p).source ∩ chartCoord p ⁻¹' U := by
      refine (closure_mono (t := (formOfChart p fun z => g z • s).support) fun r hr h0 =>
        Function.mem_support.1 hr ?_).trans ((tsupport_formOfChart_subset p hgs'.2.1
          hgs'.2.2).trans (inter_subset_inter_right _ (preimage_mono hgU)))
      exact (congrArg (pairMap J u e r).comp h0).trans (ContinuousLinearMap.comp_zero _)
    have hfN : tsupport f.1 ⊆ N ∩ N' ∩ {r | x r = unitVector p r} := hfU.trans fun q hq =>
      hrN ⟨hq.1, ball_subset_closedBall hq.2.1⟩
    have h1 : chartPairing u Ω p f.1 δ = 0 := by
      have h1 (w : fieldSpace hu) := hB w f fun q hq => (hfN hq).1.2
      have h2 := h f fun q hq => (hfN hq).1.1
      rw [← h1 ⟨w, hw⟩, ← h1 ⟨w', hw'⟩, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, h1] at h2
      exact h2
    rw [← h1, chartPairing, chartArea, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) p).target) fun z hz => ?_]
    · refine setIntegral_congr_fun ((Manifold.measurableSet_extChartAt_target (𝓡∂ 2) p).preimage
        planeEquiv.symm.continuous.measurable) fun z hz => ?_
      have hz' : chartCoord p (chartPoint p z) = z := by
        rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) p).right_inv hz,
          planeEquiv.apply_symm_apply]
      have hzs : chartPoint p z ∈ (extChartAt (𝓡∂ 2) p).source :=
        (extChartAt (𝓡∂ 2) p).map_target hz
      set q := chartPoint p z
      have h2 : f.1 q (unitVector p q) = g z • pairMap J u e q s := by
        change pairMap J u e q (formOfChart p (fun z => g z • s) q (unitVector p q)) = _
        rw [formOfChart_apply, chartDeriv_unitVector hzs, ofChart_apply hzs, hz', map_one,
          one_smul, map_smul]
      have h3 (a b y : E) : Ω q ![a, g z • b, y] = g z • Ω q ![a, b, y] := by
        have h (b : E) : Ω q ![a, b, y] =
            (Ω q).toContinuousMultilinearMap.toContinuousLinearMap ![a, 0, y] 1 b := by
          refine congrArg (Ω q) (funext fun k => ?_)
          fin_cases k <;> rfl
        rw [h, h, map_smul]
      beta_reduce
      rw [h2, h3, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      by_cases hgz : g z = 0
      · rw [hgz, zero_mul, zero_mul]
      · have h4 : x q = unitVector p q := (hrN ⟨hzs, ball_subset_closedBall (by
          rw [hz']
          exact (hgs (subset_tsupport g hgz)).1)⟩).2
        rw [← h4]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (interior_subset (chartPoint_mem (hgs h).2) :
          planeEquiv.symm z ∈ (extChartAt (𝓡∂ 2) p).target), zero_smul]
  have hc : c = 0 := by
    have h1 := apply_coordMap_pair (hΩ.map_structure p) (curveDeriv u p (x p)) (δ p)
      (fun k => e k p) (z := s) (h := fun k => -star (c k)) (neg_neg _).symm rfl
    have h2 : F p = -(∑ k, -star (c k) * c k).re := by
      rw [← Complex.neg_re]
      refine congrArg Complex.re ((apply_swap _ _ _).trans (congrArg Neg.neg h1))
    have h3 (k : Fin 2) : (-star (c k) * c k).re = -Complex.normSq (c k) := by
      rw [neg_mul, Complex.neg_re, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re]
    rw [hF0, Complex.re_sum, Fin.sum_univ_two, h3, h3] at h2
    have h4 := Complex.normSq_nonneg (c 0)
    have h5 := Complex.normSq_nonneg (c 1)
    exact funext (Fin.forall_fin_two.2 ⟨Complex.normSq_eq_zero.1 (by linarith),
      Complex.normSq_eq_zero.1 (by linarith)⟩)
  have hδ0 : δ p = 0 := by
    rw [← pairMap_frameCoefficients hu hπ hΩ (d := fun p => curveDeriv u p (x p))
      (fun k => hep k p) (hπu _ _) ?_ (y := δ p) ?_]
    · exact (congrArg (pairMap J u e p) hc).trans (map_zero _)
    · rw [hxp', hΩe, chartDeriv_unitVector hps]
    · simp [hδ, hπw, hπw']
  simpa [hδ, ← sub_eq_add_neg, sub_eq_zero] using hδ0

omit [BorderedRiemannSurface S] in
/-- The operators are local. -/
theorem bundleOperator_congr {w w' : S → E} {p : S} (h : w =ᶠ[𝓝 p] w') :
    bundleOperator J u π A w p = bundleOperator J u π A w' p := by
  have h1 : alongDeriv u w p = alongDeriv u w' p := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [h] with q hq
    rw [hq]
  simp only [bundleOperator, linearisedEquation, h1, h.eq_of_nhds]

omit [BorderedRiemannSurface S] in
/-- The zeros of a smooth field are closed. -/
theorem eq_zero_of_frequently {w : S → E} (hw : IsSmoothAlong u w) {p : S}
    (h : ∃ᶠ q in 𝓝 p, w q = 0) : w p = 0 := by
  have h1 := (contMDiff_field_iff.1 hw p).2.continuousAt
  have h2 := tendsto_nhds_unique_of_frequently_eq h1 (tendsto_const_nhds (x := (0 : E)))
    (h.mono fun q hq => by rw [hq, map_zero])
  exact (tangentCoordChange_self (mem_extChartAt_source (u p))).symm.trans h2

/-- **The section of a functional** on forms that kills the range of an operator with flat
frames. -/
theorem exists_section [FiniteDimensional ℝ E] [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hπu : ∀ p v, π p (curveDeriv u p v) = 0)
    (hΩ : IsRealVolume J i u Ω)
    (hflat : ∀ q : S, ∃ e : Fin 2 → S → E, (∀ k, e k ∈ bundleSections i u π) ∧ ∀ᶠ p in 𝓝 q,
      (∀ k, bundleOperator J u π A (e k) p = 0 ∧
        bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0) ∧
          ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv q p v)
    {φ : formSpace hu π →ₗ[ℝ] ℝ}
    (hφ : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → formSpace hu π),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) → Continuous fun τ => φ (f τ))
    (hker : ∀ w ∈ bundleSections i u π, ∀ f : formSpace hu π,
      f.1 = bundleOperator J u π A w → φ f = 0) :
    ∃ w ∈ bundleSections i u π, bundleOperator J u π A w = 0 ∧ ∀ q, ∃ N ∈ 𝓝 q,
      ∀ f : formSpace hu π, tsupport f.1 ⊆ N ∩ (𝓡∂ 2).interior S →
        φ f = chartPairing u Ω q f.1 w := by
  choose e he hD using hflat
  choose w hw N hN hwD hwφ using fun q =>
    exists_local_section hu hπ hπu hΩ (he q) (hD q) hφ hker
  have hB (q : S) : ∀ᶠ s in 𝓝 q, N q ∩ (extChartAt (𝓡∂ 2) q).source ∈ 𝓝 s :=
    eventually_mem_nhds_iff.2 (Filter.inter_mem (hN q) (extChartAt_source_mem_nhds q))
  have hint {p q s : S} (hs : s ∈ (𝓡∂ 2).interior S)
      (hsp : N p ∩ (extChartAt (𝓡∂ 2) p).source ∈ 𝓝 s)
      (hsq : N q ∩ (extChartAt (𝓡∂ 2) q).source ∈ 𝓝 s) : w p s = w q s := by
    refine eq_of_chartPairing_eq hu hπ hπu hΩ hs (fun k => (he s k).1) (fun k => (he s k).2.1)
      (hD s).self_of_nhds.2 (hw p).1 (hw q).1 ((hw p).2.1 s) ((hw q).2.1 s)
      (Filter.inter_mem (Filter.inter_mem hsp hsq) (Filter.inter_mem
        (extChartAt_source_mem_nhds (I := 𝓡∂ 2) s)
        (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hs))) fun f hf => ?_
    rw [chartPairing_congr hu hΩ (q' := p) fun r hr => ⟨(hf hr).2.1, (hf hr).1.1.2⟩,
      chartPairing_congr hu hΩ (q := s) (q' := q) fun r hr => ⟨(hf hr).2.1, (hf hr).1.2.2⟩,
      ← hwφ p f fun r hr => ⟨(hf hr).1.1.1, (hf hr).2.2⟩,
      ← hwφ q f fun r hr => ⟨(hf hr).1.2.1, (hf hr).2.2⟩]
  have key (q : S) : ∀ᶠ p in 𝓝 q, w p p = w q p := by
    filter_upwards [hB q] with p hp
    have h1 : IsSmoothAlong u (w p + (-1 : ℝ) • w q) :=
      contMDiff_field_add (hw p).1 (contMDiff_field_smul (-1) (hw q).1)
    have h2 := eq_zero_of_frequently h1 (p := p) (((mem_closure_iff_frequently.1
      ((𝓡∂ 2).dense_interior (M := S) p)).and_eventually ((hB p).and
        (eventually_mem_nhds_iff.2 hp))).mono fun s hs => ?_)
    · simpa [← sub_eq_add_neg, sub_eq_zero] using h2
    · simp [hint hs.1 hs.2.1 hs.2.2]
  refine ⟨fun p => w p p, ⟨fun q => ?_, fun p => (hw p).2.1 p, fun p => (hw p).2.2 p⟩,
    funext fun p => (bundleOperator_congr (key p)).trans (hwD p p (mem_of_mem_nhds (hN p))),
    fun q => ⟨_, Filter.inter_mem (hN q) (key q), fun f hf => ?_⟩⟩
  · exact ((hw q).1 q).congr_of_eventuallyEq ((key q).mono fun p hp => congrArg _ hp)
  · rw [hwφ q f fun p hp => ⟨(hf hp).1.1, (hf hp).2⟩]
    refine congrArg (chartArea q) (funext fun p => funext fun v => ?_)
    by_cases hp : p ∈ tsupport f.1
    · have h1 : w p p = w q p := (hf hp).1.2
      beta_reduce
      rw [h1]
    · have h0 : f.1 p v = 0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
        (image_eq_zero_of_notMem_tsupport hp)
      rw [(Ω p).map_coord_zero 1 h0, (Ω p).map_coord_zero 1 h0]

end BareCurves
