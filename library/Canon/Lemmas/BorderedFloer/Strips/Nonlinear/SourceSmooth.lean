/-
Charts over the strip are smooth up to the boundary.
-/
import Canon.Lemmas.RiemannSurface.StripChart.Change
import Canon.Lemmas.BorderedFloer.CurveRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness of the charts of the source

Near the boundary a chart over the strip is the map to the strip, which extends across the edge
as a holomorphic map with non-zero derivative; so charts and their inverses are smooth up to the
boundary.

## Main results

* `BorderedFloer.Strips.contMDiffOn_stripChart`, `BorderedFloer.Strips.contMDiffOn_stripChart_symm`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric DiscBranchedCover EuclideanHalfSpace StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

/-- The point with a given coordinate depends smoothly on it up to the real line. -/
theorem contMDiffWithinAt_param {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : z ∈ half e) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (param e) {z | 0 ≤ z.im} z := by
  have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm (ofComplex z) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hz.2)
  set L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (ContinuousLinearMap.pi ![Complex.imCLM, Complex.reCLM])
  have hL : ∀ w : ℂ, L w = WithLp.toLp 2 ![w.im, w.re] := fun w => by
    ext i
    fin_cases i <;> rfl
  have hmaps : MapsTo L {z : ℂ | 0 ≤ z.im} (range (𝓡∂ 2)) := fun w hw => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [hL] using hw
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ofComplex {z | 0 ≤ z.im} z := by
    have h3 : ofComplex = (𝓡∂ 2).symm ∘ L := funext fun w => by
      simp only [ofComplex, Function.comp_apply, hL]
    rw [h3]
    exact ((𝓡∂ 2).contMDiffOn_symm (L z) (hmaps hz.1)).comp z
      L.contDiff.contMDiff.contMDiffAt.contMDiffWithinAt hmaps
  exact h1.comp_contMDiffWithinAt z h2

variable (hv : IsStripMap v P Q) (c : StripChart v) (hc : Disjoint c.source (P ∪ Q))
include hv hc

/-- At a boundary point a chart is the map to the strip, so it extends holomorphically across the
edge with non-zero derivative. -/
theorem exists_extension_stripChart {q : X} (hq : q ∈ c.source)
    (hb : q ∈ (𝓡∂ 2).boundary X) {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) (hqe : q ∈ e.source) :
    EqOn c.toFun v c.source ∧ ∃ V : ℂ → ℂ, ∃ D : ℂ ≃L[ℝ] ℂ, ContDiffAt ℝ ∞ V (coord e q) ∧
      HasFDerivAt V (D : ℂ →L[ℝ] ℂ) (coord e q) ∧
      ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] coord e q, V z = v (param e z) := by
  have hcv : EqOn c.toFun v c.source := c.kind.resolve_right fun h =>
    (c.mem_boundary_iff q hq).1 hb (h (c.mem_region hq).1)
  obtain ⟨r, hr, V, a, ha, hVd, hVv, hd⟩ :=
    hv.exists_boundary_extension he hqe hb (disjoint_left.1 hc hq)
  have hb' : ((((2 * (v q).re - 1) * a : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ ha.ne')) Complex.I_ne_zero
    rcases hv.boundary q hb (disjoint_left.1 hc hq) with h | h <;> norm_num [h]
  refine ⟨hcv, V, (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb')).restrictScalars ℝ,
    ((hVd.analyticAt (ball_mem_nhds _ hr)).contDiffAt).restrict_scalars ℝ,
    (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun w => ?_),
    eventually_nhdsWithin_iff.2 ?_⟩
  · simp
  · filter_upwards [ball_mem_nhds _ hr] with z hz hi
    exact (hVv z hz hi).2.2

/-- A chart over the strip is smooth up to the boundary. -/
theorem contMDiffOn_stripChart : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ c.toFun c.source := by
  intro q hq
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  refine (CurveRegularity.contMDiffAt_of_param he hqe ?_).contMDiffWithinAt
  have hsrc : ∀ᶠ z in 𝓝 (coord e q), param e z ∈ c.source :=
    ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds
      (coord_mem_half e hqe).2)).eventually_mem
        (c.open_source.mem_nhds (by rwa [param_coord e hqe]))
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  · obtain ⟨hcv, V, -, hV, -, hVv⟩ := exists_extension_stripChart hv c hc hq hb he hqe
    refine hV.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hVv, nhdsWithin_le_nhds hsrc] with z hz hzs
      rw [Function.comp_apply, hcv hzs, hz]
    · rw [Function.comp_apply, param_coord e hqe, hcv hq]
      have h := hVv.self_of_nhdsWithin (coord_im_nonneg e q)
      rwa [param_coord e hqe, eq_comm] at h
  · have hi : 0 < (coord e q).im := (coord_im_nonneg e q).lt_of_ne fun h =>
      hb ((coord_im_eq_zero_iff he hqe).1 h.symm)
    have hev : ∀ᶠ z in 𝓝 (coord e q), DifferentiableAt ℂ (fun z => c.toFun (param e z)) z := by
      filter_upwards [hsrc, (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi,
        (isOpen_preimage_target e).mem_nhds (coord_mem_half e hqe).2] with z hz hzi hzt
      exact c.holomorphic e he z hzi hzt hz
    exact ((Complex.analyticAt_iff_eventually_differentiableAt.2 hev).contDiffAt.restrict_scalars
      ℝ).contMDiffAt.contMDiffWithinAt

/-- The inverse of a chart over the strip is smooth up to the edges. -/
theorem contMDiffOn_stripChart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ c.invFun c.target := by
  intro w hw
  set q := c.invFun w with hqdef
  have hq : q ∈ c.source := c.map_target' hw
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  set F : ℂ → ℂ := fun w => coord e (c.invFun w)
  have hsrc : ∀ᶠ w' in 𝓝[c.target] w, c.invFun w' ∈ e.source :=
    (c.continuousOn_invFun w hw).eventually (e.open_source.mem_nhds hqe)
  have hF : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F c.target w := by
    by_cases hb : q ∈ (𝓡∂ 2).boundary X
    · obtain ⟨hcv, V, D, hV, hd, hVv⟩ := exists_extension_stripChart hv c hc hq hb he hqe
      have hwq : V (coord e q) = w := by
        rw [hVv.self_of_nhdsWithin (coord_im_nonneg e q), param_coord e hqe, ← hcv hq,
          hqdef, c.right_inv' hw]
      have hΨ : ContDiffAt ℝ ∞ (hV.localInverse hd (by simp)) w :=
        hwq ▸ hV.to_localInverse hd (by simp)
      refine hΨ.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hlim : Tendsto F (𝓝[c.target] w) (𝓝[{z | 0 ≤ z.im}] coord e q) :=
          tendsto_nhdsWithin_iff.2 ⟨(((continuousOn_coord e).continuousAt
            (e.open_source.mem_nhds hqe)).comp_continuousWithinAt
              (c.continuousOn_invFun w hw)).tendsto,
            Eventually.of_forall fun w' => coord_im_nonneg e _⟩
        filter_upwards [hlim.eventually hVv,
          hlim.eventually (nhdsWithin_le_nhds
            ((hV.toOpenPartialHomeomorph V hd (by simp)).open_source.mem_nhds
              (hV.mem_toOpenPartialHomeomorph_source hd (by simp)))),
          hsrc, self_mem_nhdsWithin] with w' hw' hw'l hw's hw't
        have h1 : V (F w') = w' := by
          rw [hw', param_coord e hw's, ← hcv (c.map_target' hw't), c.right_inv' hw't]
        conv_rhs => rw [← h1]
        exact ((hV.toOpenPartialHomeomorph V hd (by simp)).left_inv hw'l).symm
      · show coord e q = _
        rw [← hwq]
        exact (hV.localInverse_apply_image hd (by simp)).symm
    · have hwi : w ∈ c.region ∩ openStrip :=
        ⟨(c.target_eq.subset hw).1, not_not.1 fun h => hb ((c.symm_mem_boundary_iff hw).2 h)⟩
      have hev : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℂ F w' := by
        have hc' := (c.continuousOn_invFun.mono c.isOpen_inner.2).continuousAt
          (c.isOpen_inner.1.mem_nhds hwi)
        filter_upwards [hc'.eventually_mem (e.open_source.mem_nhds hqe),
          c.isOpen_inner.1.mem_nhds hwi] with w' h1 h2
        exact c.differentiableAt_coord_symm he h2 h1
      exact ((Complex.analyticAt_iff_eventually_differentiableAt.2 hev).contDiffAt.restrict_scalars
        ℝ).contMDiffAt.contMDiffWithinAt
  refine ((contMDiffWithinAt_param he (coord_mem_half e hqe)).comp w hF
    fun w' _ => coord_im_nonneg e _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hsrc] with w' hw'
    rw [Function.comp_apply, param_coord e hw']
  · rw [Function.comp_apply, param_coord e hqe]

end BorderedFloer.Strips
