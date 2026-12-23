/-
The area form of a surface has primitives that vanish on a family of circles, off small discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SurfacePrimitive
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Primitives of the area form relative to a family of circles

Let `a` be a family of disjoint smooth circles on a closed Riemann surface and `U` an open set
that meets every component of their complement.  Off `U` the Kähler form of a Hermitian metric is
the exterior derivative of a smooth one-form that vanishes on the circles.

## Main results

* `FloerAnalysis.CPT.exists_areaPrimitive`: the primitive.
* `FloerAnalysis.CPT.VanishesOn.apply_eq_zero`: it kills the tangent vectors of the circles.
-/

open Set Filter Function HeegaardFloer
open scoped Topology Manifold ContDiff

noncomputable section

namespace FloerAnalysis.CPT

open TorusChart (exists_circleStraightening)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A form vanishing on the paths in the sets `C i` kills their tangent vectors. -/
theorem VanishesOn.apply_eq_zero [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : Type*} {C : ι → Set S}
    {lam : S → ℂ →L[ℝ] ℝ} (h : VanishesOn C lam) {i : ι} {p : S} {τ : ℂ}
    (hτ : IsTangentVector (C i) p τ) : lam p τ = 0 := by
  obtain ⟨γ, rfl, hmem, hcont, hder⟩ := hτ
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 := by
    rw [mdifferentiableAt_iff]
    exact ⟨hcont, by
      simpa [writtenInExtChartAt, chartAt_self_eq, Function.comp_def] using
        hder.differentiableAt.differentiableWithinAt⟩
  have hvel : pathVel γ 0 = τ := by
    rw [pathVel, hmd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, chartAt_self_eq,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.refl_apply, Function.id_comp,
      Function.comp_id, range_id, fderivWithin_univ]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := ℂ)).trans hder.deriv
  simpa [hvel] using h i γ 0 (Eventually.of_forall hmem) hmd

variable [RiemannSurface S]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-- The value of the Kähler form on `(1, i)` in the preferred charts. -/
def areaCoefficient (p : S) : ℝ :=
  metricAt g p 1 1

variable {g}

/-- The pullback of the Kähler form is the area density of a map. -/
theorem densityPullback_areaCoefficient (hg : IsInvariantI g) (r : ℂ → S) (z : ℂ) :
    densityPullback (areaCoefficient g) r z = areaJacobian g r z := by
  rw [areaJacobian_eq_inner_mul_det hg, det_eq_im_conj_mul]
  simp only [densityPullback, areaCoefficient, planeDet, mapJac, derivAt, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- In a preferred chart the Kähler form has the area density of the chart as coefficient. -/
theorem densityPullback_areaCoefficient_chart (hg : IsInvariantI g) {c : S} {y : ℂ}
    (hy : y ∈ (chartAt ℂ c).target) :
    densityPullback (areaCoefficient g) (chartAt ℂ c).symm y = chartArea g c y := by
  have he : (fun w => chartAt ℂ c ((chartAt ℂ c).symm w)) =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem ((chartAt ℂ c).open_target.mem_nhds hy) fun w hw =>
      (chartAt ℂ c).right_inv hw
  rw [densityPullback_areaCoefficient hg, areaJacobian_eq_chartArea_mul hg
    ((contMDiffAt_chart_symm (IsManifold.chart_mem_maximalAtlas (n := ∞) c) hy).mdifferentiableAt
      (by simp)) ((chartAt ℂ c).map_target hy), (chartAt ℂ c).right_inv hy,
    he.fderiv_eq (𝕜 := ℝ), fderiv_id]
  simp [det_eq_im_conj_mul]

/-- The Kähler form is a smooth two-form. -/
theorem isSmoothDensity_areaCoefficient (hg : IsInvariantI g) :
    IsSmoothDensity (areaCoefficient g) := by
  intro e he z hz
  refine ContDiffAt.contDiffWithinAt ?_
  set c := e.symm z
  have hc : c ∈ (chartAt ℂ c).source := mem_chart_source ℂ c
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) c
  have hs := contMDiffAt_chart_symm he hz
  have hT : ContDiffAt ℝ ∞ (chartAt ℂ c ∘ e.symm) z := contDiffAt_chart_comp le_rfl hφ hs hc
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (chartAt ℂ c ∘ e.symm)) z := hT.fderiv_right (by simp)
  have hv : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun w => fderiv ℝ (chartAt ℂ c ∘ e.symm) w v) z :=
    fun v => hD.clm_apply contDiffAt_const
  have hdet : ContDiffAt ℝ ∞ (fun w => planeDet (fderiv ℝ (chartAt ℂ c ∘ e.symm) w)) z :=
    ((Complex.reCLM.contDiff.contDiffAt.comp z (hv 1)).mul
      (Complex.imCLM.contDiff.contDiffAt.comp z (hv Complex.I))).sub
      ((Complex.imCLM.contDiff.contDiffAt.comp z (hv 1)).mul
        (Complex.reCLM.contDiff.contDiffAt.comp z (hv Complex.I)))
  have hA0 : ContDiffOn ℝ ∞ (chartArea g c) (chartAt ℂ c).target :=
    ((Riemannian.contDiffOn_chartMetric g (chart_mem_atlas ℂ c)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hA : ContDiffAt ℝ ∞ (fun w => chartArea g c ((chartAt ℂ c ∘ e.symm) w)) z :=
    (hA0.contDiffAt ((chartAt ℂ c).open_target.mem_nhds
      ((chartAt ℂ c).map_source hc))).fun_comp z hT
  refine (hA.mul hdet).congr_of_eventuallyEq ?_
  filter_upwards [hs.continuousAt.preimage_mem_nhds ((chartAt ℂ c).open_source.mem_nhds hc),
    e.open_target.mem_nhds hz] with w hw hwt
  rw [densityPullback_eq_mul hφ ((contMDiffAt_chart_symm he hwt).mdifferentiableAt (by simp)) hw,
    densityPullback_areaCoefficient_chart hg ((chartAt ℂ c).map_source hw)]
  rfl

/-- A family of smooth circles is straight near each of its points. -/
theorem exists_lineChart {d : ℕ} {a : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    {k : Fin d} {p : S} (hp : p ∈ range (a k)) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S,
      p ∈ φ.source ∧ φ p = 0 ∧ ∀ q ∈ φ.source, q ∈ range (a k) ↔ (φ q).im = 0 := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨H, hH0, hHp, -, hHs, hHs', hline⟩ :=
    exists_circleStraightening (hsm k) (ha.continuous k) (ha.injective k)
      (ha.velocity_ne_zero k s)
  set e := chartAt ℂ (a k s) with he
  have hmax := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (a k s)
  refine ⟨e.trans H.symm, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    ⟨mem_chart_source ℂ _, ?_⟩, ?_, fun q hq => ?_⟩
  · exact hHs'.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas hmax).mono fun q hq => hq.1) fun q hq => hq.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hmax).comp
      (hHs.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · show e (a k s) ∈ H.target
    exact hHp ▸ H.map_source hH0
  · show H.symm (e (a k s)) = 0
    rw [← hHp, H.left_inv hH0]
  · have hz : H.symm (e q) ∈ H.source := H.map_target hq.2
    have h := hline _ hz
    have hq2 : e q ∈ H.target := hq.2
    rwa [H.right_inv hq2, e.left_inv hq.1] at h

/-- **Primitive of the area form.** Off an open set `U` that meets every component of the
complement of a family of disjoint smooth circles on a closed surface, the Kähler form is the
exterior derivative of a smooth one-form that vanishes on the circles. -/
theorem exists_areaPrimitive [CompactSpace S] (hg : IsInvariantI g) {d : ℕ}
    {a : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    {U : Set S} (hU : IsOpen U)
    (hcomp : ∀ p ∉ ⋃ k, range (a k),
      (connectedComponentIn (⋃ k, range (a k))ᶜ p ∩ U).Nonempty) :
    ∃ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam ∧ VanishesOn (fun k => range (a k)) lam ∧
      (∀ (c : S), ∀ y ∈ (chartAt ℂ c).target, (chartAt ℂ c).symm y ∉ U →
        planarCurl (formPullback lam (chartAt ℂ c).symm) y = chartArea g c y) ∧
      ∀ (r : ℂ → S) (z : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 r z → r z ∉ U →
        planarCurl (formPullback lam r) z = areaJacobian g r z := by
  obtain ⟨lam, h1, h2, h3⟩ := isExactOff_of_forall_component (C := fun k => range (a k))
    (fun k => (isCompact_range (ha.continuous k)).isClosed) ha.disjoint
    (fun k p hp => exists_lineChart ha hsm hp) hU hcomp (isSmoothDensity_areaCoefficient hg)
  refine ⟨lam, h1, h2, fun c y hy hyU => ?_, fun r z hr hrU => ?_⟩
  · rw [h3 _ (IsManifold.chart_mem_maximalAtlas c) y hy hyU,
      densityPullback_areaCoefficient_chart hg hy]
  · rw [planarCurl_formPullback h1 h3 hr hrU, densityPullback_areaCoefficient hg]

end FloerAnalysis.CPT
