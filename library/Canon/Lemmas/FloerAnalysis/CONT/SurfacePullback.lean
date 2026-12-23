/-
Primitives of the area form pulled back by an area preserving diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PullbackForm

/-!
# Pulling back primitives of the area form

Let `σ : T → S` be a diffeomorphism of Riemann surfaces, not necessarily holomorphic, that carries
the area form of a metric `g'` to that of `g`.  Then it pulls primitives of the area form of `g`
back to primitives of that of `g'`, and maps tangent vectors of a set to those of its image.

## Main results

* `FloerAnalysis.CPT.formComap`: the pullback of a one-form by a map of surfaces.
* `FloerAnalysis.IsAreaPrimitive.comap`: primitives pull back to primitives.
* `FloerAnalysis.CPT.isTangentVector_mfderiv`: tangent vectors go to tangent vectors.
-/

noncomputable section

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

namespace CPT

/-- The pullback of a one-form by a map of surfaces. -/
def formComap (σ : T → S) (lam : S → ℂ →L[ℝ] ℝ) (x : T) : ℂ →L[ℝ] ℝ :=
  (lam (σ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x : ℂ →L[ℝ] ℂ)

omit [RiemannSurface S] [RiemannSurface T] in
/-- The pullback of a one-form on a vector. -/
theorem formComap_apply (σ : T → S) (lam : S → ℂ →L[ℝ] ℝ) (x : T) (τ : ℂ) :
    formComap σ lam x τ = lam (σ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x τ) :=
  rfl

omit [RiemannSurface S] [RiemannSurface T] in
/-- A differentiable map of surfaces carries tangent vectors of a set to those of every set that
contains its image. -/
theorem isTangentVector_mfderiv {σ : T → S} {A : Set T} {A' : Set S} (hA : MapsTo σ A A') {p : T}
    {τ : ℂ} (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ p) (hτ : IsTangentVector A p τ) :
    IsTangentVector A' (σ p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ p τ) := by
  obtain ⟨γ, rfl, hγ, hc, hd⟩ := hτ
  refine ⟨σ ∘ γ, rfl, fun t => hA (hγ t), hσ.continuousAt.comp hc, ?_⟩
  have h2 : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ 0) σ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (γ 0)) (extChartAt 𝓘(ℝ, ℂ) (γ 0) (γ 0)) :=
    hasFDerivWithinAt_univ.1 (ModelWithCorners.range_eq_univ 𝓘(ℝ, ℂ) ▸ hσ.hasMFDerivAt.2)
  refine (h2.comp_hasDerivAt_of_eq (0 : ℝ) hd rfl).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_mem ((chartAt ℂ (γ 0)).open_source.mem_nhds
    (mem_chart_source ℂ (γ 0)))] with t ht
  simp [writtenInExtChartAt, (chartAt ℂ (γ 0)).left_inv ht]

end CPT

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : T => TangentSpace 𝓘(ℝ, ℂ) p}
  {O : Set S} {lam : S → ℂ →L[ℝ] ℝ} {σ : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

/-- **Primitives pull back.**  A diffeomorphism that carries the area form of `g'` to that of `g`
pulls a primitive of the latter back to one of the former. -/
theorem IsAreaPrimitive.comap (hlam : IsAreaPrimitive g O lam) (hg : IsInvariantI g)
    (hg' : IsInvariantI g')
    (harea : ∀ (x : T) (v w : ℂ),
      g.inner (σ x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x w) = g'.inner x (Complex.I * v) w) :
    IsAreaPrimitive g' (σ ⁻¹' O) (CPT.formComap σ lam) := by
  have key : ∀ c : T, ∀ y ∈ (chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' (σ ⁻¹' O),
      ContDiffAt ℝ ∞ (CPT.formPullback (CPT.formComap σ lam) (chartAt ℂ c).symm) y ∧
      CPT.planarCurl (CPT.formPullback (CPT.formComap σ lam) (chartAt ℂ c).symm) y =
        chartArea g' c y := by
    rintro c y ⟨hy, hyO⟩
    set ψ := chartAt ℂ c with hψdef
    set r : ℂ → S := σ ∘ ψ.symm with hr
    set φ := chartAt ℂ (r y) with hφdef
    have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ T := IsManifold.chart_mem_maximalAtlas c
    have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas _
    have hsymm : ∀ w ∈ ψ.target, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w := fun w hw =>
      (CPT.contMDiffAt_chart_symm hψm hw).mdifferentiableAt (by simp)
    have hrs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r y :=
      (σ.contMDiff _).comp y (CPT.contMDiffAt_chart_symm hψm hy)
    have hrφ : r y ∈ φ.source := mem_chart_source ℂ (r y)
    have hev : CPT.formPullback (CPT.formComap σ lam) ψ.symm =ᶠ[𝓝 y]
        fun w => (CPT.formPullback lam φ.symm ((φ ∘ r) w)).comp (fderiv ℝ (φ ∘ r) w) := by
      filter_upwards [CPT.formPullback_eventuallyEq hφm (hrs.of_le (by norm_cast)) hrφ lam,
        ψ.open_target.mem_nhds hy] with w hw hwt
      rw [← hw]
      show ((lam (r w)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (ψ.symm w) : ℂ →L[ℝ] ℂ)).comp
        (CPT.mapJac ψ.symm w) = (lam (r w)).comp (CPT.mapJac r w)
      refine ContinuousLinearMap.ext fun ξ => congrArg (lam (r w)) ?_
      exact (ContinuousLinearMap.ext_iff.1
        (mfderiv_comp w (σ.mdifferentiable (by simp) _) (hsymm w hwt)) ξ).symm
    have hcoord : φ (r y) ∈ φ.target ∩ φ.symm ⁻¹' O :=
      ⟨φ.map_source hrφ, by rw [mem_preimage, φ.left_inv hrφ]; exact hyO⟩
    have hlamc : ContDiffAt ℝ ∞ (CPT.formPullback lam φ.symm) (φ (r y)) :=
      (hlam.contDiffOn (r y)).contDiffAt
        ((φ.isOpen_inter_preimage_symm hlam.isOpen).mem_nhds hcoord)
    have hφr : ContDiffAt ℝ ∞ (φ ∘ r) y := CPT.contDiffAt_chart_comp le_rfl hφm hrs hrφ
    have hcoef : ContDiffAt ℝ ∞ (fun w => CPT.formPullback lam φ.symm ((φ ∘ r) w)) y :=
      (show ContDiffAt ℝ ∞ (CPT.formPullback lam φ.symm) ((φ ∘ r) y) from hlamc).comp y hφr
    refine ⟨(hcoef.clm_comp (hφr.fderiv_right le_rfl)).congr_of_eventuallyEq hev, ?_⟩
    rw [CPT.planarCurl_congr hev, CPT.planarCurl_comp (hlamc.differentiableAt (by simp))
      (hφr.of_le (by norm_cast))]
    show CPT.planarCurl (CPT.formPullback lam φ.symm) (φ (r y)) *
      CPT.planeDet (fderiv ℝ (φ ∘ r) y) = chartArea g' c y
    rw [hlam.curl (r y) _ hcoord]
    have hdet : CPT.planeDet (fderiv ℝ (φ ∘ r) y) = (fderiv ℝ (φ ∘ r) y).det := by
      rw [det_eq_im_conj_mul, CPT.planeDet]
      simp [Complex.mul_im]
      ring
    have h1 := areaJacobian_eq_chartArea_mul (g := g) hg (hrs.mdifferentiableAt (by simp))
      (c := r y) hrφ
    have h2 := areaJacobian_eq_chartArea_mul (g := g') hg' (hsymm y hy) (c := c)
      (ψ.map_target hy)
    have hid : (fun w => ψ (ψ.symm w)) =ᶠ[𝓝 y] id :=
      eventuallyEq_of_mem (ψ.open_target.mem_nhds hy) fun w hw => ψ.right_inv hw
    rw [hid.fderiv_eq, ψ.right_inv hy, fderiv_id] at h2
    have hj : areaJacobian g r y = areaJacobian g' ψ.symm y := by
      have hd : ∀ ξ, derivAt r y ξ =
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (ψ.symm y) (derivAt ψ.symm y ξ)) := fun ξ =>
        ContinuousLinearMap.ext_iff.1
          (mfderiv_comp y (σ.mdifferentiable (by simp) _) (hsymm y hy)) ξ
      rw [areaJacobian, areaJacobian, hd, hd]
      exact harea _ _ _
    rw [hdet]
    refine h1.symm.trans (hj.trans (h2.trans ?_))
    rw [show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one]
  exact ⟨hlam.isOpen.preimage σ.continuous, fun c y hy => (key c y hy).1.contDiffWithinAt,
    fun c y hy => (key c y hy).2⟩

end FloerAnalysis
