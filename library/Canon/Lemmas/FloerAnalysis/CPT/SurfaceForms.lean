/-
One-forms and two-forms on a surface, read through their pullbacks to the plane.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Forms on a surface

A one-form on a surface `S` with charts in `ℂ` is a field `lam` of real linear forms on `ℂ`, read
in the preferred charts, and a two-form is its value `c` on `(1, i)` in the preferred charts.  Both
are pulled back to the plane by maps `r : ℂ → S`.  The class `IsExactOff C U c` says that the
two-form is, off `U`, the exterior derivative of a smooth one-form that vanishes on the paths in
each of the sets `C i`.

## Main results

* `FloerAnalysis.CPT.IsExactOff.add`, `IsExactOff.smul`, `IsExactOff.congr`: the module structure.
* `FloerAnalysis.CPT.isExactOff_localDensity_curl`: the forms supported in one chart.
* `FloerAnalysis.CPT.planarCurl_formPullback`: the equation along a map of class `C²`.
-/

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace FloerAnalysis.CPT

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The derivative of a map of the plane into the surface, in the preferred chart at the image. -/
def mapJac (r : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z

/-- The velocity of a path in the surface, in the preferred chart at the point. -/
def pathVel (x : ℝ → S) (t : ℝ) : ℂ :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) x t (1 : ℝ)

/-- The derivative of a function on the surface, in the preferred chart at the point. -/
def funJac (φ : S → ℂ) (p : S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p

/-- The pullback of a one-form to the plane. -/
def formPullback (lam : S → ℂ →L[ℝ] ℝ) (r : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (lam (r z)).comp (mapJac r z)

/-- The pullback of a two-form to the plane. -/
def densityPullback (c : S → ℝ) (r : ℂ → S) (z : ℂ) : ℝ :=
  c (r z) * planeDet (mapJac r z)

/-- The one-form equal to `L` in the coordinates `φ`, and to zero outside them. -/
def localForm (φ : OpenPartialHomeomorph S ℂ) (L : ℂ → ℂ →L[ℝ] ℝ) : S → ℂ →L[ℝ] ℝ :=
  φ.source.indicator fun p => (L (φ p)).comp (funJac φ p)

/-- The two-form with value `f` in the coordinates `φ`, and zero outside them. -/
def localDensity (φ : OpenPartialHomeomorph S ℂ) (f : ℂ → ℝ) : S → ℝ :=
  φ.source.indicator fun p => f (φ p) * planeDet (funJac φ p)

/-- Smoothness of a one-form: its coefficients in every smooth chart are smooth. -/
def IsSmoothForm (lam : S → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ContDiffOn ℝ ∞ (formPullback lam e.symm) e.target

/-- Smoothness of a two-form: its coefficient in every smooth chart is smooth. -/
def IsSmoothDensity (c : S → ℝ) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ContDiffOn ℝ ∞ (densityPullback c e.symm) e.target

/-- The one-form vanishes on the velocities of the paths in each `C i`. -/
def VanishesOn {ι : Type*} (C : ι → Set S) (lam : S → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ (i : ι) (x : ℝ → S) (t : ℝ), (∀ᶠ τ in 𝓝 t, x τ ∈ C i) →
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) x t →
      lam (x t) (pathVel x t) = 0

/-- Off `U` the two-form `c` is the exterior derivative of a smooth one-form that vanishes on
the sets `C i`. -/
def IsExactOff {ι : Type*} (C : ι → Set S) (U : Set S) (c : S → ℝ) : Prop :=
  ∃ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam ∧ VanishesOn C lam ∧
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ∀ z ∈ e.target, e.symm z ∉ U →
      planarCurl (formPullback lam e.symm) z = densityPullback c e.symm z

variable {φ : OpenPartialHomeomorph S ℂ} {r : ℂ → S} {z : ℂ}

/-- A chart of the maximal atlas is differentiable at the points of its source. -/
theorem mdifferentiableAt_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S}
    (hp : p ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p :=
  ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp)

/-- The inverse of a chart of the maximal atlas is smooth at the points of its target. -/
theorem contMDiffAt_chart_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hz : z ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm z :=
  (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hz)

/-- The chain rule for a chart after a map of the plane. -/
theorem funJac_comp_mapJac (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source) :
    (funJac φ (r z)).comp (mapJac r z) = fderiv ℝ (φ ∘ r) z :=
  ((mfderiv_comp z (mdifferentiableAt_chart hφ hz) hr).symm.trans
    (mfderiv_eq_fderiv (𝕜 := ℝ) (f := φ ∘ r) (x := z)))

/-- The derivatives of a chart and of its inverse are inverse to each other. -/
theorem mapJac_comp_funJac (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S}
    (hp : p ∈ φ.source) :
    (mapJac φ.symm (φ p)).comp (funJac φ p) = ContinuousLinearMap.id ℝ ℂ := by
  have h := mfderiv_comp p
    ((contMDiffAt_chart_symm hφ (φ.map_source hp)).mdifferentiableAt (by simp))
    (mdifferentiableAt_chart hφ hp)
  have he : (φ.symm ∘ φ) =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (φ.open_source.mem_nhds hp) fun q hq => φ.left_inv hq
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact h.symm

/-- A map of the plane factors through the inverse of a chart. -/
theorem mapJac_eq_comp (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source) :
    mapJac r z = (mapJac φ.symm (φ (r z))).comp (fderiv ℝ (φ ∘ r) z) := by
  rw [← funJac_comp_mapJac hφ hr hz, ← ContinuousLinearMap.comp_assoc, mapJac_comp_funJac hφ hz,
    ContinuousLinearMap.id_comp]

/-- The pullback of a one-form by a map of the plane, through a chart. -/
theorem formPullback_eq_comp (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source)
    (lam : S → ℂ →L[ℝ] ℝ) :
    formPullback lam r z =
      (formPullback lam φ.symm (φ (r z))).comp (fderiv ℝ (φ ∘ r) z) := by
  simp only [formPullback, φ.left_inv hz, mapJac_eq_comp hφ hr hz, ContinuousLinearMap.comp_assoc]

/-- The pullback of a two-form by a map of the plane, through a chart. -/
theorem densityPullback_eq_mul (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source) (c : S → ℝ) :
    densityPullback c r z =
      densityPullback c φ.symm (φ (r z)) * planeDet (fderiv ℝ (φ ∘ r) z) := by
  simp only [densityPullback, φ.left_inv hz, mapJac_eq_comp hφ hr hz, planeDet_comp]
  ring

/-- A chart read along a smooth map of the plane is smooth. -/
theorem contDiffAt_chart_comp {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n r z) (hz : r z ∈ φ.source) :
    ContDiffAt ℝ n (φ ∘ r) z :=
  contMDiffAt_iff_contDiffAt.1
    ((((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hz)).of_le hn).comp z hr)

/-- The pullback of a smooth one-form is near a point the pullback of its coefficients in a chart
by the coordinates of the map. -/
theorem formPullback_eventuallyEq [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 r z) (hz : r z ∈ φ.source) (lam : S → ℂ →L[ℝ] ℝ) :
    formPullback lam r =ᶠ[𝓝 z]
      fun w => (formPullback lam φ.symm ((φ ∘ r) w)).comp (fderiv ℝ (φ ∘ r) w) := by
  filter_upwards [hr.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hz),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hr] with w hw hrw
  exact formPullback_eq_comp hφ (hrw.mdifferentiableAt (by norm_num)) hw lam

/-- The exterior derivative of the pullback of a smooth one-form by a map of class `C²`, through
a chart. -/
theorem planarCurl_formPullback_eq_mul [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 r z) (hz : r z ∈ φ.source) {lam : S → ℂ →L[ℝ] ℝ}
    (hlam : IsSmoothForm lam) :
    planarCurl (formPullback lam r) z =
      planarCurl (formPullback lam φ.symm) (φ (r z)) * planeDet (fderiv ℝ (φ ∘ r) z) := by
  rw [planarCurl_congr (formPullback_eventuallyEq hφ hr hz lam)]
  exact planarCurl_comp
    ((((hlam φ hφ).contDiffAt (φ.open_target.mem_nhds (φ.map_source hz))).differentiableAt
      (by simp)))
    (contDiffAt_chart_comp (by norm_cast) hφ hr hz)

/-- The equation of an exact two-form holds along every map of class `C²` off `U`. -/
theorem planarCurl_formPullback [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U : Set S} {lam : S → ℂ →L[ℝ] ℝ} {c : S → ℝ}
    (hlam : IsSmoothForm lam)
    (heq : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ∀ z ∈ e.target, e.symm z ∉ U →
      planarCurl (formPullback lam e.symm) z = densityPullback c e.symm z)
    (hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 r z) (hU : r z ∉ U) :
    planarCurl (formPullback lam r) z = densityPullback c r z := by
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (r z)
  have hz : r z ∈ (chartAt ℂ (r z)).source := mem_chart_source ℂ (r z)
  rw [planarCurl_formPullback_eq_mul hφ hr hz hlam,
    densityPullback_eq_mul hφ (hr.mdifferentiableAt (by norm_num)) hz c,
    heq _ hφ _ ((chartAt ℂ (r z)).map_source hz)
      (by rwa [(chartAt ℂ (r z)).left_inv hz])]

/-- A smooth one-form pulled back by a smooth map is smooth. -/
theorem IsSmoothForm.contDiffAt_formPullback [IsManifold 𝓘(ℝ, ℂ) ∞ S] {lam : S → ℂ →L[ℝ] ℝ} (hlam : IsSmoothForm lam)
    (hr : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r w) :
    ContDiffAt ℝ ∞ (formPullback lam r) z := by
  have hrz := hr.self_of_nhds
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (r z)
  have hz : r z ∈ (chartAt ℂ (r z)).source := mem_chart_source ℂ (r z)
  have hT : ContDiffAt ℝ ∞ (chartAt ℂ (r z) ∘ r) z := contDiffAt_chart_comp le_rfl hφ hrz hz
  have hL0 : ContDiffAt ℝ ∞ (formPullback lam (chartAt ℂ (r z)).symm) (chartAt ℂ (r z) (r z)) :=
    (hlam _ hφ).contDiffAt ((chartAt ℂ (r z)).open_target.mem_nhds
      ((chartAt ℂ (r z)).map_source hz))
  have hL : ContDiffAt ℝ ∞
      (fun w => formPullback lam (chartAt ℂ (r z)).symm ((chartAt ℂ (r z) ∘ r) w)) z :=
    hL0.fun_comp z hT
  exact (hL.clm_comp (hT.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq
    (formPullback_eventuallyEq hφ (hrz.of_le (by norm_cast)) hz lam)

omit [ChartedSpace ℂ S] in
/-- Near a point whose image misses the closed set outside which a local form is zero, its
pullback is zero. -/
theorem eventually_notMem_image [T2Space S] {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ φ.target)
    (hr : ContinuousAt r z) (hz : r z ∉ φ.source) : ∀ᶠ w in 𝓝 z, r w ∉ φ.symm '' K := by
  refine hr.preimage_mem_nhds (((hK.image_of_continuousOn
    (φ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl).mem_nhds ?_)
  rintro ⟨k, hk, hkz⟩
  exact hz (hkz ▸ φ.map_target (hKt hk))

/-- A local form is zero off the image of the set outside which its coefficients vanish. -/
theorem localForm_eq_zero {K : Set ℂ} {L : ℂ → ℂ →L[ℝ] ℝ} (hL : ∀ w ∉ K, L w = 0) {p : S}
    (hp : p ∉ φ.symm '' K) : localForm φ L p = 0 := by
  by_cases hps : p ∈ φ.source
  · rw [localForm, indicator_of_mem hps, hL _ fun h => hp ⟨_, h, φ.left_inv hps⟩]
    simp
  · simp [localForm, indicator_of_notMem hps]

/-- A local two-form is zero off the image of the set outside which its coefficient vanishes. -/
theorem localDensity_eq_zero {K : Set ℂ} {f : ℂ → ℝ} (hf : ∀ w ∉ K, f w = 0) {p : S}
    (hp : p ∉ φ.symm '' K) : localDensity φ f p = 0 := by
  by_cases hps : p ∈ φ.source
  · rw [localDensity, indicator_of_mem hps, hf _ fun h => hp ⟨_, h, φ.left_inv hps⟩]
    simp
  · simp [localDensity, indicator_of_notMem hps]

/-- The pullback of a local two-form in its coordinates. -/
theorem densityPullback_localDensity (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source) (f : ℂ → ℝ) :
    densityPullback (localDensity φ f) r z = f (φ (r z)) * planeDet (fderiv ℝ (φ ∘ r) z) := by
  rw [densityPullback, localDensity, indicator_of_mem hz, mul_assoc, ← planeDet_comp,
    funJac_comp_mapJac hφ hr hz]

/-- The pullback of a local one-form in its coordinates. -/
theorem formPullback_localForm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z) (hz : r z ∈ φ.source) (L : ℂ → ℂ →L[ℝ] ℝ) :
    formPullback (localForm φ L) r z = (L (φ (r z))).comp (fderiv ℝ (φ ∘ r) z) := by
  rw [formPullback, localForm, indicator_of_mem hz, ContinuousLinearMap.comp_assoc,
    funJac_comp_mapJac hφ hr hz]

variable [T2Space S]

/-- A local two-form with smooth compactly supported coefficient is smooth. -/
theorem isSmoothDensity_localDensity (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ φ.target) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ w ∉ K, f w = 0) : IsSmoothDensity (localDensity φ f) := by
  intro e he z hz
  have hes := contMDiffAt_chart_symm he hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hps : e.symm z ∈ φ.source
  · have hT : ContDiffAt ℝ ∞ (φ ∘ e.symm) z := contDiffAt_chart_comp le_rfl hφ hes hps
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ (φ ∘ e.symm)) z := hT.fderiv_right (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun w => planeDet (fderiv ℝ (φ ∘ e.symm) w)) z := by
      have hv : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun w => fderiv ℝ (φ ∘ e.symm) w v) z :=
        fun v => hD.clm_apply contDiffAt_const
      exact (((Complex.reCLM.contDiff.contDiffAt.comp z (hv 1)).mul
        (Complex.imCLM.contDiff.contDiffAt.comp z (hv Complex.I))).sub
        ((Complex.imCLM.contDiff.contDiffAt.comp z (hv 1)).mul
          (Complex.reCLM.contDiff.contDiffAt.comp z (hv Complex.I))))
    refine ((hf.contDiffAt.comp z hT).mul h1).congr_of_eventuallyEq ?_
    filter_upwards [hes.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hps),
      e.open_target.mem_nhds hz] with w hw hwt
    exact densityPullback_localDensity hφ
      ((contMDiffAt_chart_symm he hwt).mdifferentiableAt (by simp)) hw f
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_notMem_image hK hKt hes.continuousAt hps] with w hw
    simp [densityPullback, localDensity_eq_zero hf0 hw]

/-- A compactly supported one-form in a chart with exterior derivative `f` makes the local
two-form with coefficient `f` exact, if it vanishes on the traces of the sets `C i`. -/
theorem isExactOff_localDensity_curl {ι : Type*} {C : ι → Set S} (U : Set S)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ φ.target) {L : ℂ → ℂ →L[ℝ] ℝ}
    (hL : ContDiff ℝ ∞ L) (hL0 : ∀ w ∉ K, L w = 0)
    (hC : ∀ i, ∀ q ∈ φ.source, q ∈ C i → (φ q).im = 0 ∧ L (φ q) 1 = 0) :
    IsExactOff C U (localDensity φ (planarCurl L)) := by
  have hcurl0 : ∀ w ∉ K, planarCurl L w = 0 := fun w hw =>
    planarCurl_of_eventuallyEq_zero
      (eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hw) hL0)
  have hzero : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ∀ z ∈ e.target,
      e.symm z ∉ φ.source → formPullback (localForm φ L) e.symm =ᶠ[𝓝 z] 0 := by
    intro e he z hz hps
    filter_upwards [eventually_notMem_image hK hKt
      (contMDiffAt_chart_symm he hz).continuousAt hps] with w hw
    simp [formPullback, localForm_eq_zero hL0 hw]
  have hcomp : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, ∀ z ∈ e.target,
      e.symm z ∈ φ.source → formPullback (localForm φ L) e.symm =ᶠ[𝓝 z]
        fun w => (L ((φ ∘ e.symm) w)).comp (fderiv ℝ (φ ∘ e.symm) w) := by
    intro e he z hz hps
    filter_upwards [(contMDiffAt_chart_symm he hz).continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hps), e.open_target.mem_nhds hz] with w hw hwt
    exact formPullback_localForm hφ
      ((contMDiffAt_chart_symm he hwt).mdifferentiableAt (by simp)) hw L
  refine ⟨localForm φ L, fun e he z hz => ?_, fun i x t hx hd => ?_, fun e he z hz _ => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    by_cases hps : e.symm z ∈ φ.source
    · have hT : ContDiffAt ℝ ∞ (φ ∘ e.symm) z :=
        contDiffAt_chart_comp le_rfl hφ (contMDiffAt_chart_symm he hz) hps
      exact ((hL.contDiffAt.comp z hT).clm_comp
        (hT.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq (hcomp e he z hz hps)
    · exact (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq (hzero e he z hz hps)
  · by_cases hps : x t ∈ φ.source
    · have him : (fun τ => (φ (x τ)).im) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hx, hd.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hps)]
          with τ h1 h2
        exact (hC i _ h2 h1).1
      have hφx : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (φ ∘ x) t :=
        (mdifferentiableAt_chart hφ hps).comp t hd
      have hder : fderiv ℝ (φ ∘ x) t 1 =
          funJac φ (x t) (pathVel x t) := by
        have h := mfderiv_comp t (mdifferentiableAt_chart hφ hps) hd
        rw [mfderiv_eq_fderiv] at h
        exact congrArg (fun D : ℝ →L[ℝ] ℂ => D 1) h
      have hd' : DifferentiableAt ℝ (φ ∘ x) t := mdifferentiableAt_iff_differentiableAt.1 hφx
      have hreal : (fderiv ℝ (φ ∘ x) t 1).im = 0 := by
        have h1 : fderiv ℝ (fun τ => (φ (x τ)).im) t = 0 := by
          rw [him.fderiv_eq (𝕜 := ℝ)]
          simp
        have h2 : fderiv ℝ (Complex.imCLM ∘ (φ ∘ x)) t =
            Complex.imCLM.comp (fderiv ℝ (φ ∘ x) t) :=
          (Complex.imCLM.hasFDerivAt.comp t hd'.hasFDerivAt).fderiv
        rw [show (Complex.imCLM ∘ (φ ∘ x)) = fun τ => (φ (x τ)).im from rfl, h1] at h2
        exact (congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) h2).symm
      rw [localForm, indicator_of_mem hps, ContinuousLinearMap.comp_apply, ← hder,
        apply_eq_re_im (L (φ (x t))), hreal, (hC i _ hps hx.self_of_nhds).2]
      simp
    · simp [localForm, indicator_of_notMem hps]
  · have hd := (contMDiffAt_chart_symm he hz).mdifferentiableAt (by simp)
    by_cases hps : e.symm z ∈ φ.source
    · rw [planarCurl_congr (hcomp e he z hz hps), densityPullback_localDensity hφ hd hps]
      exact planarCurl_comp (hL.differentiable (by simp) _)
        ((contDiffAt_chart_comp le_rfl hφ (contMDiffAt_chart_symm he hz) hps).of_le
          (by norm_cast))
    · rw [planarCurl_of_eventuallyEq_zero (hzero e he z hz hps)]
      simp [densityPullback, localDensity, indicator_of_notMem hps]

omit [T2Space S]

namespace IsExactOff

variable {ι : Type*} {C : ι → Set S} {U : Set S} {c c' : S → ℝ}

/-- Two-forms agreeing off `U` are exact off `U` together. -/
theorem congr (h : IsExactOff C U c) (he : ∀ p ∉ U, c p = c' p) : IsExactOff C U c' := by
  obtain ⟨lam, h1, h2, h3⟩ := h
  refine ⟨lam, h1, h2, fun e he' z hz hU => ?_⟩
  rw [h3 e he' z hz hU, densityPullback, densityPullback, he _ hU]

/-- The zero two-form is exact. -/
theorem zero : IsExactOff C U (0 : S → ℝ) := by
  refine ⟨0, fun e _ => ?_, fun _ _ _ _ _ => rfl, fun e _ z _ _ => ?_⟩
  · rw [show formPullback (0 : S → ℂ →L[ℝ] ℝ) e.symm = 0 by ext; simp [formPullback]]
    exact contDiffOn_const
  · rw [planarCurl_of_eventuallyEq_zero
      (Eventually.of_forall fun w => by simp [formPullback])]
    simp [densityPullback]

/-- Sums of exact two-forms are exact. -/
theorem add (h : IsExactOff C U c) (h' : IsExactOff C U c') : IsExactOff C U (c + c') := by
  obtain ⟨lam, h1, h2, h3⟩ := h
  obtain ⟨mu, k1, k2, k3⟩ := h'
  have hp : ∀ r : ℂ → S, formPullback (lam + mu) r =
      fun w => formPullback lam r w + formPullback mu r w := fun r => by
    funext w; simp [formPullback, ContinuousLinearMap.add_comp]
  refine ⟨lam + mu, fun e he => ?_, fun i x t hx hd => ?_, fun e he z hz hU => ?_⟩
  · rw [hp]
    exact (h1 e he).add (k1 e he)
  · simp [h2 i x t hx hd, k2 i x t hx hd]
  · rw [hp, planarCurl_add
      (((h1 e he).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
      (((k1 e he).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)),
      h3 e he z hz hU, k3 e he z hz hU]
    simp [densityPullback, add_mul]

/-- Constant multiples of exact two-forms are exact. -/
theorem smul (h : IsExactOff C U c) (a : ℝ) : IsExactOff C U (a • c) := by
  obtain ⟨lam, h1, h2, h3⟩ := h
  have hp : ∀ r : ℂ → S, formPullback (a • lam) r = fun w => a • formPullback lam r w := fun r => by
    funext w; simp [formPullback]
  refine ⟨a • lam, fun e he => ?_, fun i x t hx hd => ?_, fun e he z hz hU => ?_⟩
  · rw [hp]
    exact (h1 e he).const_smul a
  · simp [h2 i x t hx hd]
  · rw [hp, planarCurl_smul
      (((h1 e he).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)),
      h3 e he z hz hU]
    simp [densityPullback, mul_assoc]

/-- Finite sums of exact two-forms are exact. -/
theorem sum {κ : Type*} (s : Finset κ) {cs : κ → S → ℝ}
    (h : ∀ k ∈ s, IsExactOff C U (cs k)) : IsExactOff C U (∑ k ∈ s, cs k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (C := C) (U := U))
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end IsExactOff

end FloerAnalysis.CPT
