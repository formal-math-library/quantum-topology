/-
Quartic sections carried along biholomorphisms of open pieces.
-/
import Canon.Lemmas.FloerAnalysis.IND.SectionUnit
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Quartic sections carried along a biholomorphism

A biholomorphism of an open piece of one surface onto an open piece of another carries a section
of the fourth power of the tangent bundle: in a chart of the target its component is that of the
section in the chart pulled back to the source.

## Main results

* `FloerAnalysis.Stab.trans_chart_mem_maximalAtlas`: the pulled back chart.
* `FloerAnalysis.Stab.quarticComponent_carried`: the components of the carried section.
* `FloerAnalysis.Stab.quarticComponent_eventuallyEq`: components only see the section.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

open IND

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {e : OpenPartialHomeomorph X Y} {φ : OpenPartialHomeomorph Y ℂ}

omit [RiemannSurface Y] in
/-- A chart of the target pulled back along a biholomorphism of open pieces is a chart. -/
theorem trans_chart_mem_maximalAtlas (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) :
    e ≫ₕ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas hφ).comp (he.mono inter_subset_left) fun _ hx => hx.2)
    (he'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left) fun _ hx => hx.2)

/-- The component of a carried section in a chart of the target is the component of the section
in the pulled back chart. -/
theorem quarticComponent_carried (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {τ : Y → ℂ} {σ : X → ℂ} {p : Y}
    (hpe : p ∈ e.target) (hpφ : p ∈ φ.source)
    (h : τ p = quarticComponent σ (e ≫ₕ chartAt ℂ p) (e.symm p)) :
    quarticComponent τ φ p = quarticComponent σ (e ≫ₕ φ) (e.symm p) := by
  set ψ := chartAt ℂ p with hψ
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := IsManifold.chart_mem_maximalAtlas p
  have hx : e.symm p ∈ e.source := e.map_target hpe
  have hex : e (e.symm p) = p := e.right_inv hpe
  have h1 : e.symm p ∈ (e ≫ₕ ψ).source := ⟨hx, by
    show e (e.symm p) ∈ ψ.source; rw [hex]; exact mem_chart_source ℂ p⟩
  have h2 : e.symm p ∈ (e ≫ₕ φ).source := ⟨hx, by
    show e (e.symm p) ∈ φ.source; rwa [hex]⟩
  have key := ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas (e.symm p))
    (trans_chart_mem_maximalAtlas he he' hψm) (trans_chart_mem_maximalAtlas he he' hφ)
    (mem_chart_source ℂ (e.symm p)) h1 h2
  have heq : ((e ≫ₕ φ) ∘ (e ≫ₕ ψ).symm) =ᶠ[𝓝 (ψ p)] (φ ∘ ψ.symm) := by
    have hev : ∀ᶠ z in 𝓝 (ψ p), ψ.symm z ∈ e.target :=
      (ψ.continuousAt_symm (ψ.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
        (e.open_target.mem_nhds (by rwa [ψ.left_inv (mem_chart_source ℂ p)]))
    filter_upwards [hev] with z hz
    simp [e.right_inv hz]
  rw [show (e ≫ₕ ψ) (e.symm p) = ψ p by simp [hex], heq.deriv_eq] at key
  rw [quarticComponent, h, quarticComponent, quarticComponent, ← mul_assoc, ← mul_pow, key]

/-- A carried section has continuous components where the section does. -/
theorem continuousOn_quarticComponent_carried (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {τ : Y → ℂ} {σ : X → ℂ}
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ContinuousOn (quarticComponent σ χ) χ.source)
    {O : Set Y} (hOe : O ⊆ e.target)
    (h : ∀ p ∈ O, τ p = quarticComponent σ (e ≫ₕ chartAt ℂ p) (e.symm p)) :
    ContinuousOn (quarticComponent τ φ) (O ∩ φ.source) := by
  refine (((hσ _ (trans_chart_mem_maximalAtlas he he' hφ)).comp
    (e.continuousOn_symm.mono (inter_subset_left.trans hOe)) fun p hp =>
      ⟨e.map_target (hOe hp.1), ?_⟩)).congr fun p hp =>
        quarticComponent_carried he he' hφ (hOe hp.1) hp.2 (h p hp.1)
  show e (e.symm p) ∈ φ.source
  rw [e.right_inv (hOe hp.1)]
  exact hp.2

omit [RiemannSurface X] in
/-- Charts that agree near a point give the same component there. -/
theorem quarticComponent_congr {χ χ' : OpenPartialHomeomorph X ℂ} (σ : X → ℂ) {x : X}
    (h : ∀ᶠ y in 𝓝 x, χ y = χ' y) : quarticComponent σ χ x = quarticComponent σ χ' x := by
  set ψ := chartAt ℂ x
  have hev : (χ ∘ ψ.symm) =ᶠ[𝓝 (ψ x)] (χ' ∘ ψ.symm) := by
    have h' : ∀ᶠ z in 𝓝 (ψ x), χ (ψ.symm z) = χ' (ψ.symm z) :=
      (ψ.continuousAt_symm (ψ.map_source (mem_chart_source ℂ x))).eventually
        (by rwa [ψ.left_inv (mem_chart_source ℂ x)])
    exact h'
  rw [quarticComponent, quarticComponent, hev.deriv_eq]

/-- A component in a chart vanishes exactly with the section. -/
theorem quarticComponent_eq_zero_iff {χ : OpenPartialHomeomorph X ℂ}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (σ : X → ℂ) {x : X} (hx : x ∈ χ.source) :
    quarticComponent σ χ x = 0 ↔ σ x = 0 := by
  rw [quarticComponent, mul_eq_zero, or_iff_right (pow_ne_zero 4 (ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas x) hχ (mem_chart_source ℂ x) hx))]

omit [RiemannSurface X] [RiemannSurface Y] in
/-- A carried section has the value of the section where the chart of the target is the chart of
the source. -/
theorem carried_eq_apply {σ : X → ℂ} {x : X} (hx : x ∈ e.source)
    (h : chartAt ℂ (e x) = e.symm ≫ₕ chartAt ℂ x) :
    quarticComponent σ (e ≫ₕ chartAt ℂ (e x)) x = σ x := by
  rw [quarticComponent_congr (χ' := chartAt ℂ x) σ ?_]
  · rw [quarticComponent, ChartChange.deriv_self (mem_chart_source ℂ x), one_pow, one_mul]
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp [h, e.left_inv hy]

omit [RiemannSurface X] in
/-- Components depend only on the values near the point. -/
theorem quarticComponent_eventuallyEq {σ σ' : X → ℂ} {χ : OpenPartialHomeomorph X ℂ} {x : X}
    (h : σ =ᶠ[𝓝 x] σ') : quarticComponent σ χ =ᶠ[𝓝 x] quarticComponent σ' χ := by
  filter_upwards [h] with y hy
  rw [quarticComponent, quarticComponent, hy]

end FloerAnalysis.Stab
