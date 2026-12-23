/-
Quartic sections pulled back along local biholomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.Stab.DiscReplace
import Canon.Lemmas.FloerAnalysis.Stab.QuarticTransport
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pulled back sections

A local biholomorphism `π` pulls a section of the fourth power of the tangent lines back to one.
Its zeros lie over those of the section and have the same signs, and it fits the lift of a curve
as the section fits the curve.  So the index of a class of discs upstairs can be read from the
zeros of a section downstairs, though the surface upstairs is not closed and has no section of its
own.

## Main definitions and results

* `FloerAnalysis.IND.pullSection`: the pulled back section.
* `FloerAnalysis.IND.continuousOn_quarticComponent_pullSection`, `pullSection_eq_zero_iff`,
  `exists_hasFDerivAt_pullSection`: it is a section with the same zeros and signs.
* `FloerAnalysis.IND.velocity_comp`, `pullSection_apply_curve`: it fits lifted curves.
-/

noncomputable section

namespace FloerAnalysis.IND

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily Stab
open scoped Manifold ContDiff Topology

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- The derivative of `π` in the holomorphic charts at a point and at its image. -/
def chartDeriv (π : T → S) (z : T) : ℂ :=
  deriv (chartAt ℂ (π z) ∘ π ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)

/-- The section pulled back along `π`, in the chart at each point. -/
def pullSection (π : T → S) (σ : S → ℂ) (z : T) : ℂ :=
  σ (π z) / chartDeriv π z ^ 4

variable [RiemannSurface S] [RiemannSurface T] {π : T → S}

omit [RiemannSurface S] [RiemannSurface T] in
/-- A local biholomorphism is a partial homeomorphism near each point, holomorphic both ways. -/
theorem exists_sheet (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π) (z : T) :
    ∃ e : OpenPartialHomeomorph T S, z ∈ e.source ∧ EqOn π e e.source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target := by
  obtain ⟨Φ, hz, heq⟩ := hπ z
  exact ⟨Φ.toOpenPartialHomeomorph, hz, heq, Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun⟩

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π)
include hπ

/-- The derivative in the charts is that of a change of charts, and does not vanish. -/
theorem hasDerivAt_chartDeriv (z : T) :
    HasDerivAt (chartAt ℂ (π z) ∘ π ∘ (chartAt ℂ z).symm) (chartDeriv π z) (chartAt ℂ z z) ∧
      chartDeriv π z ≠ 0 := by
  obtain ⟨e, hz, heq, he, he'⟩ := exists_sheet hπ z
  set c := chartAt ℂ z
  set φ := e ≫ₕ chartAt ℂ (π z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T :=
    trans_chart_mem_maximalAtlas he he' (IsManifold.chart_mem_maximalAtlas _)
  have hzφ : z ∈ φ.source := ⟨hz, by
    show e z ∈ (chartAt ℂ (π z)).source
    rw [← heq hz]; exact mem_chart_source ℂ _⟩
  have hev : (chartAt ℂ (π z) ∘ π ∘ c.symm) =ᶠ[𝓝 (c z)] (φ ∘ c.symm) := by
    have hmem : ∀ᶠ w in 𝓝 (c z), c.symm w ∈ e.source :=
      (c.continuousAt_symm (c.map_source (mem_chart_source ℂ z))).preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [c.left_inv (mem_chart_source ℂ z)]))
    filter_upwards [hmem] with w hw
    simp [φ, heq hw]
  have h := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas z) hφ
    (mem_chart_source ℂ z) hzφ).hasDerivAt
  have hD : chartDeriv π z = deriv (φ ∘ c.symm) (c z) := hev.deriv_eq
  rw [hD]
  exact ⟨h.congr_of_eventuallyEq hev, ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas z) hφ (mem_chart_source ℂ z) hzφ⟩

omit hπ in
/-- On a sheet the pulled back section is the section carried along the sheet. -/
theorem pullSection_eq_carried {e : OpenPartialHomeomorph T S} (heq : EqOn π e e.source)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (σ : S → ℂ) {p : T} (hp : p ∈ e.source) :
    pullSection π σ p = quarticComponent σ (e.symm ≫ₕ chartAt ℂ p) (π p) := by
  set c := chartAt ℂ p
  set d := chartAt ℂ (π p)
  set φ := e ≫ₕ d
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T :=
    trans_chart_mem_maximalAtlas he he' (IsManifold.chart_mem_maximalAtlas _)
  have hpφ : p ∈ φ.source := ⟨hp, by
    show e p ∈ d.source
    rw [← heq hp]; exact mem_chart_source ℂ _⟩
  have hmul := ChartChange.deriv_mul_deriv hφ hc hφ hpφ (mem_chart_source ℂ p) hpφ
  rw [ChartChange.deriv_self hpφ] at hmul
  have hD : chartDeriv π p = deriv (φ ∘ c.symm) (c p) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    have hmem : ∀ᶠ w in 𝓝 (c p), c.symm w ∈ e.source :=
      (c.continuousAt_symm (c.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [c.left_inv (mem_chart_source ℂ p)]))
    filter_upwards [hmem] with w hw
    show d (π (c.symm w)) = d (e (c.symm w))
    rw [heq hw]
  have hback : deriv ((e.symm ≫ₕ c) ∘ d.symm) (d (π p)) = deriv (c ∘ φ.symm) (φ p) := by
    have hφp : φ p = d (π p) := by simp [φ, heq hp]
    rw [hφp]
    rfl
  rw [quarticComponent, hback, pullSection, hD]
  have hne : deriv (φ ∘ c.symm) (c p) ≠ 0 :=
    ChartChange.deriv_ne_zero hc hφ (mem_chart_source ℂ p) hpφ
  rw [div_eq_iff (pow_ne_zero _ hne), mul_right_comm, ← mul_pow,
    mul_comm (deriv (c ∘ φ.symm) (φ p)), hmul, one_pow, one_mul]

/-- The pulled back section has continuous components. -/
theorem continuousOn_quarticComponent_pullSection {σ : S → ℂ}
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    {φ : OpenPartialHomeomorph T ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) :
    ContinuousOn (quarticComponent (pullSection π σ) φ) φ.source := by
  intro p hp
  obtain ⟨e, hpe, heq, he, he'⟩ := exists_sheet hπ p
  have h := continuousOn_quarticComponent_carried (e := e.symm) (τ := pullSection π σ) (σ := σ)
    he' (by simpa using he) hφ hσ (O := e.source) subset_rfl fun q hq => by
      rw [pullSection_eq_carried heq he he' σ hq, heq hq]
      rfl
  exact ((h.continuousAt ((e.open_source.inter φ.open_source).mem_nhds ⟨hpe, hp⟩))).continuousWithinAt

/-- The zeros lie over the zeros. -/
theorem pullSection_eq_zero_iff {σ : S → ℂ} {z : T} : pullSection π σ z = 0 ↔ σ (π z) = 0 := by
  rw [pullSection, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hasDerivAt_chartDeriv hπ z).2)]

/-- A zero over a simple zero is simple, of the same sign. -/
theorem exists_hasFDerivAt_pullSection {σ : S → ℂ} {z : T} (h0 : σ (π z) = 0) {s : ℝ}
    {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ (π z)) ((chartAt ℂ (π z)).symm w)) L
      (chartAt ℂ (π z) (π z))) (hs : 0 < s * L.det) :
    ∃ L' : ℂ →L[ℝ] ℂ, HasFDerivAt
      (fun w => quarticComponent (pullSection π σ) (chartAt ℂ z) ((chartAt ℂ z).symm w)) L'
        (chartAt ℂ z z) ∧ 0 < s * L'.det := by
  obtain ⟨e, hz, heq, he, he'⟩ := exists_sheet hπ z
  set c := chartAt ℂ z
  set χ := e.symm ≫ₕ c
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    trans_chart_mem_maximalAtlas he' (by simpa using he) (IsManifold.chart_mem_maximalAtlas _)
  have hez : π z = e z := heq hz
  have hzχ : π z ∈ χ.source := ⟨by rw [hez]; exact e.map_source hz, by
    show e.symm (π z) ∈ c.source
    rw [hez, e.left_inv hz]; exact mem_chart_source ℂ z⟩
  obtain ⟨L', hL', hs'⟩ := exists_hasFDerivAt_change (IsManifold.chart_mem_maximalAtlas (π z)) hχ
    (mem_chart_source ℂ (π z)) hzχ
    ((quarticComponent_eq_zero_iff (IsManifold.chart_mem_maximalAtlas _) σ
      (mem_chart_source ℂ _)).2 h0) hL hs
  have hcz : χ (π z) = c z := by simp [χ, hez, e.left_inv hz]
  rw [hcz] at hL'
  refine ⟨L', hL'.congr_of_eventuallyEq ?_, hs'⟩
  have hmem : ∀ᶠ w in 𝓝 (c z), c.symm w ∈ e.source ∧ c.symm w ∈ c.source := by
    refine Filter.Eventually.and ?_ ?_
    · exact (c.continuousAt_symm (c.map_source (mem_chart_source ℂ z))).preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [c.left_inv (mem_chart_source ℂ z)]))
    · filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ z))] with w hw
      exact c.map_target hw
  filter_upwards [hmem] with w hw
  rw [quarticComponent_carried (e := e.symm) he' (by simpa using he)
    (IsManifold.chart_mem_maximalAtlas z) (τ := pullSection π σ) (σ := σ) (p := c.symm w) hw.1 hw.2
    (by rw [pullSection_eq_carried heq he he' σ hw.1, heq hw.1]; rfl)]
  simp [χ]
  rfl

/-- The velocity of a curve is carried by the derivative. -/
theorem velocity_comp {c : Circle → T}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (t : Circle) :
    velocity (π ∘ c) t = chartDeriv π (c t) * velocity c t := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  set q := c (Circle.exp θ)
  have hcont : Continuous fun φ : ℝ => c (Circle.exp φ) := hc.continuous
  have hcomp := (hasDerivAt_chartDeriv hπ q).1.comp θ (hasDerivAt_velocity hc θ)
  have hev : ((chartAt ℂ (π q) ∘ π ∘ (chartAt ℂ q).symm) ∘
      fun φ : ℝ => chartAt ℂ q (c (Circle.exp φ))) =ᶠ[𝓝 θ]
      fun φ : ℝ => chartAt ℂ (π q) (π (c (Circle.exp φ))) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))] with φ hφ
    simp [(chartAt ℂ q).left_inv hφ]
  have h1 := (hcomp.congr_of_eventuallyEq hev.symm)
  have h2 : HasDerivAt (fun φ : ℝ => chartAt ℂ (π q) (π (c (Circle.exp θ * Circle.exp φ))))
      (chartDeriv π q * velocity c (Circle.exp θ)) 0 := by
    have := HasDerivAt.comp_const_add θ 0 (by simpa using h1)
    simpa [Circle.exp_add] using this
  exact h2.deriv

/-- The pulled back section fits a lift as the section fits the curve. -/
theorem pullSection_apply_curve {σ : S → ℂ} {c : Circle → T}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {t : Circle} {r w : ℂ}
    (h : σ (π (c t)) = r * velocity (π ∘ c) t ^ 4 * w) :
    pullSection π σ (c t) = r * velocity c t ^ 4 * w := by
  have hD := (hasDerivAt_chartDeriv hπ (c t)).2
  rw [pullSection, h, velocity_comp hπ hc t, mul_pow]
  field_simp

/-- Angles between velocities are kept. -/
theorem lineAngle_velocity_comp {c c' : Circle → T}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) {s t : Circle}
    (h : c s = c' t) :
    lineAngle (velocity (π ∘ c) s) (velocity (π ∘ c') t) =
      lineAngle (velocity c s) (velocity c' t) := by
  have hD := (hasDerivAt_chartDeriv hπ (c' t)).2
  rw [velocity_comp hπ hc, velocity_comp hπ hc', h]
  unfold lineAngle
  rw [mul_div_mul_left _ _ hD]

end FloerAnalysis.IND
