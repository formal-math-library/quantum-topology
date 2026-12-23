/-
Local primitives of a holomorphic one-form on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SphereConstant
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Local primitives of holomorphic one-forms

A one-form `ξ` on a Riemann surface is given by its coefficient `ξ t` at each point `t` in the
chart at `t`.  It is holomorphic if near every point it is `F dG` for holomorphic functions `F`,
`G`.  Such a form has local primitives, which form a primitive system.

## Main results

* `FloerAnalysis.Diag.exists_isPrimitiveSystem`: the primitives of a holomorphic form.
-/

open Filter Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The derivative of `G` at `t` in the chart at `t`. -/
def coordDeriv (G : S → ℂ) (t : S) : ℂ :=
  deriv (G ∘ (chartAt ℂ t).symm) (chartAt ℂ t t)

/-- Functions equal near a point have the same derivative there. -/
theorem coordDeriv_congr {G G' : S → ℂ} {t : S} (h : G =ᶠ[𝓝 t] G') :
    coordDeriv G t = coordDeriv G' t := by
  have hc := (chartAt ℂ t).continuousAt_symm ((chartAt ℂ t).map_source (mem_chart_source ℂ t))
  rw [← (chartAt ℂ t).left_inv (mem_chart_source ℂ t)] at h
  exact Filter.EventuallyEq.deriv_eq (h.comp_tendsto hc)

variable [IsManifold 𝓘(ℂ) ω S]

omit [IsManifold 𝓘(ℂ) ω S] in
/-- A holomorphic function read in a chart of the maximal atlas is holomorphic. -/
theorem differentiableAt_comp_symm {G : S → ℂ} {t : S} {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (ht : t ∈ c.source)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t) : DifferentiableAt ℂ (G ∘ c.symm) (c t) :=
  mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (c t)
    (by rwa [c.left_inv ht])
    ((contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source ht)).mdifferentiableAt (by simp)))

/-- The chain rule for the derivative in charts. -/
theorem coordDeriv_comp {f : ℂ → ℂ} {G : S → ℂ} {t : S} (hf : DifferentiableAt ℂ f (G t))
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t) :
    coordDeriv (f ∘ G) t = deriv f (G t) * coordDeriv G t := by
  have hG' := differentiableAt_comp_symm (IsManifold.chart_mem_maximalAtlas t)
    (mem_chart_source ℂ t) hG
  have hsymm : (chartAt ℂ t).symm (chartAt ℂ t t) = t :=
    (chartAt ℂ t).left_inv (mem_chart_source ℂ t)
  rw [coordDeriv, Function.comp_assoc, deriv_comp _ (by rwa [Function.comp_apply, hsymm]) hG',
    Function.comp_apply, hsymm, coordDeriv]

/-- The product rule for the derivative in charts. -/
theorem coordDeriv_mul {G G' : S → ℂ} {t : S} (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t)
    (hG' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' t) :
    coordDeriv (fun z => G z * G' z) t = coordDeriv G t * G' t + G t * coordDeriv G' t := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) t
  have h := deriv_mul (differentiableAt_comp_symm hc (mem_chart_source ℂ t) hG)
    (differentiableAt_comp_symm hc (mem_chart_source ℂ t) hG')
  simp only [Function.comp_apply, (chartAt ℂ t).left_inv (mem_chart_source ℂ t)] at h
  exact h

/-- The derivative of a chart of the maximal atlas in the chart at a point is not zero. -/
theorem coordDeriv_chart_ne_zero {t : S} {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (ht : t ∈ c.source) : coordDeriv c t ≠ 0 :=
  (SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) t) hc (mem_chart_source ℂ t) ht).2

/-- The derivative in charts from the derivative in another chart. -/
theorem coordDeriv_eq_mul_chart {G : S → ℂ} {t : S} {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (ht : t ∈ c.source)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t) :
    coordDeriv G t = deriv (G ∘ c.symm) (c t) * coordDeriv c t := by
  rw [← coordDeriv_comp (f := G ∘ c.symm) (differentiableAt_comp_symm hc ht hG)
    ((contMDiffAt_of_mem_maximalAtlas hc ht).mdifferentiableAt (by simp))]
  refine coordDeriv_congr ?_
  filter_upwards [c.open_source.mem_nhds ht] with z hz
  simp [c.left_inv hz]

/-- Two functions with the same derivative near a point differ by a constant near it. -/
theorem exists_eventually_eq_add {H H' : S → ℂ} {s : S}
    (h : ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H t ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H' t ∧
      coordDeriv H t = coordDeriv H' t) :
    ∃ c, ∀ᶠ t in 𝓝 s, H t = H' t + c := by
  set c := chartAt ℂ s
  have hs := mem_chart_source ℂ s
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) s
  have h' : ∀ᶠ z in 𝓝 (c s), z ∈ c.target ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (c.symm z) ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H' (c.symm z) ∧
      coordDeriv H (c.symm z) = coordDeriv H' (c.symm z) := by
    have hct := c.continuousAt_symm (c.map_source hs)
    rw [ContinuousAt, c.left_inv hs] at hct
    exact Filter.Eventually.and (c.open_target.mem_nhds (c.map_source hs)) (hct.eventually h)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h'
  refine ⟨H s - H' s, ?_⟩
  filter_upwards [(c.continuousAt hs).eventually (Metric.ball_mem_nhds _ hε),
    c.open_source.mem_nhds hs] with t ht hts
  have hd : ∀ z ∈ Metric.ball (c s) ε, DifferentiableAt ℂ (H ∘ c.symm) z ∧
      DifferentiableAt ℂ (H' ∘ c.symm) z ∧ deriv (H ∘ c.symm - H' ∘ c.symm) z = 0 := by
    intro z hz
    obtain ⟨hzt, h1, h2, h3⟩ := hball z hz
    have hzs := c.map_target hzt
    have d1 := differentiableAt_comp_symm hc hzs h1
    have d2 := differentiableAt_comp_symm hc hzs h2
    rw [coordDeriv_eq_mul_chart hc hzs h1, coordDeriv_eq_mul_chart hc hzs h2] at h3
    rw [c.right_inv hzt] at d1 d2 h3
    refine ⟨d1, d2, ?_⟩
    rw [deriv_sub d1 d2, mul_right_cancel₀ (coordDeriv_chart_ne_zero hc hzs) h3, sub_self]
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (c s) ε).isPreconnected
    (fun z hz => ((hd z hz).1.sub (hd z hz).2.1).differentiableWithinAt)
    (fun z hz => (hd z hz).2.2) ht (Metric.mem_ball_self hε)
  simp only [Pi.sub_apply, Function.comp_apply, c.left_inv hs, c.left_inv hts] at this
  rw [← this]
  ring

/-- A form that is `F dG` near `s` with holomorphic `F`, `G` has a primitive near `s`. -/
theorem exists_primitive {ξ : S → ℂ} {s : S} {F G : S → ℂ}
    (h : ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F t ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t ∧
      ξ t = F t * coordDeriv G t) :
    ∃ H : S → ℂ, ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H t ∧ coordDeriv H t = ξ t := by
  set c := chartAt ℂ s
  have hs := mem_chart_source ℂ s
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) s
  have h' : ∀ᶠ z in 𝓝 (c s), z ∈ c.target ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (c.symm z) ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (c.symm z) ∧
      ξ (c.symm z) = F (c.symm z) * coordDeriv G (c.symm z) := by
    have hct := c.continuousAt_symm (c.map_source hs)
    rw [ContinuousAt, c.left_inv hs] at hct
    exact Filter.Eventually.and (c.open_target.mem_nhds (c.map_source hs)) (hct.eventually h)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h'
  have hG : DifferentiableOn ℂ (G ∘ c.symm) (Metric.ball (c s) ε) := fun z hz => by
    obtain ⟨hzt, -, h2, -⟩ := hball z hz
    have := differentiableAt_comp_symm hc (c.map_target hzt) h2
    rw [c.right_inv hzt] at this
    exact this.differentiableWithinAt
  have hF : DifferentiableOn ℂ (F ∘ c.symm) (Metric.ball (c s) ε) := fun z hz => by
    obtain ⟨hzt, h1, -, -⟩ := hball z hz
    have := differentiableAt_comp_symm hc (c.map_target hzt) h1
    rw [c.right_inv hzt] at this
    exact this.differentiableWithinAt
  have hd : DifferentiableOn ℂ (fun z => F (c.symm z) * deriv (G ∘ c.symm) z)
      (Metric.ball (c s) ε) := hF.mul (hG.deriv Metric.isOpen_ball)
  obtain ⟨P, hP⟩ := hd.isExactOn_ball
  refine ⟨P ∘ c, ?_⟩
  filter_upwards [(c.continuousAt hs).eventually (Metric.ball_mem_nhds _ hε),
    c.open_source.mem_nhds hs] with t ht hts
  obtain ⟨-, -, hGt, hξ⟩ := hball _ ht
  have hcd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c t :=
    (contMDiffAt_of_mem_maximalAtlas hc hts).mdifferentiableAt (by simp)
  refine ⟨(mdifferentiableAt_iff_differentiableAt.2 (hP _ ht).differentiableAt).comp t hcd, ?_⟩
  rw [c.left_inv hts] at hGt hξ
  rw [coordDeriv_comp (hP _ ht).differentiableAt hcd, (hP _ ht).deriv]
  simp only [c.left_inv hts]
  rw [hξ, coordDeriv_eq_mul_chart hc hts hGt]
  ring

/-- A holomorphic one-form has a system of local primitives. -/
theorem exists_isPrimitiveSystem {ξ : S → ℂ}
    (hξ : ∀ s, ∃ F G : S → ℂ, ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F t ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G t ∧ ξ t = F t * coordDeriv G t) :
    ∃ h : S → S → ℂ, IsPrimitiveSystem h ∧ ∀ s, coordDeriv (h s) s = ξ s := by
  have hH : ∀ s, ∃ H : S → ℂ, ∀ᶠ t in 𝓝 s,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H t ∧ coordDeriv H t = ξ t := fun s => by
    obtain ⟨F, G, h⟩ := hξ s
    exact exists_primitive h
  choose h hh using hH
  refine ⟨h, fun x => ?_, fun s => (hh s).self_of_nhds.2⟩
  filter_upwards [eventually_eventually_nhds.2 (hh x)] with y hy
  refine ⟨hy.self_of_nhds.1, exists_eventually_eq_add ?_⟩
  filter_upwards [hh y, hy] with t h1 h2
  exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩

end FloerAnalysis.Diag
