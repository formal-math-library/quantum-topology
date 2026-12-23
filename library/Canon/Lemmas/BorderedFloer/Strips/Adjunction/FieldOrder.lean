/-
The order of the component of a field at a zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The degree of a field is an order

At an isolated zero the component of a continuous field in any chart has the degree of the field
as its order.  So along a map that takes the value of the zero with some order the component has
the product of the two as its order.

## Main results

* `BorderedFloer.Strips.Adjunction.hasOrder_component`: in every chart.
* `BorderedFloer.Strips.Adjunction.hasOrder_component_comp`: along a map.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField SymmetricProductSpace

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {V : S → ℂ}
  {φ : OpenPartialHomeomorph S ℂ} {b : S}

/-- In every chart a field has a zero component exactly where it vanishes. -/
theorem component_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source)
    (hV : V p ≠ 0) : component V φ p ≠ 0 :=
  mul_ne_zero (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas p) hφ (mem_chart_source ℂ p) hp).2 hV

/-- **The degree is the order in every chart.** -/
theorem hasOrder_component (hV : IsContinuousField V) (hb : ∀ᶠ p in 𝓝[≠] b, V p ≠ 0)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hbφ : b ∈ φ.source) :
    HasOrder (fun z => component V φ (φ.symm z)) (φ b) (fieldDegree V b) := by
  classical
  set χ := chartAt ℂ b
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas b
  have hbχ : b ∈ χ.source := mem_chart_source ℂ b
  have htend : Tendsto χ.symm (𝓝[≠] χ b) (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (χ.continuousAt_symm (χ.map_source hbχ)).tendsto
      rw [χ.left_inv hbχ] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hbχ)),
        self_mem_nhdsWithin] with z hz hne he
      exact hne (by rw [mem_singleton_iff, ← χ.right_inv hz, he])
  obtain ⟨d, hd⟩ : ∃ d, HasOrder (fun z => component V χ (χ.symm z)) (χ b) d := by
    refine exists_hasOrder ?_
    filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hbχ)),
      htend.eventually hb] with z hz hz'
    exact ⟨((hV χ hχ).continuousAt (χ.open_source.mem_nhds (χ.map_target hz))).comp
      (χ.continuousAt_symm hz), component_ne_zero hχ (χ.map_target hz) hz'⟩
  have hdeg : d = fieldDegree V b := by
    have he := hd.eventually_hasWinding
    rw [fieldDegree, dif_pos ⟨d, he⟩]
    exact hd.eq_of_eventually_hasWinding
      (Classical.choose_spec (p := fun d : ℤ => ∀ᶠ ε : ℝ in 𝓝[>] 0,
        HeegaardFloer.ModelDisk.HasWinding (fun z =>
          component V χ (χ.symm (χ b + (ε : ℂ) * z))) d) ⟨d, he⟩)
  rw [← hdeg]
  -- the change of charts
  set f : ℂ → ℂ := χ ∘ φ.symm
  have hf0 : f (φ b) = χ b := by simp only [f, Function.comp_apply, φ.left_inv hbφ]
  have hev : ∀ᶠ z in 𝓝 (φ b), z ∈ φ.target ∧ φ.symm z ∈ χ.source :=
    (eventually_mem_set.2 (φ.open_target.mem_nhds (φ.map_source hbφ))).and
      ((φ.continuousAt_symm (φ.map_source hbφ)).eventually_mem
        (χ.open_source.mem_nhds (by rwa [φ.left_inv hbφ])))
  obtain ⟨hfd, hf1⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hχ hbφ hbχ
  have hord : HasOrder (fun z => f z - χ b) (φ b) 1 := by
    refine hasOrder_of_hasFDerivAt
      (hfd.hasDerivAt.complexToReal_fderiv.sub_const (χ b)) (by rw [hf0, sub_self]) ?_ ?_
    · rw [HeegaardFloer.ModelDisk.clm_det_smul]
      exact mul_pos (Complex.normSq_pos.2 hf1) (by simp [ContinuousLinearMap.det])
    · filter_upwards [nhdsWithin_le_nhds hev] with z hz
      exact ((χ.continuousAt hz.2).comp (φ.continuousAt_symm hz.1)).sub continuousAt_const
  have hcomp := hd.comp hord ((show Tendsto f (𝓝 (φ b))
    (𝓝 (f (φ b))) from hfd.continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds |>.trans (by rw [hf0]))
  set σ : ℂ → ℂ := fun z => chartSlope χ φ (φ.symm z) (φ.symm z)
  have hσc : ∀ᶠ z in 𝓝 (φ b), ContinuousAt σ z := by
    filter_upwards [hev] with z ⟨hz1, hz2⟩
    exact (((continuousOn_chartSlope hχ hφ).continuousAt
      (((χ.open_source.inter φ.open_source).prod (χ.open_source.inter φ.open_source)).mem_nhds
        ⟨⟨hz2, φ.map_target hz1⟩, ⟨hz2, φ.map_target hz1⟩⟩)).comp
      (f := fun z => (φ.symm z, φ.symm z))
        ((φ.continuousAt_symm hz1).prodMk (φ.continuousAt_symm hz1)) :)
  have hσ0 : σ (φ b) ≠ 0 := by
    simp only [σ, φ.left_inv hbφ]
    exact chartSlope_ne_zero hχ hφ hbχ hbφ hbχ hbφ
  have h1 := (hasOrder_zero_of_ne hσc hσ0).mul hcomp
  rw [mul_one, zero_add] at h1
  refine h1.congr ?_
  filter_upwards [nhdsWithin_le_nhds hev] with z hz
  simp only [σ, f, Function.comp_apply, χ.left_inv hz.2, chartSlope_self]
  exact component_change hχ hφ V hz.2 (φ.map_target hz.1)

/-- **Along a map.**  The orders multiply. -/
theorem hasOrder_component_comp (hV : IsContinuousField V) (hb : ∀ᶠ p in 𝓝[≠] b, V p ≠ 0)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hbφ : b ∈ φ.source) {U : ℂ → S} {z₀ : ℂ}
    (hU : ContinuousAt U z₀) (hUb : U z₀ = b) {l : ℤ}
    (hl : HasOrder (fun z => φ (U z) - φ b) z₀ l) :
    HasOrder (fun z => component V φ (U z)) z₀ (fieldDegree V b * l) := by
  have ht : Tendsto (fun z => φ (U z)) (𝓝[≠] z₀) (𝓝 (φ b)) :=
    ((show ContinuousAt (fun z => φ (U z)) z₀ from
      (φ.continuousAt (hUb.symm ▸ hbφ)).comp hU).tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [hUb])
  refine ((hasOrder_component hV hb hφ hbφ).comp hl ht).congr ?_
  filter_upwards [nhdsWithin_le_nhds (hU.eventually_mem (φ.open_source.mem_nhds
    (hUb.symm ▸ hbφ)))] with z hz
  rw [φ.left_inv hz]

end BorderedFloer.Strips.Adjunction
