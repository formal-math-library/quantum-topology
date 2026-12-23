/-
Lemmas only: the maximum principle at the inner points of a surface.
-/
import Canon.Lemmas.BareCurves.BoundarySpeed

/-!
# The maximum principle at inner points

## Main results

* `BareCurves.eventually_eq_of_norm_le`: a function that is holomorphic near an inner point and has
  a local maximum there is constant near this point.
* `BareCurves.norm_mem_Ioo_or_eq`: functions with boundary values on two circles.
-/

open BorderedRiemannSurface Complex EuclideanHalfSpace Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {f : S → ℂ}

/-- **The maximum principle** at a point inside the surface. -/
theorem eventually_eq_of_norm_le (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S}
    (hp : p ∈ (𝓡∂ 2).interior S)
    (hi : ∀ᶠ x in 𝓝 p, partialDeriv f 0 x = I * partialDeriv f 1 x)
    (hmax : ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ ‖f p‖) : ∀ᶠ q in 𝓝 p, f q = f p := by
  let e := chartAt (EuclideanHalfSpace 2) p
  have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hz : 0 < (toComplex (e p)).im := (isInteriorPoint_iff he hpe).1 hp
  have hzt : ofComplex (toComplex (e p)) ∈ e.target := by
    rw [ofComplex_toComplex]
    exact e.map_source hpe
  have hzp : insideParam e (toComplex (e p)) = p := insideParam_toComplex hpe
  have hc : Tendsto (insideParam e) (𝓝 (toComplex (e p))) (𝓝 p) := by
    simpa only [ContinuousAt, hzp] using continuousAt_insideParam hzt
  have h1 := eventually_eq_of_isLocalMax_norm (f := f ∘ insideParam e) (c := toComplex (e p)) (by
    filter_upwards [(e.open_target.preimage continuous_ofComplex).mem_nhds hzt, hc.eventually hi,
      (isOpen_lt continuous_const continuous_im).mem_nhds hz] with z h1 h2 h3
    exact differentiableAt_comp_symm_of_turn he h3 h1 (hf.mdifferentiableAt (by simp))
      (mvfderiv_turn h2)) (by
    filter_upwards [hc.eventually hmax] with z h1
    simpa [hzp] using h1)
  have h2 : Tendsto (fun q => toComplex (e q)) (𝓝 p) (𝓝 (toComplex (e p))) :=
    continuous_toComplex.continuousAt.comp (e.continuousAt hpe)
  filter_upwards [h2.eventually h1, e.open_source.mem_nhds hpe] with q h3 h4
  simpa [insideParam_toComplex h4, hzp] using h3

/-- A function with boundary values on two circles that is holomorphic near them is strictly between
them inside the surface. -/
theorem norm_mem_Ioo_or_eq [CompactSpace S] (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : ∀ p, f p ≠ 0) {r R δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hrR : r + δ ≤ R - δ)
    (hol : ∀ p, ‖f p‖ ∉ Icc (r + δ) (R - δ) → partialDeriv f 0 p = I * partialDeriv f 1 p)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = r ∨ ‖f p‖ = R) {p : S} (hp : p ∈ (𝓡∂ 2).interior S) :
    ‖f p‖ ∈ Ioo r R ∨ ∀ q ∈ connectedComponent p, f q = f p := by
  have h1 := (norm_mem_and_speed_pos hf h0 hr hδ hrR hol hb).1
  refine or_iff_not_imp_right.2 fun hne => ?_
  have h2 := (h1 p).resolve_right hne
  have h3 : ∀ᶠ q in 𝓝 p, ‖f q‖ ∈ Icc r R := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with q hq
    refine (h1 q).resolve_right fun h => hne fun x hx => ?_
    rw [← connectedComponent_eq hq] at h
    rw [h x hx, h p mem_connectedComponent]
  have hi (q : S) (hq : ‖f q‖ ∉ Icc (r + δ) (R - δ)) :
      ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x :=
    (hf.continuous.norm.continuousAt.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds hq)).mono
      fun x hx => hol x hx
  have h4 (h : ‖f p‖ ∉ Icc (r + δ) (R - δ)) (h5 : ∀ᶠ q in 𝓝 p, f q = f p) : False :=
    hne (eq_of_eventually_eq hf (fun q hq => hi q (hq ▸ h)) h5)
  refine ⟨h2.1.lt_of_ne fun h5 => ?_, h2.2.lt_of_ne fun h5 => ?_⟩
  · have h6 : ‖f p‖ ∉ Icc (r + δ) (R - δ) := fun h => by linarith [h.1]
    refine h4 h6 ((eventually_eq_of_norm_le (f := fun p => (f p)⁻¹) (fun q =>
      ((contDiffAt_inv ℂ (h0 q)).restrict_scalars ℝ).contMDiffAt.comp q (hf q)) hp ?_ ?_).mono
        fun q hq => inv_injective hq)
    · filter_upwards [hi p h6] with x hx
      rw [partialDeriv_inv hf (h0 x), partialDeriv_inv hf (h0 x), hx]
      ring
    · filter_upwards [h3] with q hq
      rw [norm_inv, norm_inv, ← h5]
      exact inv_anti₀ hr hq.1
  · have h6 : ‖f p‖ ∉ Icc (r + δ) (R - δ) := fun h => by linarith [h.2]
    exact h4 h6 (eventually_eq_of_norm_le hf hp (hi p h6) (h3.mono fun q hq => h5 ▸ hq.2))

end BareCurves
