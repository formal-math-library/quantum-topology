/-
The pull-back of a holomorphic differential along a holomorphic map.
-/
import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pull-backs and integrals of holomorphic differentials

* `ComplementaryLemmas.pullForm`: the pull-back along a holomorphic map, with `ComplementaryLemmas.pullForm_mem`.
* `ComplementaryLemmas.hasAbelianIntegral_unique`: the integral along a path is unique.
* `ComplementaryLemmas.hasAbelianIntegral_pullForm`: the change of variables.
-/

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ComplementaryLemmas

open RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

open scoped Classical in
/-- The pull-back of the differential `η` along `f`. -/
def pullForm (f : X → Y) (η : atlas ℂ Y → ℂ → ℂ) : atlas ℂ X → ℂ → ℂ := fun e z =>
  if z ∈ e.1.target then
    η ⟨_, chart_mem_atlas ℂ (f (e.1.symm z))⟩ (chartAt ℂ (f (e.1.symm z)) (f (e.1.symm z))) *
      deriv (chartAt ℂ (f (e.1.symm z)) ∘ f ∘ e.1.symm) z
  else 0

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
  {η : atlas ℂ Y → ℂ → ℂ} (hη : η ∈ holomorphicOneForms Y)

include hf in
/-- A holomorphic map is differentiable in all charts. -/
theorem differentiableAt_chart_comp (e : atlas ℂ X) (e' : atlas ℂ Y) {z : ℂ} (hz : z ∈ e.1.target)
    (hz' : f (e.1.symm z) ∈ e'.1.source) : DifferentiableAt ℂ (e'.1 ∘ f ∘ e.1.symm) z := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  exact (mdifferentiableAt_atlas e'.2 hz').comp z
    ((hf _).comp z (mdifferentiableAt_atlas_symm e.2 hz))

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The changes of charts are differentiable. -/
theorem differentiableAt_transition (e e' : atlas ℂ Y) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source) : DifferentiableAt ℂ (e'.1.symm.trans e.1) z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  exact differentiableAt_chart_comp (f := id) mdifferentiable_id e' e hz.1 hz.2

include hf hη in
/-- The pull-back, computed in any charts. -/
theorem pullForm_eq (e : atlas ℂ X) (e' : atlas ℂ Y) {z : ℂ} (hz : z ∈ e.1.target)
    (hz' : f (e.1.symm z) ∈ e'.1.source) :
    pullForm f η e z = η e' (e'.1 (f (e.1.symm z))) * deriv (e'.1 ∘ f ∘ e.1.symm) z := by
  set c : atlas ℂ Y := ⟨_, chart_mem_atlas ℂ (f (e.1.symm z))⟩ with hc
  have hcs : f (e.1.symm z) ∈ c.1.source := mem_chart_source ℂ _
  have hw : c.1 (f (e.1.symm z)) ∈ (c.1.symm.trans e'.1).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.1.map_source hcs, by simpa [c.1.left_inv hcs] using hz'⟩
  have h1 : pullForm f η e z = η c (c.1 (f (e.1.symm z))) * deriv (c.1 ∘ f ∘ e.1.symm) z :=
    if_pos hz
  have h2 : deriv (e'.1 ∘ f ∘ e.1.symm) z = deriv (c.1.symm.trans e'.1) (c.1 (f (e.1.symm z))) *
      deriv (c.1 ∘ f ∘ e.1.symm) z := by
    refine (EventuallyEq.deriv_eq ?_).trans
      (deriv_comp z (h₂ := c.1.symm.trans e'.1) (h := c.1 ∘ f ∘ e.1.symm)
        (differentiableAt_transition e' c hw) (differentiableAt_chart_comp hf e c hz hcs))
    have hcont : ContinuousAt (f ∘ e.1.symm) z :=
      (hf _).continuousAt.comp (e.1.continuousAt_symm hz)
    filter_upwards [hcont.preimage_mem_nhds (c.1.open_source.mem_nhds hcs)] with w hw
    exact congrArg e'.1 (c.1.left_inv hw).symm
  rw [h1, h2, ((hη e' c).2.2 _ hw)]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, c.1.left_inv hcs]
  ring

include hf hη in
/-- The pull-back of a holomorphic differential is holomorphic. -/
theorem pullForm_mem : pullForm f η ∈ holomorphicOneForms X := by
  have hloc (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target) :
      ∀ᶠ w in 𝓝 z, w ∈ e.1.target ∧ f (e.1.symm w) ∈ (chartAt ℂ (f (e.1.symm z))).source :=
    (e.1.open_target.eventually_mem hz).and (((hf _).continuousAt.comp
      (e.1.continuousAt_symm hz)).preimage_mem_nhds ((chartAt ℂ _).open_source.mem_nhds
        (mem_chart_source ℂ _)))
  refine fun e e' => ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_,
    fun z hz => if_neg hz, fun z hz => ?_⟩
  · set c : atlas ℂ Y := ⟨_, chart_mem_atlas ℂ (f (e.1.symm z))⟩
    have hcs : f (e.1.symm z) ∈ c.1.source := mem_chart_source ℂ _
    have h1 : DifferentiableAt ℂ (fun w => η c ((c.1 ∘ f ∘ e.1.symm) w) *
        deriv (c.1 ∘ f ∘ e.1.symm) w) z := by
      refine DifferentiableAt.mul ?_ ?_
      · exact (((hη c c).1 _ (c.1.map_source hcs)).differentiableAt
          (c.1.open_target.mem_nhds (c.1.map_source hcs))).comp z
            (differentiableAt_chart_comp hf e c hz hcs)
      · obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (hloc e hz)
        exact (DifferentiableOn.deriv (fun w hw => (differentiableAt_chart_comp hf e c (hU w hw).1
          (hU w hw).2).differentiableWithinAt) hUo z hzU).differentiableAt (hUo.mem_nhds hzU)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hloc e hz] with w hw
    exact pullForm_eq hf hη e c hw.1 hw.2
  · have hz' := hz
    rw [OpenPartialHomeomorph.trans_source] at hz'
    have he : e'.1.symm z ∈ e.1.source := hz'.2
    have hze : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source he
    have hs : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := e.1.left_inv he
    set c : atlas ℂ Y := ⟨_, chart_mem_atlas ℂ (f (e'.1.symm z))⟩
    have hcs : f (e'.1.symm z) ∈ c.1.source := mem_chart_source ℂ _
    rw [pullForm_eq hf hη e' c hz'.1 hcs, pullForm_eq hf hη e c hze (by rwa [hs]), hs, mul_assoc]
    congr 1
    refine (EventuallyEq.deriv_eq ?_).trans
      (deriv_comp z (h₂ := c.1 ∘ f ∘ e.1.symm) (h := e'.1.symm.trans e.1)
        (differentiableAt_chart_comp hf e c hze (by rwa [hs]))
          (differentiableAt_transition e e' hz))
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans]
    rw [e.1.left_inv hw.2]

omit [IsManifold 𝓘(ℂ) 1 Y] in
include hη in
/-- A local primitive of a holomorphic differential has the right derivative everywhere. -/
theorem deriv_eq_of_codiscreteWithin (e : atlas ℂ Y) {U : Set ℂ} (hU : IsOpen U)
    (hUe : U ⊆ e.1.target) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (h : ∀ᶠ z in codiscreteWithin U, deriv G z = η e z) {w : ℂ} (hw : w ∈ U) :
    deriv G w = η e w := by
  refine ((((hG.deriv hU).continuousOn.continuousAt
    (hU.mem_nhds hw)).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((hη e e).1.continuousOn.mono hUe).continuousAt (hU.mem_nhds hw))).1 ?_).eq_of_nhds
  filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h w hw,
    nhdsWithin_le_nhds (hU.mem_nhds hw)] with z hz hzU
  exact hz.resolve_right (not_not.2 hzU)

include hη in
/-- The integral of a holomorphic differential along a path is unique. -/
theorem hasAbelianIntegral_unique {x y : Y} (γ : Path x y) {a b : ℂ}
    (ha : HasAbelianIntegral η γ a) (hb : HasAbelianIntegral η γ b) : a = b := by
  obtain ⟨F₁, rfl, H₁⟩ := ha
  obtain ⟨F₂, rfl, H₂⟩ := hb
  have h : IsLocallyConstant fun t => F₁ t - F₂ t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨e₁, ht₁, U₁, hU₁t, hU₁, htU₁, G₁, hG₁, hGη₁, hFG₁⟩ := H₁ t
    obtain ⟨e₂, ht₂, U₂, hU₂t, hU₂, htU₂, G₂, hG₂, hGη₂, hFG₂⟩ := H₂ t
    have hW : IsOpen (U₁ ∩ (e₁.1.target ∩ e₁.1.symm ⁻¹' (e₂.1.source ∩ e₂.1 ⁻¹' U₂))) :=
      hU₁.inter (e₁.1.symm.isOpen_inter_preimage (e₂.1.isOpen_inter_preimage hU₂))
    have htW : e₁.1 (γ t) ∈ U₁ ∩ (e₁.1.target ∩ e₁.1.symm ⁻¹' (e₂.1.source ∩ e₂.1 ⁻¹' U₂)) := by
      refine ⟨htU₁, hU₁t htU₁, ?_⟩
      rw [mem_preimage, e₁.1.left_inv ht₁]
      exact ⟨ht₂, htU₂⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW _ htW
    have hK (z : ℂ) (hz : z ∈ Metric.ball (e₁.1 (γ t)) r) :
        HasDerivAt (fun z => G₁ z - G₂ ((e₁.1.symm.trans e₂.1) z)) 0 z := by
      obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := hrW hz
      have hzs : z ∈ (e₁.1.symm.trans e₂.1).source := by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hz₂, hz₃⟩
      have h1 := ((hG₁ z hz₁).differentiableAt (hU₁.mem_nhds hz₁)).hasDerivAt
      have h2 := ((hG₂ _ hz₄).differentiableAt (hU₂.mem_nhds hz₄)).hasDerivAt.comp z
        (differentiableAt_transition e₂ e₁ hzs).hasDerivAt
      refine (h1.sub h2).congr_deriv ?_
      rw [deriv_eq_of_codiscreteWithin hη e₁ hU₁ hU₁t hG₁ hGη₁ hz₁,
        deriv_eq_of_codiscreteWithin hη e₂ hU₂ hU₂t hG₂ hGη₂ hz₄, (hη e₂ e₁).2.2 z hzs]
      exact sub_self _
    obtain ⟨k, hk⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
        (fun z hz => (hK z hz).differentiableAt.differentiableWithinAt) fun z hz => (hK z hz).deriv
    have hD : ∀ᶠ s in 𝓝 t, F₁ s - F₂ s = k := by
      filter_upwards [hFG₁, hFG₂,
        γ.continuous.continuousAt.preimage_mem_nhds (e₁.1.open_source.mem_nhds ht₁),
        ((e₁.1.continuousAt ht₁).comp γ.continuous.continuousAt).preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr)] with s h1 h2 h3 h4
      rw [h1, h2, ← hk _ h4, Function.comp_apply, OpenPartialHomeomorph.coe_trans,
        Function.comp_apply, e₁.1.left_inv h3]
    filter_upwards [hD] with s hs
    rw [hs, hD.self_of_nhds]
  have := h.apply_eq_of_preconnectedSpace 1 0
  linear_combination this

include hf hη in
/-- Integrals along images of paths are integrals of the pull-back. -/
theorem hasAbelianIntegral_pullForm {x y : X} (γ : Path x y) {c : ℂ}
    (h : HasAbelianIntegral η (γ.map hf.continuous) c) :
    HasAbelianIntegral (pullForm f η) γ c := by
  obtain ⟨F, hF, H⟩ := h
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨e', ht, U, hUt, hU, htU, G, hG, hGη, hFG⟩ := H t
  let e : atlas ℂ X := ⟨_, chart_mem_atlas ℂ (γ t)⟩
  have hte : γ t ∈ e.1.source := mem_chart_source ℂ _
  have hV : IsOpen (e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (e'.1.source ∩ e'.1 ⁻¹' U))) :=
    e.1.symm.isOpen_inter_preimage ((e'.1.isOpen_inter_preimage hU).preimage hf.continuous)
  refine ⟨e, hte, _, inter_subset_left, hV, ⟨e.1.map_source hte, ?_⟩,
    G ∘ e'.1 ∘ f ∘ e.1.symm, fun z hz => ?_, ?_, ?_⟩
  · show f (e.1.symm (e.1 (γ t))) ∈ e'.1.source ∩ e'.1 ⁻¹' U
    rw [e.1.left_inv hte]
    exact ⟨ht, htU⟩
  · exact (((hG _ hz.2.2).differentiableAt (hU.mem_nhds hz.2.2)).comp z
      (differentiableAt_chart_comp hf e e' hz.1 hz.2.1)).differentiableWithinAt
  · refine mem_of_superset (self_mem_codiscreteWithin _) fun z hz => ?_
    show deriv (G ∘ e'.1 ∘ f ∘ e.1.symm) z = pullForm f η e z
    rw [pullForm_eq hf hη e e' hz.1 hz.2.1, deriv_comp z (h₂ := G)
      ((hG _ hz.2.2).differentiableAt (hU.mem_nhds hz.2.2))
      (differentiableAt_chart_comp hf e e' hz.1 hz.2.1)]
    congr 1
    exact deriv_eq_of_codiscreteWithin hη e' hU hUt hG hGη hz.2.2
  · filter_upwards [hFG, γ.continuous.continuousAt.preimage_mem_nhds
      (e.1.open_source.mem_nhds hte)] with s hs hs'
    rw [hs]
    simp only [Function.comp_apply, Path.map_coe]
    rw [e.1.left_inv hs']

end ComplementaryLemmas
