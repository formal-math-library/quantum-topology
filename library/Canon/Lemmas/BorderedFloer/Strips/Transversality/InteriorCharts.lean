/-
The curve in charts over the strip, and points at which its perturbations start.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SourceSmooth
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.InjectivePoints

/-!
# Curves in charts over the strip

In a chart over the strip the surface projection of a simple curve solves the equation of the
structures at the first coordinate of its projection to the strip.  On a component on which it is
not constant some chart has an open set of injective points at which its derivative is not zero:
these are the points at which perturbations of the structures are prescribed.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.isSurfaceCurveOn_stripChart`: the equation in a chart.
* `BorderedFloer.Strips.IsSimpleCurve.exists_injective_chart_point`: the starting points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer EuclideanHalfSpace CauchyTransform StripCover
open DiscBranchedCover
open Complex (I)

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

omit [CompactSpace X] in
/-- **The equation in a chart over the strip.** -/
theorem isSurfaceCurveOn_stripChart (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (c : StripChart v) :
    IsSurfaceCurveOn J (u ∘ c.invFun) (v ∘ c.invFun) (c.region ∩ openStrip) := by
  have hloc : ∀ w ∈ c.region ∩ openStrip, ∃ t, IsOpen t ∧ w ∈ t ∧ t ⊆ c.region ∩ openStrip ∧
      IsSurfaceCurveOn J (u ∘ c.invFun) (v ∘ c.invFun) t := by
    intro w hw
    set e := chartAt (EuclideanHalfSpace 2) (c.invFun w)
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
    set t := c.region ∩ openStrip ∩ c.invFun ⁻¹' e.source
    have hto : IsOpen t := (c.continuousOn_invFun.mono c.isOpen_inner.2).isOpen_inter_preimage
      c.isOpen_inner.1 e.open_source
    have hd : DifferentiableOn ℂ (fun w => coord e (c.invFun w)) t := fun w' hw' =>
      (c.differentiableAt_coord_symm he hw'.1 hw'.2).differentiableWithinAt
    have hm : MapsTo (fun w => coord e (c.invFun w)) t
        {z | 0 < z.im ∧ ofComplex z ∈ e.target} := fun w' hw' =>
      ⟨(coord_im_nonneg e _).lt_of_ne fun h0 => (c.symm_mem_boundary_iff (c.isOpen_inner.2 hw'.1)).1
        ((coord_im_eq_zero_iff he hw'.2).1 h0.symm) hw'.1.2, (coord_mem_half e hw'.2).2⟩
    have hcv := (h.isSurfaceCurveOn_param hJ he).comp_holomorphic hto hd hm
    have hU : EqOn ((u ∘ param e) ∘ fun w => coord e (c.invFun w)) (u ∘ c.invFun) t :=
      fun w' hw' => congrArg u (param_coord e hw'.2)
    have hW : EqOn ((v ∘ param e) ∘ fun w => coord e (c.invFun w)) (v ∘ c.invFun) t :=
      fun w' hw' => congrArg v (param_coord e hw'.2)
    refine ⟨t, hto, ⟨hw, mem_chart_source _ _⟩, inter_subset_left, hcv.path, hcv.positive, hto,
      hcv.smooth.congr hU.symm, hcv.holomorphic.congr hW.symm, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hW hz]
      exact hcv.strip z hz
    · have heq := hcv.equation z hz
      rw [(hU.eventuallyEq_of_mem (hto.mem_nhds hz)).mfderiv_eq] at heq
      rw [hW hz, hU hz] at heq
      exact heq
  refine ⟨hJ.1, fun t ht a b hb => (hJ.2 t ht).1 a b hb, c.isOpen_inner.1, fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;>
  obtain ⟨t, hto, hwt, -, ht⟩ := hloc w hw
  · exact ((ht.smooth w hwt).contMDiffAt (hto.mem_nhds hwt)).contMDiffWithinAt
  · exact ((ht.holomorphic w hwt).differentiableAt (hto.mem_nhds hwt)).differentiableWithinAt
  · exact ht.strip w hwt
  · exact ht.equation w hwt

/-- **Starting points.** If the surface projection is not constant near a puncture at `-∞`, then
every family of charts over the strip that covers the interior of the component of the puncture
has an open set of injective points at which the derivative in the coordinate is not zero and the
values avoid the curves of the diagram and the closure of `V`. -/
theorem exists_injective_chart_point (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : closure V ⊆ H.endChart.source) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬∀ᶠ p in 𝓝 q₀, u p = u q₀) {ι : Type*} (c : ι → StripChart v)
    {Ω : ι → Set ℂ} (hΩ : ∀ i, IsOpen (Ω i)) (hΩc : ∀ i, Ω i ⊆ (c i).region ∩ openStrip)
    (hcov : connectedComponent q₀ ∩ (𝓡∂ 2).interior X ⊆ ⋃ i, (c i).invFun '' Ω i) :
    ∃ i, ∃ z ∈ Ω i, ∀ᶠ w in 𝓝 z, u ((c i).invFun w) ∉ H.alphaSet ∪ H.betaSet ∧
        u ((c i).invFun w) ∉ closure V ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (c i).invFun) w (1 : ℂ) ≠ 0 ∧
        ∀ p ∉ Pm ∪ Pp, u p = u ((c i).invFun w) →
          (v p).re = (v ((c i).invFun w)).re → p = (c i).invFun w := by
  obtain ⟨O, hON, hOo, ⟨q, hq⟩, hO⟩ := h.exists_isOpen_injective hJ hV hq₀ hne
    ((BorderedRiemannSurface.isOpen_connectedComponent q₀).mem_nhds mem_connectedComponent)
  obtain ⟨hqi, -, -, ⟨M, hM, hMinj⟩, -, -⟩ := hO q hq
  obtain ⟨i, z₀, hz₀Ω, hπ₀⟩ := mem_iUnion.1 (hcov ⟨hON hq, hqi⟩)
  set π := (c i).invFun
  have hz₀ := hΩc i hz₀Ω
  have hπc : ContinuousAt π z₀ := ((c i).continuousOn_invFun.mono (c i).isOpen_inner.2).continuousAt
    ((c i).isOpen_inner.1.mem_nhds hz₀)
  have hcv := h.isSurfaceCurveOn_stripChart hJ (c i)
  set g := u ∘ π
  set φ := chartAt ℂ (g z₀)
  have hgc : ContinuousAt g z₀ := h.continuous.1.continuousAt.comp hπc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem
    (hπc.preimage_mem_nhds (by rw [hπ₀]; exact inter_mem hM (hOo.mem_nhds hq)))
    ((hΩ i).mem_nhds hz₀Ω)) (inter_mem
      (hgc.preimage_mem_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ _)))
      (CauchyTransform.isCurveAt_chart hcv hz₀).equation))
  have hsm : ∀ w ∈ ball z₀ δ, ContDiffAt ℝ 1 (φ ∘ g) w := fun w hw =>
    contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
      (IsManifold.chart_mem_maximalAtlas (g z₀)) (hball hw).2.1).comp w
        ((hcv.smooth w (hΩc i (hball hw).1.2)).contMDiffAt
          (hcv.isOpen.mem_nhds (hΩc i (hball hw).1.2)))).of_le (by decide))
  -- the derivative is somewhere not zero, as the map is injective
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ ball z₀ δ, fderiv ℝ (φ ∘ g) z 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ w ∈ ball z₀ δ, fderiv ℝ (φ ∘ g) w = 0 := fun w hw => by
      ext a
      have ha : a = a.re • (1 : ℂ) + a.im • I := by simp [Complex.real_smul, Complex.re_add_im]
      have he : fderiv ℝ (φ ∘ g) w I = _ := (hball hw).2.2
      rw [hcon w hw, map_zero] at he
      rw [ha, map_add, map_smul, map_smul, hcon w hw, he]
      simp
    set z₁ := z₀ + ((δ / 2 : ℝ) : ℂ)
    have hz₁ : z₁ ∈ ball z₀ δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hδ
    have he : (φ ∘ g) z₀ = (φ ∘ g) z₁ := isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball z₀ δ).isPreconnected
      (fun w hw => ((hsm w hw).differentiableAt (by simp)).differentiableWithinAt)
      h0 (mem_ball_self hδ) hz₁
    have hπe : π z₀ = π z₁ := hMinj (hball (mem_ball_self hδ)).1.1.1 (hball hz₁).1.1.1
      (φ.injOn (hball (mem_ball_self hδ)).2.1 (hball hz₁).2.1 he)
    have hzz := congrArg (c i).toFun hπe
    rw [(c i).right_inv' ((c i).isOpen_inner.2 hz₀),
      (c i).right_inv' ((c i).isOpen_inner.2 (hΩc i (hball hz₁).1.2))] at hzz
    simp [z₁, hδ.ne'] at hzz
  refine ⟨i, z, (hball hz).1.2, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz, (((hsm z hz).continuousAt_fderiv (by simp)).clm_apply
    continuousAt_const).eventually_ne hz1] with w hw hne1
  obtain ⟨-, hwC, hwV, -, -, hwinj⟩ := hO _ (hball hw).1.1.2
  refine ⟨hwC, hwV, fun h0 => hne1 ?_, hwinj⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp w ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
      (IsManifold.chart_mem_maximalAtlas (g z₀)) (hball hw).2.1).mdifferentiableAt
      (n := ∞) (by simp))
    (((hcv.smooth w (hΩc i (hball hw).1.2)).contMDiffAt
      (hcv.isOpen.mem_nhds (hΩc i (hball hw).1.2))).mdifferentiableAt (by simp))]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w (1 : ℂ)) = 0
  rw [h0, map_zero]

end BorderedFloer.Strips.IsSimpleCurve
