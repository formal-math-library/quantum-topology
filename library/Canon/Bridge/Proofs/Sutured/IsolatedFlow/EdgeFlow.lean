/-
The flow of a field at the edge of a compact side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The flow at the edge of a side

A field that crosses the edge of a side outwards where `0 < s`, inwards where `s < 0`, and touches
it from outside along the zeros of `s`, has orbits that are outside just before they meet the
edge where `s ≤ 0` and just after they meet it where `0 ≤ s`.  So the points of the edge whose
backward orbits stay in the side are a closed set, off the zeros of `s`.

## Main definitions

* `Canon.Sutured.IsEdgeFlow`, `Canon.Sutured.backwardInside`, `Canon.Sutured.exitTrace`

## Main results

* `Canon.Sutured.IsEdgeFlow.reverse`, `Canon.Sutured.SideFlow.isEdgeFlow`
* `Canon.Sutured.IsEdgeFlow.pos_of_mem`, `Canon.Sutured.IsEdgeFlow.isCompact_backwardInside`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- `φ` is the flow of a field that leaves the side `0 ≤ h` where `0 < s` on its edge, enters
where `s < 0` and touches it from outside along the zeros of `s`. -/
structure IsEdgeFlow (h s : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → N → N) :
    Prop where
  side : Chartwise.IsCompactSide h
  contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  isFlow : IsFlowOf φ X
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)
  rate_edge : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x

/-- The points of the edge whose backward orbits stay in the side. -/
def backwardInside (h : N → ℝ) (φ : ℝ → N → N) : Set N :=
  {x | h x = 0 ∧ ∀ t ≤ 0, 0 ≤ h (φ t x)}

/-- The points of the edge whose backward orbits run inside the open side and tend to `p`. -/
def exitTrace (h : N → ℝ) (φ : ℝ → N → N) (p : N) : Set N :=
  {x | h x = 0 ∧ (∀ t < 0, 0 < h (φ t x)) ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)}

/-- The rate of a smooth function along a smooth field is smooth. -/
theorem contMDiff_rateAlong {X : N → EuclideanSpace ℝ (Fin 3)} {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (rateAlong X u) := by
  have h1 := (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x => (tangentMap (𝓡 3) 𝓘(ℝ, ℝ) u ⟨x, X x⟩).2 :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) |>.comp h1
  exact h2

omit [IsManifold (𝓡 3) ∞ N] in
/-- The derivative of a continuous function times one vanishing at the point. -/
theorem hasDerivAt_mul_of_eq_zero {a b : ℝ → ℝ} {b' : ℝ} (ha : ContinuousAt a 0)
    (hb : HasDerivAt b b' 0) (hb0 : b 0 = 0) : HasDerivAt (fun t => a t * b t) (a 0 * b') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hb ⊢
  have h1 : Tendsto a (𝓝[≠] (0 : ℝ)) (𝓝 (a 0)) := ha.tendsto.mono_left nhdsWithin_le_nhds
  refine (h1.mul hb).congr fun t => ?_
  simp [slope_def_field, hb0]
  ring

namespace IsEdgeFlow

variable {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}

/-- The height of the side along an orbit has the rate as derivative. -/
theorem hasDerivAt_height (hE : IsEdgeFlow h s X φ) (x : N) (t : ℝ) :
    HasDerivAt (fun u => h (φ u x)) (rateAlong X h (φ t x)) t :=
  hE.isFlow.hasDerivAt_comp (hE.side.contMDiff.mdifferentiable (by simp)) x t

/-- The flow is continuous in time. -/
theorem continuous_orbit (hE : IsEdgeFlow h s X φ) (x : N) : Continuous fun t => φ t x :=
  hE.isFlow.continuous.comp (continuous_id.prodMk continuous_const)

/-- The flow at a fixed time is continuous. -/
theorem continuous_time (hE : IsEdgeFlow h s X φ) (t : ℝ) : Continuous fun x => φ t x :=
  hE.isFlow.continuous.comp (continuous_const.prodMk continuous_id)

/-- The opposite field with the opposite sign function. -/
theorem reverse (hE : IsEdgeFlow h s X φ) :
    IsEdgeFlow h (fun x => -s x) (fun x => -X x) fun t => φ (-t) where
  side := hE.side
  contMDiff_sign := hE.contMDiff_sign.neg
  isFlow := hE.isFlow.reverse
  contMDiff_field := by
    exact hE.contMDiff_field.neg_section
  rate_edge := by
    obtain ⟨c, hc, hr⟩ := hE.rate_edge
    refine ⟨c, hc, fun x hx => ⟨(hr x hx).1, ?_⟩⟩
    have := (hr x hx).2
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
    show L (-X x) = -(c x * -s x)
    rw [map_neg, show L (X x) = -(c x * s x) from this]
    ring
  rate_sign x hx hsx := by
    have h0 := hE.rate_sign x hx (neg_eq_zero.1 hsx)
    have hn : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -s y) x = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x :=
      mfderiv_neg
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x
    show 0 < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -s y) x) (-X x)
    rw [hn]
    show 0 < (-L) (-X x)
    rw [map_neg, neg_apply, neg_neg]
    exact h0

/-- At a zero of `s` on the edge the rate falls along the orbit. -/
theorem rate_deriv_neg (hE : IsEdgeFlow h s X φ) {y : N} (hy : h y = 0) (hsy : s y = 0) :
    rateAlong X (rateAlong X h) y < 0 := by
  obtain ⟨c, hc, hr⟩ := hE.rate_edge
  obtain ⟨e, he, hye, -, -, hev⟩ := exists_chart_function hE.side.contMDiff (hE.side.regular y hy)
  have hes : MDifferentiableAt (𝓡 3) (𝓡 3) e y :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
  set v : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e y (X y) with hv
  have hchain : ∀ {u : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u y →
      rateAlong X u y = fderiv ℝ (u ∘ e.symm) (e y) v := by
    intro u hu
    have hsymm : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e y) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (by simp)
    have hcomp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e y) :=
      MDifferentiableAt.comp (e y) (by rwa [e.left_inv hye]) hsymm
    have heq : u =ᶠ[𝓝 y] (u ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hye] with z hz
      simp [e.left_inv hz]
    rw [rateAlong, heq.mfderiv_eq, mfderiv_comp y hcomp hes]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e y) v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hh0 : rateAlong X h y = 0 := by rw [(hr y hy).2, hsy, mul_zero, neg_zero]
  have hv0 : v 0 = 0 := by
    rw [← hh0, hchain ((hE.side.contMDiff y).mdifferentiableAt (by simp))]
    have heq : (h ∘ e.symm) =ᶠ[𝓝 (e y)] fun z => z 0 := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hye)] with z hz
      show h (e.symm z) = z 0
      rw [← hev _ (e.map_target hz), e.right_inv hz]
    rw [heq.fderiv_eq]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv).symm
  set γ : ℝ → N := fun u => e.symm (e y + u • v) with hγ
  have hline : HasDerivAt (fun u : ℝ => e y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e y)
  have hγ0 : γ 0 = y := by simp [hγ, e.left_inv hye]
  have hγc : ContinuousAt γ 0 :=
    (e.continuousAt_symm (e.map_source hye)).comp_of_eq hline.continuousAt (by simp)
  have hder : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      HasDerivAt (fun t => u (γ t)) (rateAlong X u y) 0 := by
    intro u hu
    rw [hchain ((hu y).mdifferentiableAt (by simp))]
    have hd : DifferentiableAt ℝ (u ∘ e.symm) (e y) :=
      mdifferentiableAt_iff_differentiableAt.1 ((hu.mdifferentiable (by simp) _).comp (e y)
        (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (by simp)))
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hedge : ∀ᶠ u in 𝓝 (0 : ℝ), h (γ u) = 0 := by
    have ht : ∀ᶠ u in 𝓝 (0 : ℝ), e y + u • v ∈ e.target := hline.continuousAt.eventually_mem
      (e.open_target.mem_nhds (by simpa using e.map_source hye))
    filter_upwards [ht] with u hu
    rw [← hev _ (e.map_target hu), e.right_inv hu]
    simp [hv0, hev y hye, hy]
  have hR := hder (contMDiff_rateAlong hE.side.contMDiff hE.contMDiff_field)
  have hmul : HasDerivAt (fun t => -c (γ t) * s (γ t)) (-c y * rateAlong X s y) 0 := by
    have := hasDerivAt_mul_of_eq_zero (a := fun t => -c (γ t))
      ((hc.continuousAt.comp hγc).neg) (hder hE.contMDiff_sign) (by rw [hγ0, hsy])
    rwa [hγ0] at this
  have h2 : HasDerivAt (fun t => rateAlong X h (γ t)) (-c y * rateAlong X s y) 0 :=
    hmul.congr_of_eventuallyEq (hedge.mono fun u hu => by simp only [(hr _ hu).2]; ring)
  rw [hR.unique h2, neg_mul, neg_lt_zero]
  exact mul_pos (hr y hy).1 (hE.rate_sign y hy hsy)

/-- Just before an orbit meets the edge where `s ≤ 0` it is outside the side. -/
theorem eventually_neg_before (hE : IsEdgeFlow h s X φ) {y : N} (hy : h y = 0) (hsy : s y ≤ 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), h (φ t y) < 0 := by
  have hu : ∀ t, HasDerivAt (fun u => h (φ u y)) (rateAlong X h (φ t y)) t :=
    fun t => hE.hasDerivAt_height y t
  suffices hpos : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < rateAlong X h (φ t y) by
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hpos
    filter_upwards [Ioo_mem_nhdsLT hδ] with t ht
    have hm : StrictMonoOn (fun u => h (φ u y)) (Icc t 0) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u _ => (hu u).continuousAt.continuousWithinAt) fun u huI => by
        rw [interior_Icc] at huI
        rw [(hu u).deriv]
        exact hsub ⟨ht.1.trans huI.1, huI.2⟩
    simpa [hE.isFlow.map_zero, hy] using
      hm (left_mem_Icc.2 ht.2.le) (right_mem_Icc.2 ht.2.le) ht.2
  obtain ⟨c, -, hr⟩ := hE.rate_edge
  rcases hsy.lt_or_eq with hneg | h0
  · have hp : 0 < rateAlong X h y := by
      rw [(hr y hy).2, neg_pos]
      exact mul_neg_of_pos_of_neg (hr y hy).1 hneg
    have hcont : Continuous fun t => rateAlong X h (φ t y) :=
      (contMDiff_rateAlong hE.side.contMDiff hE.contMDiff_field).continuous.comp
        (hE.continuous_orbit y)
    refine eventually_nhdsWithin_of_eventually_nhds (hcont.continuousAt.eventually ?_)
    show ∀ᶠ z in 𝓝 (rateAlong X h (φ 0 y)), 0 < z
    rw [hE.isFlow.map_zero]
    exact Ioi_mem_nhds hp
  · have hd := hE.isFlow.hasDerivAt_comp
      ((contMDiff_rateAlong hE.side.contMDiff hE.contMDiff_field).mdifferentiable (by simp)) y 0
    rw [hE.isFlow.map_zero] at hd
    have hz : rateAlong X h y = 0 := by rw [(hr y hy).2, h0, mul_zero, neg_zero]
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const (hE.rate_deriv_neg hy h0)
    filter_upwards [hsl.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ne_of_lt ht),
      self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    rw [slope_def_field, hE.isFlow.map_zero, hz, sub_zero, sub_zero] at ht
    simpa using (div_lt_iff_of_neg ht0).1 ht

/-- Just after an orbit meets the edge where `0 ≤ s` it is outside the side. -/
theorem eventually_neg_after (hE : IsEdgeFlow h s X φ) {y : N} (hy : h y = 0) (hsy : 0 ≤ s y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), h (φ t y) < 0 := by
  have h1 := hE.reverse.eventually_neg_before hy (neg_nonpos.2 hsy)
  have h2 : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  simpa using h2.eventually h1

/-- A point of the edge whose backward orbit stays in the side has `0 < s`, and that orbit runs
inside the open side. -/
theorem pos_of_mem (hE : IsEdgeFlow h s X φ) {x : N} (hx : x ∈ backwardInside h φ) :
    0 < s x ∧ ∀ t < 0, 0 < h (φ t x) := by
  refine ⟨not_le.1 fun hs => ?_, fun t ht => ((hx.2 t ht.le).lt_of_ne fun h0 => ?_)⟩
  · obtain ⟨t, hneg, ht⟩ := ((hE.eventually_neg_before hx.1 hs).and self_mem_nhdsWithin).exists
    exact (hx.2 t (le_of_lt ht)).not_gt hneg
  rcases le_total (s (φ t x)) 0 with hs | hs
  · obtain ⟨u, hneg, hu⟩ := ((hE.eventually_neg_before h0.symm hs).and self_mem_nhdsWithin).exists
    rw [← hE.isFlow.map_add] at hneg
    exact (hx.2 _ (by linarith [show u < 0 from hu])).not_gt hneg
  · obtain ⟨u, hneg, hu⟩ := ((hE.eventually_neg_after h0.symm hs).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < -t by linarith))).exists
    rw [← hE.isFlow.map_add] at hneg
    exact (hx.2 _ (by linarith [hu.2])).not_gt hneg

/-- The points of the edge whose backward orbits stay in the side form a compact set. -/
theorem isCompact_backwardInside [T2Space N] (hE : IsEdgeFlow h s X φ) :
    IsCompact (backwardInside h φ) := by
  refine hE.side.isCompact_zeros.of_isClosed_subset ?_ fun x hx => hx.1
  have : backwardInside h φ = {x | h x = 0} ∩ ⋂ t ∈ Iic (0 : ℝ), {x | 0 ≤ h (φ t x)} := by
    ext x; simp [backwardInside]
  rw [this]
  exact (isClosed_eq hE.side.contMDiff.continuous continuous_const).inter
    (isClosed_biInter fun t _ => isClosed_le continuous_const
      (hE.side.contMDiff.continuous.comp (hE.continuous_time t)))

/-- An exit trace lies among the points whose backward orbits stay in the side. -/
theorem exitTrace_subset (hE : IsEdgeFlow h s X φ) (p : N) :
    exitTrace h φ p ⊆ backwardInside h φ := fun x hx => ⟨hx.1, fun t ht => by
  rcases ht.lt_or_eq with ht | rfl
  · exact (hx.2.1 t ht).le
  · rw [hE.isFlow.map_zero, hx.1]⟩

end IsEdgeFlow

/-- The field of a side flow is an edge flow. -/
theorem SideFlow.isEdgeFlow {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
    (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {φ : ℝ → N → N} (hφ : IsFlowOf φ F.field) :
    IsEdgeFlow h s F.field φ :=
  ⟨hh, hs, hφ, F.contMDiff_field, F.rate_edge, F.rate_sign⟩

end Canon.Sutured

end
