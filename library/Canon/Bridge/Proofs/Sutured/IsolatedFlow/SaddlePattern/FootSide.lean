/-
The sides of the orbit that runs from a foot into a saddle.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.RimFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetEntry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The quadrants next to a foot

Next to a foot on the side `σ` of the stable line the orbits from the rim arrive near the saddle
in the two quadrants with that side.  Along the rim flow they pass from the quadrant with first
sign `!σ` to that with first sign `σ`: the frame of the field, the rim field and a vector along
which `Im φ` increases stays positive along the orbit.

## Main results

* `Canon.Sutured.SheetFlow.IsFootAt.eventually_quadrant`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A linear form that kills a frame is zero. -/
theorem eq_zero_of_det3_ne_zero {L : E3 →L[ℝ] ℝ} {a b c : E3} (hd : det3 ![a, b, c] ≠ 0)
    (ha : L a = 0) (hb : L b = 0) (hc : L c = 0) : L = 0 := by
  have hspan := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).is_basis_iff_det
    (v := ![a, b, c])).2 (isUnit_iff_ne_zero.2 hd)
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hspan.2 ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simpa

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {X : N → E3} {θ : ℝ → N → N}

/-- The differential of a map of a flow carries the field to itself. -/
theorem differential_flow_field (hθ : IsFlowOf θ X) (t : ℝ) (q : N) :
    differential (𝓡 3) (𝓡 3) (θ t) q (X q) = X (θ t q) := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (θ t) (θ 0 q) :=
    ((hθ.contMDiff.comp ((contMDiff_const (c := t)).prodMk contMDiff_id))
      (θ 0 q)).mdifferentiableAt (by simp)
  have h1 := HasMFDerivAt.comp 0 hd.hasMFDerivAt (hθ.isIntegralCurve q 0)
  have h2 := hθ.isIntegralCurve (θ t q) 0
  have he : (θ t ∘ fun r => θ r q) = fun r => θ r (θ t q) := funext fun r => by
    show θ t (θ r q) = θ r (θ t q)
    rw [← hθ.map_add, ← hθ.map_add, add_comm]
  rw [he] at h1
  have h3 := congrArg (fun A : ℝ →L[ℝ] E3 => A 1) (hasMFDerivAt_unique h1 h2)
  have h4 : differential (𝓡 3) (𝓡 3) (θ t) (θ 0 q) ((1 : ℝ) • X (θ 0 q)) =
      (1 : ℝ) • X (θ 0 (θ t q)) := h3
  rwa [one_smul, one_smul, hθ.map_zero, hθ.map_zero] at h4

/-- The derivative at zero of a function along a flow pushed by a map. -/
theorem hasDerivAt_comp_flow {Y : N → E3} {ψ : ℝ → N → N} (hψ : IsFlowOf ψ Y) {F : N → ℝ}
    {q : N} (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F q) :
    HasDerivAt (fun r => F (ψ r q)) (differential (𝓡 3) 𝓘(ℝ, ℝ) F q (Y q)) 0 := by
  rw [← hψ.map_zero q] at hF
  have h := HasMFDerivAt.comp 0 hF.hasMFDerivAt (hψ.isIntegralCurve q 0)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun r => F (ψ r q))
      ((differential (𝓡 3) 𝓘(ℝ, ℝ) F (ψ 0 q)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (ψ 0 q)))) 0 := h
  have h2 := h1.hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul] at h2
  rwa [hψ.map_zero] at h2

/-- A function of a manifold and a parameter has a continuous differential in the parameter. -/
theorem continuous_differential_param {F : ℝ → N → ℝ}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => F p.1 p.2) (q : N) (v : E3) :
    Continuous fun t => differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) q v := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h := (ContMDiffAt.mfderiv (m := 0) F (fun _ => q) (hF.contMDiffAt (x := (t₀, q)))
    contMDiffAt_const (by simp)).continuousAt.clm_apply (continuousAt_const (y := v))
  refine h.congr (Eventually.of_forall fun t => ?_)
  let D : ℝ → E3 →L[ℝ] ℝ := fun t => differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) q
  refine (DFunLike.congr_fun (inTangentCoordinates_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (fun _ => q)
    (fun t => F t q) D (mem_chart_source E3 q) (mem_chart_source ℝ _)) v).trans ?_
  show tangentCoordChange 𝓘(ℝ, ℝ) (F t q) (F t₀ q) (F t q)
    (differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) q (tangentCoordChange (𝓡 3) q q q v)) = _
  rw [tangentCoordChange_self (mem_extChartAt_source q), Manifold.tangentCoordChange_modelSpace]

namespace SheetFlow

variable [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ} {φ : N → ℂ}
  (G : SheetFlow o P.height s φ) {ψ : ℝ → N → N} {T : N → E3}

omit [T2Space N] in
/-- Short orbits along the rim from a point where `s < 0` enter the open side as long as it
does. -/
theorem eventually_enter_along (hs : Continuous s) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) {t : ℝ}
    (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), s (ψ r q) < 0 ∧ ∀ u ∈ Ioc 0 t, 0 < P.height (θ u (ψ r q)) := by
  obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hq hsq
  have hψc : Tendsto (fun r => ψ r q) (𝓝 0) (𝓝 q) :=
    (hψ.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 q
      (hψ.isFlow.map_zero q)
  have hseg : ∀ᶠ x in 𝓝 q, ∀ u ∈ Icc δ t, 0 < P.height (θ u x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hc : Continuous fun p : N × ℝ => P.height (θ p.2 p.1) :=
        P.isCompactSide.contMDiff.continuous.comp
          (hθ.continuous.comp (continuous_snd.prodMk continuous_fst))
      exact hc.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hin u ⟨hδ.trans_le hu.1, hu.2⟩))
  filter_upwards [hψc.eventually hev, hψc.eventually hseg,
    hψc.eventually (hs.continuousAt.eventually (eventually_lt_nhds hsq))] with r h1 h2 h3
  refine ⟨h3, fun u hu => ?_⟩
  by_cases huδ : u ≤ δ
  · exact h1 (hψ.mem_rim q hq r).1.ge u ⟨hu.1, huδ⟩
  · exact h2 u ⟨(not_le.1 huδ).le, hu.2⟩

/-- Along the orbit from a point of the rim a vector along which `Im φ` increases keeps doing
so. -/
theorem differential_im_flow_pos (hφ : P.IsSheet φ) (hs : Continuous s) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) {ν : E3}
    (hν : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q ν)
    (hfr : 0 < frameVolume o q (G.field q) (T q) ν) {t : ℝ} (ht : 0 ≤ t)
    (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (θ t q)
      (differential (𝓡 3) (𝓡 3) (θ t) q ν) := by
  set I : N → ℝ := fun y => (φ y).im
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ I := hφ.contMDiff_im
  have hd : ∀ u y, MDifferentiableAt (𝓡 3) (𝓡 3) (θ u) y := fun u y =>
    ((hθ.contMDiff.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)) y).mdifferentiableAt
      (by simp)
  set g : ℝ → ℝ := fun u => differential (𝓡 3) 𝓘(ℝ, ℝ) (I ∘ θ u) q ν
  have hchain : ∀ u v, differential (𝓡 3) 𝓘(ℝ, ℝ) (I ∘ θ u) q v =
      differential (𝓡 3) 𝓘(ℝ, ℝ) I (θ u q) (differential (𝓡 3) (𝓡 3) (θ u) q v) := fun u v =>
    mfderiv_comp_apply q ((hI _).mdifferentiableAt (by simp)) (hd u q) v
  have hg : Continuous g := continuous_differential_param (F := fun u => I ∘ θ u)
    (hI.comp hθ.contMDiff) q ν
  have hg0 : g 0 = differential (𝓡 3) 𝓘(ℝ, ℝ) I q ν := by
    show differential (𝓡 3) 𝓘(ℝ, ℝ) (I ∘ θ 0) q ν = _
    rw [show θ 0 = id from funext hθ.map_zero, comp_id]
  have hne : ∀ u ∈ Icc 0 t, g u ≠ 0 := by
    intro u hu hzero
    have hsheet : 0 ≤ P.height (θ u q) ∧ φ (θ u q) = 1 := by
      rcases hu.1.lt_or_eq with h | h
      · exact ⟨(hin u ⟨h, hu.2⟩).le, G.flow_enter_eq_one hφ hθ hq hsq h fun r hr =>
          hin r ⟨hr.1, hr.2.trans hu.2⟩⟩
      · rw [← h, hθ.map_zero]; exact ⟨hq.1.ge, hq.2⟩
    set L : E3 →L[ℝ] ℝ := differential (𝓡 3) 𝓘(ℝ, ℝ) I (θ u q)
    set D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) (θ u) q
    have hX : L (D (G.field q)) = 0 := by
      rw [show D (G.field q) = G.field (θ u q) from differential_flow_field hθ u q]
      exact G.tangent _ hsheet.1 hsheet.2
    have hT : L (D (T q)) = 0 := by
      rw [← hchain]
      have h1 := hasDerivAt_comp_flow (F := I ∘ θ u) hψ.isFlow (q := q)
        (((hI _).mdifferentiableAt (by simp)).comp q (hd u q))
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [G.eventually_enter_along hs hθ hψ hq hsq
        (fun r hr => hin r ⟨hr.1, hr.2.trans hu.2⟩)] with r hr
      show I (θ u (ψ r q)) = 0
      rcases hu.1.lt_or_eq with h | h
      · simp [I, G.flow_enter_eq_one hφ hθ (hψ.mem_rim q hq r) hr.1 h hr.2]
      · simp [I, ← h, hθ.map_zero, (hψ.mem_rim q hq r).2]
    have hpos : 0 < frameVolume o (θ u q) (D (G.field q)) (D (T q)) (D ν) :=
      (frameVolume_flow_pos_iff o hθ u q _ _ _).2 hfr
    have hν' : L (D ν) = 0 := (hchain u ν).symm.trans hzero
    exact hφ.regular _ hsheet.1 hsheet.2
      (eq_zero_of_det3_ne_zero (fun h0 => by simp [frameVolume, h0] at hpos) hX hT hν')
  have hgt : 0 < g t := by
    by_contra! hle
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g t) (g 0) from ⟨hle, hg0 ▸ hν.le⟩)
    exact hne u hu hu0
  rwa [← hchain]

/-- **The quadrants next to a foot.**  Near a foot on the side `σ` the orbits from the rim arrive
in a given neighbourhood of the saddle on that side, and after it along the rim flow with first
sign `σ`, before it with first sign `!σ`. -/
theorem IsFootAt.eventually_quadrant (hφ : P.IsSheet φ) (hs : Continuous s)
    (hθ : IsFlowOf θ G.field) (hψ : P.IsRimFlow o φ ψ T) {z : Fin G.size} {σ : Bool} {q : N}
    (hf : G.IsFootAt θ z σ q) {U : Set N} (hU : U ∈ 𝓝 (G.saddle z)) :
    ∃ t > 0, ∀ᶠ r in 𝓝 (0 : ℝ), s (ψ r q) < 0 ∧
      (∀ u ∈ Ioc 0 t, 0 < P.height (θ u (ψ r q))) ∧
      θ t (ψ r q) ∈ U ∩ (G.chart z).source ∧ G.chart z (θ t (ψ r q)) 1 ≠ 0 ∧
      decide (0 < G.chart z (θ t (ψ r q)) 1) = σ ∧
      (r ≠ 0 → G.chart z (θ t (ψ r q)) 0 ≠ 0 ∧
        decide (0 < G.chart z (θ t (ψ r q)) 0) = if 0 < r then σ else !σ) := by
  obtain ⟨⟨hq, hsq, hp, hl⟩, hside⟩ := hf
  obtain ⟨he, hze, he0⟩ := G.chart_mem z
  set e := G.chart z
  obtain ⟨t, ⟨hUt, hfr⟩, ⟨hsrc, ha, hb, hσ⟩, ht⟩ := ((hl.eventually ((eventually_mem_set.2 (interior_mem_nhds.2 hU)).and
    (eventually_frameVolume_chart o he hze (G.chart_positive z)))).and
    (hside.and (eventually_gt_atTop (0 : ℝ)))).exists
  refine ⟨t, ht, ?_⟩
  have hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q) := fun u hu => hp u hu.1
  set x := θ t q
  set b := e x 1
  set D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) (θ t) q
  set E : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) e x
  have hdθ : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) (θ t) y := fun y =>
    ((hθ.contMDiff.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)) y).mdifferentiableAt
      (by simp)
  have hde : MDifferentiableAt (𝓡 3) (𝓡 3) e x :=
    (MorseDynamics.mdifferentiable_chart he).mdifferentiableAt hsrc
  have hI := hφ.contMDiff_im
  -- the frame at the foot
  obtain ⟨ν, hν⟩ : ∃ ν : E3, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q ν := by
    obtain ⟨v, hv⟩ : ∃ v : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) q v ≠ 0 := by
      by_contra! h0
      exact hφ.regular q hq.1.ge hq.2 (ContinuousLinearMap.ext fun v => h0 v)
    rcases lt_or_gt_of_ne hv with hn | hp'
    · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 hn⟩
    · exact ⟨v, hp'⟩
  have hframe : 0 < frameVolume o q (G.field q) (T q) ν := by
    obtain ⟨c, -, hr⟩ := G.rate_rim
    refine hψ.positive q hq _ _ ?_ (G.tangent q hq.1.ge hq.2) hν
    show 0 < rateAlong G.field P.height q
    rw [(hr q hq.1 hq.2).2]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (hr q hq.1 hq.2).1 hsq)
  have hx1 : φ x = 1 := G.flow_enter_eq_one hφ hθ hq hsq ht hin
  -- the derivative of the arriving point along the rim
  set f : ℝ → E3 := fun r => e (θ t (ψ r q))
  set w : E3 := E (D (T q))
  have hcoord : ∀ l, HasDerivAt (fun r => f r l) (w l) 0 := fun l => by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (e ∘ θ t) q := hde.comp q (hdθ q)
    have h2 := hasDerivAt_comp_flow hψ.isFlow (q := q)
      (F := (EuclideanSpace.proj (𝕜 := ℝ) l : E3 →L[ℝ] ℝ) ∘ (e ∘ θ t))
      ((EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt.mdifferentiableAt.comp q h1)
    refine h2.congr_deriv ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) _ q (T q) = _
    refine (mfderiv_comp_apply q
      (EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt.mdifferentiableAt h1 (T q)).trans ?_
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact congrArg (fun v : E3 => v l) (mfderiv_comp_apply q hde (hdθ q) (T q))
  have henter := G.eventually_enter_along hs hθ hψ hq hsq hin
  have hcont : Tendsto (fun r => θ t (ψ r q)) (𝓝 0) (𝓝 x) :=
    ((hθ.continuous.comp (continuous_const.prodMk continuous_id)).comp
      (hψ.isFlow.continuous.comp (continuous_id.prodMk continuous_const))).tendsto' 0 x
      (by simp [x, hψ.isFlow.map_zero])
  have hw2 : w 2 = 0 := by
    refine (hcoord 2).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [henter, hcont.eventually (e.open_source.mem_nhds hsrc)] with r hr hr'
    exact ((G.chart_sheet z _ hr').2.1).1
      (G.flow_enter_eq_one hφ hθ (hψ.mem_rim q hq r) hr.1 ht hr.2)
  -- its first coordinate has the sign of the side
  set n : E3 := E (D ν)
  have hn2 : 0 < n 2 := by
    have hpos := G.differential_im_flow_pos hφ hs hθ hψ hq hsq hν hframe ht.le hin
    have hne : n 2 ≠ 0 := by
      intro h0
      have h3 := (frameVolume_flow_pos_iff o hθ t q _ _ _).2 hframe
      replace h3 := (hfr _ _ _).1 h3
      change 0 < det3 ![E (D (G.field q)), E (D (T q)), E (D ν)] at h3
      rw [det3_apply, show E (D (T q)) 2 = 0 from hw2, show E (D ν) 2 = 0 from h0,
        show E (D (G.field q)) 2 = 0 by
          rw [show D (G.field q) = G.field x from differential_flow_field hθ t q,
            show E (G.field x) = _ from G.chart_field z x hsrc hx1]
          rfl] at h3
      simp at h3
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra! hlt
    -- along a line in the chart the two signs agree
    let I : N → ℝ := fun y => (φ y).im
    let γ : ℝ → E3 := fun r => e x + r • n
    have hγ : HasDerivAt γ n 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (e x)
    have hdI := (contDiffAt_comp_symm hI he hsrc).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hd : HasDerivAt ((I ∘ e.symm) ∘ γ)
        (differential (𝓡 3) 𝓘(ℝ, ℝ) I x (D ν)) 0 := by
      have h5 := hdI.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [γ])
      exact h5.congr_deriv (mfderiv_eq_fderiv_comp_symm he hsrc hdI (D ν)).symm
    obtain ⟨r, hr, hrt, hr0⟩ := ((hd.tendsto_slope_zero_right.eventually
      (eventually_gt_nhds hpos)).and (((hγ.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).eventually (e.open_target.mem_nhds (by
          simpa [γ] using e.map_source hsrc))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
    have h0 : ((I ∘ e.symm) ∘ γ) 0 = 0 := by simp [γ, I, e.left_inv hsrc, hx1]
    rw [zero_add, smul_eq_mul, h0, sub_zero] at hr
    have h6 := ((G.chart_sheet z _ (e.map_target hrt)).2.2).1
      (pos_of_mul_pos_right hr (inv_pos.2 hr0).le)
    rw [e.right_inv hrt] at h6
    simp [γ] at h6
    rw [show e x 2 = 0 from ((G.chart_sheet z x hsrc).2.1).1 hx1, zero_add] at h6
    nlinarith [show (0 : ℝ) < r from hr0]
  have hw0 : 0 < w 0 * b := by
    have h3 := (frameVolume_flow_pos_iff o hθ t q _ _ _).2 hframe
    replace h3 := (hfr _ _ _).1 h3
    change 0 < det3 ![E (D (G.field q)), w, n] at h3
    rw [show D (G.field q) = G.field x from differential_flow_field hθ t q,
      show E (G.field x) = _ from G.chart_field z x hsrc hx1, det3_apply, hw2] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h3
    rw [show G.chart z x 0 = 0 from ha, show G.chart z x 1 = b from rfl] at h3
    exact pos_of_mul_pos_left (show 0 < w 0 * b * n 2 by linarith) hn2.le
  -- read off the signs
  have hf0 : f 0 = e x := by simp [f, x, hψ.isFlow.map_zero]
  have hb1 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < f r 1 * b := by
    have h1 : ContinuousAt (fun r => f r 1 * b) 0 := ((hcoord 1).continuousAt).mul continuousAt_const
    exact h1.eventually (eventually_gt_nhds (by simp only [hf0]; exact mul_self_pos.2 hb))
  have hu : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * f r 0 * b := by
    refine (eventually_nhdsWithin_iff (s := {(0 : ℝ)}ᶜ)).1 ?_
    have h1 := ((hcoord 0).tendsto_slope_zero.mul_const b).eventually (eventually_gt_nhds hw0)
    filter_upwards [h1, self_mem_nhdsWithin] with r hr (hr0 : r ≠ 0)
    rw [zero_add, smul_eq_mul, hf0, ha, sub_zero] at hr
    have h2 := mul_pos hr (mul_self_pos.2 hr0)
    field_simp at h2
    linarith
  filter_upwards [henter, hcont.eventually
    ((isOpen_interior.inter e.open_source).mem_nhds ⟨hUt, hsrc⟩), hb1, hu] with r hr hrU hrb hru
  have hsign : ∀ {c : ℝ}, 0 < c * b → c ≠ 0 ∧ decide (0 < c) = σ := fun {c} hc => by
    refine ⟨fun h0 => by simp [h0] at hc, ?_⟩
    rw [← hσ]
    rcases lt_or_gt_of_ne hb with hn | hp'
    · exact decide_eq_decide.2 (iff_of_false (neg_of_mul_pos_left hc hn.le).not_gt hn.not_gt)
    · exact decide_eq_decide.2 (iff_of_true (pos_of_mul_pos_left hc hp'.le) hp')
  refine ⟨hr.1, hr.2, ⟨interior_subset hrU.1, hrU.2⟩, (hsign hrb).1,
    (hsign hrb).2, fun hr0 => ?_⟩
  rcases lt_or_gt_of_ne hr0 with hn | hp'
  · rw [if_neg hn.not_gt]
    obtain ⟨h1, h2⟩ := hsign (c := -(f r 0)) (by nlinarith [hru hr0])
    refine ⟨fun h0 => h1 (by simp [f, h0]), ?_⟩
    rw [← h2, ← decide_not]
    refine decide_eq_decide.2 ⟨fun h0 => not_lt.2 (neg_nonpos.2 (le_of_lt h0)), fun h0 => ?_⟩
    exact lt_of_le_of_ne (neg_nonpos.1 (not_lt.1 h0)) fun h3 => h1 (by simp [f, ← h3])
  · rw [if_pos hp']
    exact hsign (by nlinarith [hru hr0])

end SheetFlow

end Canon.Sutured

end
