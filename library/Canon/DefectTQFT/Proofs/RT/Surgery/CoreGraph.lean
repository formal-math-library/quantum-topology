/-
The core of a tube as a graph, and the graph of a surgery along a tube beside its new core.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.DGGPR.Proofs.Spanning.Compression.CircleChart
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphCarry
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeSurgery
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Cores of tubes as ribbons

The standing circle of the cube, in polar coordinates about its axis followed by a positive tube,
is drawn as the core of the tube, framed by the first axis of the disc.  A surgery along a tube
carries a graph off the core to a graph beside the new core.

## Main definitions

* `DefectTQFT.RT.coreCoord σ r`, `DefectTQFT.RT.coreCircleChart σ r`: the coordinates.

## Main results

* `DefectTQFT.RT.exists_coreGraph`: the core as a graph without free ends.
* `DefectTQFT.RT.TubeSurgery.preservesAt_newTube`: the new tube, conjugated, is positive.
* `DefectTQFT.RT.TubeSurgery.exists_graph_sup_core`: the carried graph with the new core.
-/

open CategoryTheory MonoidalCategory Set Function Filter DGGPR BordismB RibbonGraphB
open CGP.GluingExists (mfderiv_velocity)
open CGP.StandingUnknot (angleCurve circle circleDiagram velocity)
open DGGPR.Spanning (planeCoord turnMap polarMap circleNhd)
open scoped ContDiff Manifold Topology Real

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {S T : ClosedOrientedManifold 2} {M : BordismB S T} {σ : Circle × ℂ → M.carrier} {r : ℝ}

/-- The coordinates of a tube: an angle, and a point of the disc in the unit `r`. -/
def coreCoord (σ : Circle × ℂ → M.carrier) (r : ℝ) (p : ℝ × ℝ × ℝ) : M.carrier :=
  σ (Circle.exp p.1, ⟨r * p.2.1, r * p.2.2⟩)

/-- The chart of the standing circle about the core of a tube. -/
def coreCircleChart (σ : Circle × ℂ → M.carrier) (r : ℝ) (p : ℝ × ℝ × ℝ) : M.carrier :=
  coreCoord σ r ((planeCoord p).arg, p.1 - 1 / 2, ‖planeCoord p‖ - 1 / 4)

theorem contMDiff_coreCoord
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ) (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (coreCoord σ r) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (⟨r * p.2.1, r * p.2.2⟩ : ℂ) := by
    have e : (fun p : ℝ × ℝ × ℝ => (⟨r * p.2.1, r * p.2.2⟩ : ℂ)) =
        fun p => Complex.equivRealProdCLM.symm (r * p.2.1, r * p.2.2) :=
      funext fun p => Complex.ext (by simp) (by simp)
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
  exact hl.contMDiff.comp ((contMDiff_circleExp.comp
    (contDiff_fst : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1).contMDiff).prodMk h1.contMDiff)

theorem preservesAt_coreCoord
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ)
    (hσ : ∀ p : ℝ × ℝ × ℝ, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt M.orientation
          (fun p : ℝ × ℝ × ℝ => σ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) p)
    (hr : 0 < r) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.orientation (coreCoord σ r) p := by
  set A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (r • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hA
  have e : coreCoord σ r = (fun p : ℝ × ℝ × ℝ => σ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) ∘ A := rfl
  have hAp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) A p := by
    refine preservesAt_space_of_det3_pos ?_
    rw [A.fderiv]
    simp [det3, hA, hr]
  have h1 : (fun p : ℝ × ℝ × ℝ => σ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) = coreCoord σ 1 := by
    funext p; simp [coreCoord]
  rw [e]
  refine (hσ (A p)).comp hAp ?_ A.differentiableAt.mdifferentiableAt
  rw [h1]
  exact (contMDiff_coreCoord hl 1).mdifferentiableAt (by simp)

theorem coreCoord_congr_angle {φ φ' : ℝ} (h : Circle.exp φ = Circle.exp φ') (v : ℝ × ℝ) :
    coreCoord σ r (φ, v) = coreCoord σ r (φ', v) := by
  simp [coreCoord, h]

/-- Near a point the chart is a turn, polar coordinates and the coordinates of the tube. -/
theorem coreCircleChart_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    0 < (turnMap (planeCoord p).arg p).2.1 ∧ coreCircleChart σ r =ᶠ[𝓝 p]
      coreCoord σ r ∘ polarMap (planeCoord p).arg ∘ turnMap (planeCoord p).arg := by
  set θ := (planeCoord p).arg with hθ
  have hne := Spanning.planeCoord_ne_zero hp
  have hturn : ∀ q : ℝ × ℝ × ℝ, planeCoord q =
      Circle.exp θ * (⟨(turnMap θ q).2.1, (turnMap θ q).2.2⟩ : ℂ) := fun q => by
    refine Complex.ext ?_ ?_ <;>
      simp [planeCoord, turnMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Circle.coe_exp]
    · linear_combination -(q.2.1 - 1 / 2) * Real.sin_sq_add_cos_sq θ
    · linear_combination -(q.2.2 - 1 / 2) * Real.sin_sq_add_cos_sq θ
  have hpos : 0 < (turnMap θ p).2.1 := by
    have h := hturn p
    conv_lhs at h => rw [← Complex.norm_mul_exp_arg_mul_I (planeCoord p), ← hθ, ← Circle.coe_exp,
      mul_comm]
    have e := congrArg Complex.re (mul_left_cancel₀ (Circle.coe_ne_zero _) h)
    simp only [Complex.ofReal_re] at e
    rw [← e]
    exact norm_pos_iff.2 hne
  refine ⟨hpos, ?_⟩
  filter_upwards [(isOpen_lt continuous_const
    (Spanning.contDiff_turnMap θ).continuous.snd.fst).mem_nhds hpos] with q hq
  set v : ℂ := ⟨(turnMap θ q).2.1, (turnMap θ q).2.2⟩ with hv
  have hv0 : v ≠ 0 := fun e => hq.ne' (congrArg Complex.re e)
  have harg : v.arg = Real.arctan ((turnMap θ q).2.2 / (turnMap θ q).2.1) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq) :
      |v.arg| < π / 2)
    rw [← Real.arctan_tan h1 h2, Complex.tan_arg]
  have hexp : Circle.exp (planeCoord q).arg =
      Circle.exp (θ + Real.arctan ((turnMap θ q).2.2 / (turnMap θ q).2.1)) := by
    refine Circle.exp_eq_exp.2 ?_
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show ((planeCoord q).arg : Real.Angle) = ((θ + v.arg : ℝ) : Real.Angle) by
        rw [hturn q, Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hv0, Real.Angle.coe_add,
          Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod])
    exact ⟨m, by rw [← harg]; linarith⟩
  have hn : ‖planeCoord q‖ = √((turnMap θ q).2.1 ^ 2 + (turnMap θ q).2.2 ^ 2) := by
    rw [hturn q, norm_mul, Circle.norm_coe, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  rw [coreCircleChart, coreCoord_congr_angle hexp, hn]
  rfl

theorem injOn_coreCircleChart (he : Topology.IsOpenEmbedding σ) (hr : 0 < r) :
    InjOn (coreCircleChart σ r) circleNhd := fun p _ q _ h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injective h)
  obtain ⟨h2, h3⟩ := Complex.ext_iff.1 h2
  have h2' : p.1 = q.1 := by linarith [mul_left_cancel₀ hr.ne' h2]
  have h3' : ‖planeCoord p‖ = ‖planeCoord q‖ := by linarith [mul_left_cancel₀ hr.ne' h3]
  have e : planeCoord p = planeCoord q := by
    rw [← Complex.norm_mul_exp_arg_mul_I (planeCoord p),
      ← Complex.norm_mul_exp_arg_mul_I (planeCoord q), ← Circle.coe_exp, ← Circle.coe_exp, h3',
      show Circle.exp (planeCoord p).arg = Circle.exp (planeCoord q).arg from h1]
  exact Prod.ext h2' (Prod.ext (by simpa [planeCoord] using congrArg Complex.re e)
    (by simpa [planeCoord] using congrArg Complex.im e))

theorem coreCircleChart_mem (hr : 0 < r) {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    coreCircleChart σ r p ∈ σ '' (univ ×ˢ Metric.ball 0 r) := by
  refine ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, rfl⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |r * (p.1 - 1 / 2)| + |r * (‖planeCoord p‖ - 1 / 4)| < r
  rw [abs_mul, abs_mul, abs_of_pos hr, ← mul_add]
  exact mul_lt_of_lt_one_right hr (by linarith [hp.1, hp.2])

/-- The circle, moved along the first coordinate, follows the core. -/
theorem coreCircleChart_angleCurve (θ t : ℝ) :
    coreCircleChart σ r (angleCurve θ + (t, 0, 0)) = coreCoord σ r (θ, t, 0) := by
  have h : Circle.exp (planeCoord (angleCurve θ + (t, 0, 0))).arg = Circle.exp θ := by
    rw [Spanning.planeCoord_angleCurve, Complex.arg_real_mul _ (by norm_num), Circle.exp_arg]
  rw [coreCircleChart, coreCoord_congr_angle h, Spanning.planeCoord_angleCurve, norm_mul,
    Complex.norm_real, Circle.norm_coe]
  norm_num [angleCurve]

/-- The chart carries velocity and first axis to those of the coordinates. -/
theorem mfderiv_coreCircleChart
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ) (θ : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCircleChart σ r) (angleCurve θ)
      (velocity 0 (angleCurve θ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (θ, 0, 0) (1, 0, 0) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCircleChart σ r) (angleCurve θ)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (θ, 0, 0) (0, 1, 0) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCircleChart σ r)
      (angleCurve θ) := by
    obtain ⟨hpos, he⟩ := coreCircleChart_eventuallyEq (σ := σ) (r := r)
      (Spanning.circle_subset_circleNhd (CGP.StandingUnknot.angleCurve_mem_circle θ))
    exact (((contMDiff_coreCoord hl r).contMDiffAt.comp _
      ((Spanning.contDiffAt_polarMap _ hpos).comp _
        (Spanning.contDiff_turnMap _).contDiffAt).contMDiffAt).congr_of_eventuallyEq
          he).mdifferentiableAt (by simp)
  have hm : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) p :=
    fun p => (contMDiff_coreCoord hl r).mdifferentiableAt (by simp)
  have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := rfl
  constructor
  · have he : coreCircleChart σ r ∘ angleCurve =
        coreCoord σ r ∘ fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ) := by
      funext t
      simpa [h0] using coreCircleChart_angleCurve (σ := σ) (r := r) t 0
    refine (mfderiv_velocity hd (CGP.StandingUnknot.hasDerivAt_angleCurve θ)).trans ?_
    rw [he]
    exact (mfderiv_velocity (hm _) ((hasDerivAt_id θ).prodMk
      ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_const θ (0 : ℝ))))).symm
  · have he : coreCircleChart σ r ∘ (fun t : ℝ => angleCurve θ + (t, 0, 0)) =
        coreCoord σ r ∘ fun t : ℝ => ((θ, t, 0) : ℝ × ℝ × ℝ) :=
      funext fun t => coreCircleChart_angleCurve θ t
    have e0 : angleCurve θ + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = angleCurve θ := by rw [h0, add_zero]
    have hc : HasDerivAt (fun t : ℝ => angleCurve θ + (t, 0, 0))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add (angleCurve θ)
    refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCircleChart σ r) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) e0.symm).trans ?_
    refine (mfderiv_velocity (by rw [e0]; exact hd) hc).trans ?_
    rw [he]
    exact (mfderiv_velocity (hm _) ((hasDerivAt_const (0 : ℝ) θ).prodMk
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).symm

/-- The core in the coordinates of the tube. -/
theorem mfderiv_comp_tubeCover
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ) (hr : r ≠ 0) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (σ ∘ Canon.Link.tubeCover) (s, 0)
      ((1 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) = (2 * π) •
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (2 * π * s, 0, 0) (1, 0, 0) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (σ ∘ Canon.Link.tubeCover) (s, 0)
      ((0 : ℝ), (1 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) = r⁻¹ •
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (2 * π * s, 0, 0) (0, 1, 0) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((r⁻¹ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (r⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  have hA : σ ∘ Canon.Link.tubeCover = coreCoord σ r ∘ A := funext fun q => by
    simp [coreCoord, A, Canon.Link.tubeCover, mul_inv_cancel_left₀ hr]
  have hpt : A (s, 0) = (2 * π * s, 0, 0) := by simp [A]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (A (s, 0)) :=
    (contMDiff_coreCoord hl r).mdifferentiableAt (by simp)
  rw [hA, mfderiv_comp (s, (0 : ℂ)) hd A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    A.fderiv]
  set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (A (s, 0)) with hL
  have hL' : L = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (2 * π * s, 0, 0) := by
    rw [hL, hpt]
  constructor
  · show L (A (1, 0)) = _
    rw [show A (1, 0) = (2 * π) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp [A], map_smul, hL']
    rfl
  · show L (A (0, 1)) = _
    rw [show A (0, 1) = r⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp [A], map_smul, hL']
    rfl

namespace TubeSurgery

variable {τ : Circle × ℂ → M.carrier} (Sg : TubeSurgery M τ)

/-- **The new tube, its disc conjugated, is positive in the coordinates.** -/
theorem preservesAt_newTube (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      Sg.manifold.orientation
      (fun p : ℝ × ℝ × ℝ => Sg.newTube (Circle.exp p.1, ⟨p.2.1, -p.2.2⟩)) p := by
  set g : EuclideanSpace ℝ (Fin 3) → Sg.manifold.carrier :=
    (Sg.newTube ∘ Canon.discConj) ∘ Canon.solidTorusCoord
  have hg : ∀ v, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) g v := fun v =>
    ((Sg.isLocalDiffeomorph_newTube.contMDiff.comp Canon.discConj.contMDiff).comp
      Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff).mdifferentiableAt (by simp)
  set v := Skein.ofCoords3 p
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
      (OverCollarModel.orientation Sg.manifold.carrier Sg.manifold.orientation)
      (Sg.manifold.toOtherPoint ∘ g) v := by
    refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
    have h := (Sg.isSurgery.gluing.link.tube 0).preservesOrientationAt_coord v
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact h
  have h2 : (Manifold.Orientation.euclidean 3).PreservesAt Sg.manifold.orientation g v :=
    (Manifold.ModelChange.preservesAt_equiv_comp_iff (oX := Manifold.Orientation.euclidean 3)
      (o := Sg.manifold.orientation) (h := chartAt_mem_collarHomeomorph_source Sg.manifold.carrier)
      (contMDiffOn_collarHomeomorph_symm 1) (contMDiffOn_collarHomeomorph_symm_symm 1)
      (hg v)).1 h1
  have e : (fun p : ℝ × ℝ × ℝ => Sg.newTube (Circle.exp p.1, ⟨p.2.1, -p.2.2⟩)) =
      g ∘ Skein.ofCoords3 := funext fun q => by
    refine congrArg Sg.newTube (?_ : _ = (_, starRingEnd ℂ _))
    simp [Canon.solidTorusCoord, Skein.ofCoords3_apply, Complex.ext_iff]
  rw [e]
  have h3 := preserves_ofCoords3 p
  have h4 := h2.comp (f := ⇑Skein.ofCoords3) h3 (hg _)
    ((Skein.ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (x := p) (by simp))
  exact h4

theorem continuous_tube (Sg : TubeSurgery M τ) : Continuous τ := by
  have h : Continuous fun q => M.toOtherDiffeomorph.symm
      (M.toOtherPoint (τ (Canon.coreReversal (Canon.coreReversal q)))) :=
    M.toOtherDiffeomorph.symm.continuous.comp
      ((Sg.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous.comp
        Canon.coreReversalDiffeo.continuous)
  refine h.congr fun q => ?_
  exact (M.toOtherPoint.symm_apply_apply _).trans (by simp [Canon.coreReversal])

theorem isInteriorPoint_tube (Sg : TubeSurgery M τ) (z : Circle) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (τ (z, 0)) := by
  have h := Sg.isSurgery.range_newTube_subset 0
    (mem_range_self (Canon.coreReversal (z, (0 : ℂ))))
  have e : Canon.coreReversal (Canon.coreReversal (z, (0 : ℂ))) = (z, 0) := by
    simp [Canon.coreReversal]
  simp only [e] at h
  exact (M.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp) |>.2 h

theorem isCompact_core (Sg : TubeSurgery M τ) : IsCompact (Canon.coreCircle τ) :=
  isCompact_range (Sg.continuous_tube.comp (by fun_prop))

/-- The gluing map keeps the orientation off the core. -/
theorem preservesAt_carry {x : M.carrier} (hx : x ∉ Canon.coreCircle τ) :
    M.orientation.PreservesAt Sg.manifold.orientation Sg.carry x := by
  have hy : Sg.carry x ∈ (Canon.coreCircle Sg.newTube)ᶜ := Sg.image_carry.le ⟨x, hx, rfl⟩
  have hy' : ∀ i : Fin 1, Sg.manifold.toOtherPoint (Sg.carry x) ∉ Canon.coreCircle
      (fun q => Sg.manifold.toOtherPoint (Sg.newTube (Canon.discConj q))) := by
    rintro i ⟨z, hz⟩
    refine hy ⟨z, ?_⟩
    refine Eq.trans (congrArg Sg.newTube ?_) (Sg.manifold.toOtherPoint.injective hz)
    exact Prod.ext rfl (map_zero (starRingEnd ℂ)).symm
  have hnear : ∀ᶠ y in 𝓝 (Sg.carry x), y ∈ Sg.carry '' (Canon.coreCircle τ)ᶜ := by
    rw [Sg.image_carry]
    exact (isCompact_range (Sg.isOpenEmbedding_newTube.continuous.comp
      (by fun_prop))).isClosed.isOpen_compl.mem_nhds hy
  have hback : Sg.back (Sg.carry x) = x := Sg.back_carry x hx
  have hloc := Sg.isLocalDiffeomorphAt_carry x hx
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.back (Sg.carry x) := by
    refine (hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    have h1 : Tendsto hloc.localInverse (𝓝 (Sg.carry x)) (𝓝 x) := by
      have := hloc.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, hloc.localInverse_left_inv hloc.localInverse_mem_target] at this
    filter_upwards [hloc.localInverse_eventuallyEq_right, h1.eventually
      (Sg.isCompact_core.isClosed.isOpen_compl.mem_nhds hx)] with y hy1 hy2
    rw [← Sg.back_carry _ hy2]
    exact congrArg Sg.back hy1.symm
  have hb : Sg.manifold.orientation.PreservesAt M.orientation Sg.back (Sg.carry x) :=
    DGGPR.Spanning.preservesAt_of_toOther hd
      (Sg.isSurgery.gluing.orientation _ hy')
  have hid : Sg.manifold.orientation.PreservesAt Sg.manifold.orientation (Sg.carry ∘ Sg.back)
      (Sg.carry x) := by
    refine (Sg.manifold.orientation.preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y hy
    obtain ⟨x', hx', rfl⟩ := hy
    simp [Sg.back_carry x' hx']
  have h := hb.of_comp_right hid
    (by rw [hback]; exact hloc.mdifferentiableAt (by simp)) hd
  rwa [hback] at h

end TubeSurgery

variable {C : Type u} [Category.{v} C]

/-- The image of the band of the circle is the ribbon of the core. -/
theorem image_bandFigure
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ) (hr : 0 < r) (G : C) :
    pushPoint (coreCircleChart σ r) '' bandFigure circle (velocity 0) G =
      (Spanning.coreFigure σ G).1 := by
  let X : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun θ =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (θ, 0, 0) (1, 0, 0)
  let Y : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun θ =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCoord σ r) (θ, 0, 0) (0, 1, 0)
  have key : ∀ (θ a b c : ℝ), pushPoint (coreCircleChart σ r)
      (angleCurve θ, a • velocity 0 (angleCurve θ),
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • velocity 0 (angleCurve θ), G) =
      ⟨σ (Circle.exp θ, 0), a • X θ, b • Y θ + c • X θ, G⟩ := by
    intro θ a b c
    obtain ⟨h1, h2⟩ := mfderiv_coreCircleChart (r := r) hl θ
    set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (coreCircleChart σ r) (angleCurve θ)
    have h1' : L (velocity 0 (angleCurve θ)) = X θ := h1
    have h2' : L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = Y θ := h2
    have hp := coreCircleChart_angleCurve (σ := σ) (r := r) θ 0
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at hp
    refine figurePoint_ext (hp.trans (by simp [coreCoord]; rfl)) ?_ ?_ _
    · show L (a • velocity 0 (angleCurve θ)) = _
      rw [map_smul, h1']
    · show L (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • velocity 0 (angleCurve θ)) = _
      rw [map_add, map_smul, map_smul, h1', h2']
  have h2π : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have hs : ∀ s : ℝ, σ (Canon.Link.tubeCover (s, 0)) = σ (Circle.exp (2 * π * s), 0) :=
    fun s => rfl
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨θ, -, rfl⟩ := CGP.StandingUnknot.exists_angle hp
    rw [key]
    obtain ⟨h1, h2⟩ := mfderiv_comp_tubeCover hl hr.ne' (θ / (2 * π))
    have e : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ _ h2π
    rw [e] at h1 h2
    refine ⟨θ / (2 * π), a / (2 * π), div_pos ha Real.two_pi_pos, b * r, mul_pos hb hr,
      c / (2 * π), figurePoint_ext (by rw [hs, e]) ?_ ?_ _⟩
    · refine Eq.trans ?_ (congrArg (fun w => (a / (2 * π)) • w) h1).symm
      exact (congrArg (fun t => t • X θ) (div_mul_cancel₀ a h2π).symm).trans (smul_smul _ _ _).symm
    · refine Eq.trans ?_ (congrArg₂ (fun u w => (b * r) • u + (c / (2 * π)) • w) h2 h1).symm
      refine congrArg₂ (· + ·) ?_ ?_
      · exact (congrArg (fun t => t • Y θ) (mul_inv_cancel_right₀ hr.ne' b).symm).trans
          (smul_smul _ _ _).symm
      · exact (congrArg (fun t => t • X θ) (div_mul_cancel₀ c h2π).symm).trans
          (smul_smul _ _ _).symm
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨_, CGP.StandingUnknot.angleCurve_mem_circle (2 * π * s), a * (2 * π),
      mul_pos ha Real.two_pi_pos, b * r⁻¹, mul_pos hb (inv_pos.2 hr), c * (2 * π), rfl⟩,
      (key _ _ _ _).trans ?_⟩
    obtain ⟨h1, h2⟩ := mfderiv_comp_tubeCover hl hr.ne' s
    refine figurePoint_ext (hs s).symm ?_ ?_ _
    · exact (smul_smul _ _ _).symm.trans (congrArg (fun w => a • w) h1).symm
    · exact (congrArg₂ (· + ·) (smul_smul _ _ _).symm (smul_smul _ _ _).symm).trans
        (congrArg₂ (fun u w => b • u + c • w) h2 h1).symm

variable [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface}

/-- **The core as a graph without free ends**, framed by the first axis. -/
theorem exists_coreGraph {σ : Circle × ℂ → W.carrier} (he : Topology.IsOpenEmbedding σ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ)
    (hσ : ∀ p : ℝ × ℝ × ℝ, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt W.orientation
          (fun p : ℝ × ℝ × ℝ => σ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) p)
    (G : C) {r : ℝ} (hr : 0 < r) :
    ∃ T : CobordismGraph (S := P.unmarked) (S' := Q.unmarked) W,
      T.figure = Spanning.coreFigure σ G ∧
        ∀ h, ∀ p ∈ T.nhd, T.chart h p ∈ σ '' (univ ×ˢ Metric.ball 0 r) := by
  let T : CobordismGraph (S := P.unmarked) (S' := Q.unmarked) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := circleDiagram G
      nhd := circleNhd
      chart := fun _ => coreCircleChart σ r
      isOpen_nhd := Spanning.isOpen_circleNhd
      support_subset_nhd := fun p hp => Spanning.circle_subset_circleNhd
        ((CGP.StandingUnknot.circleDiagram_support G).le hp.1)
      contMDiffOn_chart := fun _ p hp => by
        obtain ⟨hpos, he'⟩ := coreCircleChart_eventuallyEq (σ := σ) (r := r) hp
        exact (((contMDiff_coreCoord hl r).contMDiffAt.comp p
          ((Spanning.contDiffAt_polarMap _ hpos).comp p
            (Spanning.contDiff_turnMap _).contDiffAt).contMDiffAt).congr_of_eventuallyEq
              he').contMDiffWithinAt
      injOn_chart := fun _ => injOn_coreCircleChart he hr
      preservesAt_chart := fun _ p hp => by
        obtain ⟨hpos, he'⟩ := coreCircleChart_eventuallyEq (σ := σ) (r := r) hp
        refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he'.symm
        exact (preservesAt_coreCoord hl hσ hr _).comp
          ((Spanning.preservesAt_polarMap _ hpos).comp (Spanning.preservesAt_turnMap _ p)
            ((Spanning.contDiffAt_polarMap _ hpos).differentiableAt (by simp)).mdifferentiableAt
            ((Spanning.contDiff_turnMap _).differentiable (by simp) p).mdifferentiableAt)
          ((contMDiff_coreCoord hl r).mdifferentiableAt (by simp))
          ((((Spanning.contDiffAt_polarMap _ hpos).comp p
            (Spanning.contDiff_turnMap _).contDiffAt).differentiableAt
              (by simp)).mdifferentiableAt)
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : circleNhd.Nonempty :=
    ⟨_, Spanning.circle_subset_circleNhd (CGP.StandingUnknot.angleCurve_mem_circle 0)⟩
  refine ⟨T, Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_),
    fun _ p hp => coreCircleChart_mem hr hp⟩
  · rw [CobordismGraph.mem_figure_fst_iff, ← image_bandFigure hl hr G]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).le hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.1 ∈ CGP.StandingUnknot.circle := by
        obtain ⟨p, hp, a, -, b, -, c, rfl⟩ := hw
        exact hp
      exact ⟨hne, w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).ge hw,
        CGP.StandingUnknot.circle_subset_openCube hw', rfl⟩
  · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (T.mem_figure_snd_iff z).1 hz
    exact c.elim0

namespace TubeSurgery

variable {τ : Circle × ℂ → W.carrier} (Sg : TubeSurgery W τ)

/-- **The surgery carries a graph off the core to one off the new core, beside which the new core
is a ribbon.** -/
theorem exists_graph_sup_core (T₀ : CobordismGraph (S := P) (S' := Q) W)
    (hT₀ : Disjoint (Canon.coreCircle τ) T₀.support)
    {σ : Circle × ℂ → Sg.manifold.carrier} (he : Topology.IsOpenEmbedding σ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ)
    (hσ : ∀ p : ℝ × ℝ × ℝ, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt Sg.manifold.orientation
          (fun p : ℝ × ℝ × ℝ => σ (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) p)
    (hcore : Canon.coreCircle σ = Canon.coreCircle Sg.newTube) (G : C) :
    ∃ T : CobordismGraph (S := P) (S' := Q) Sg.manifold,
      T.figure = T₀.figure.map Sg.carry ⊔ Spanning.coreFigure σ G := by
  have hoff : T₀.support ⊆ (Canon.coreCircle τ)ᶜ := fun x hx hx' => hT₀.notMem_of_mem_left hx' hx
  have hc : ContinuousOn Sg.carry (Canon.coreCircle τ)ᶜ := fun x hx =>
    ((Sg.isLocalDiffeomorphAt_carry x hx).contMDiffAt.continuousAt).continuousWithinAt
  -- a thin tube about the new core misses the carried graph
  have hK : IsClosed (Sg.carry '' T₀.support) :=
    (T₀.isClosed_support.isCompact.image_of_continuousOn (hc.mono hoff)).isClosed
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ σ ⁻¹' (Sg.carry '' T₀.support)ᶜ := by
    rintro ⟨z, w⟩ ⟨-, rfl⟩ ⟨x, hx, hxe⟩
    exact Sg.image_carry.le ⟨x, hoff hx, rfl⟩
      (hcore ▸ (⟨z, hxe.symm⟩ : Sg.carry x ∈ Canon.coreCircle σ))
  obtain ⟨V, V', -, hV', hVu, h0V', hVV'⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hK.isOpen_compl.preimage he.continuous) hsub
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV'.mem_nhds (h0V' rfl))
  set K := σ '' (univ ×ˢ Metric.closedBall 0 r)
  have hKc : IsCompact K :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image he.continuous
  have hKi : K ⊆ (𝓡∂ (2 + 1)).interior Sg.manifold.carrier := by
    rintro _ ⟨q, -, rfl⟩
    exact ((hl q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hcoreσ : Canon.coreCircle σ ⊆ K := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self hr.le⟩, rfl⟩
  set U : Set W.carrier := (Canon.coreCircle τ)ᶜ ∩ Sg.carry ⁻¹' Kᶜ
  have hUo : IsOpen U := hc.isOpen_inter_preimage Sg.isCompact_core.isClosed.isOpen_compl
    hKc.isClosed.isOpen_compl
  have hsupU : T₀.support ⊆ U := fun x hx => ⟨hoff hx, by
    rintro ⟨q, hq, hqe⟩
    exact hVV' ⟨hVu (mem_univ _), hball hq.2⟩ ⟨x, hx, hqe.symm⟩⟩
  obtain ⟨ε, hε, hin, hout⟩ := exists_collar_avoiding Sg.isCompact_core
    (fun x ⟨z, hz⟩ => hz ▸ Sg.isInteriorPoint_tube z)
  obtain ⟨ε', hε', hin', hout'⟩ := exists_collar_avoiding hKc hKi
  have hδ : 0 < min (min ε ε') (Sg.shrink / 8) :=
    lt_min (lt_min hε hε') (div_pos Sg.shrink_pos (by norm_num))
  obtain ⟨T₁, hT₁, hd₁⟩ := exists_graphCarry T₀ hUo
    (fun x hx => Sg.isLocalDiffeomorphAt_carry x hx.1) (fun x hx => Sg.preservesAt_carry hx.1)
    (Sg.injOn_carry.mono inter_subset_left) hsupU hδ
    (fun q hq => by
      obtain ⟨h12, h3⟩ := lt_min_iff.1 hq
      obtain ⟨h1, h2⟩ := lt_min_iff.1 h12
      have e : Sg.carry (W.inCollar q) = Sg.manifold.inCollar q := by
        rw [Sg.inCollar_eq, Canon.Manifold.shrinkCoord_of_le Sg.shrink_pos h3.le]
      exact ⟨⟨hin q h1, fun h : Sg.carry _ ∈ K => hin' q h2 (by rwa [e] at h)⟩, e⟩)
    (fun q hq => by
      obtain ⟨h12, h3⟩ := lt_min_iff.1 hq
      obtain ⟨h1, h2⟩ := lt_min_iff.1 h12
      have e : Sg.carry (W.outCollar q) = Sg.manifold.outCollar q := by
        rw [Sg.outCollar_eq, Canon.Manifold.shrinkCoord_of_le Sg.shrink_pos h3.le]
      exact ⟨⟨hout q h1, fun h : Sg.carry _ ∈ K => hout' q h2 (by rwa [e] at h)⟩, e⟩)
  obtain ⟨T₂, hT₂, hd₂⟩ := exists_coreGraph (P := P) (Q := Q) he hl hσ G hr
  obtain ⟨T, e₁, e₂⟩ := CobordismGraph.exists_union T₁ T₂ fun h h' a ha b hb e => by
    obtain ⟨x, hx, hxe⟩ := hd₁ h a ha
    obtain ⟨q, hq, hqe⟩ := hd₂ h' b hb
    exact hx.2 ⟨q, ⟨hq.1, Metric.ball_subset_closedBall hq.2⟩, hqe.trans (e.symm.trans hxe.symm)⟩
  exact ⟨T, by rw [← hT₁, ← hT₂]; exact Prod.ext e₁ e₂⟩

end TubeSurgery

end DefectTQFT.RT

end
