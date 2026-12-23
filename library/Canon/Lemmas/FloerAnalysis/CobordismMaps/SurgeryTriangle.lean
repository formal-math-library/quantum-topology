/-
Existence of the cobordisms of the surgery triangle.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeExists
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceBelt
import Canon.Lemmas.Knot.TubeTopology

/-!
# The cobordisms of the surgery triangle exist

The bordism of a dual tube, with the vertical segment over the base point as arc, is the
two-handle cobordism of the tube.  A dual tube, a dual tube of that, and the first tube as dual
tube of the second give the three cobordisms of the triangle.

## Main definitions

* `FloerAnalysis.traceCobordism T D h`: the cobordism.

## Main results

* `FloerAnalysis.exists_isSurgeryTriangle`: the triangle exists.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The trace of a tube is connected. -/
theorem connectedSpace_traceSpace : ConnectedSpace (traceSpace T) := by
  refine connectedSpace_iff_univ.2 ⟨⟨traceIn T X.basepoint, mem_univ _⟩, ?_⟩
  rw [← range_traceCylinder_union T]
  have h1 : ((1 : ℂ), (0 : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 :=
    ⟨by simp, by simp⟩
  refine (isPreconnected_range (continuous_traceCylinder T)).union (traceHandle T ((1 : ℂ), 0))
    ⟨_, (traceHandle_eq_traceCylinder T (by simp)).symm⟩ (mem_image_of_mem _ h1)
    (((convex_closedBall (0 : ℂ) 1).prod (convex_closedBall (0 : ℂ) 1)).isPreconnected.image _
      ?_)
  refine (traceGluing T).continuous_inl.comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine continuous_roundCorner.continuousOn.congr fun q hq => ?_
  exact val_toRegion_roundCorner ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hq.1) (by norm_num),
    Or.inr (mem_closedBall_zero_iff.1 hq.2)⟩

/-- The cobordism of a dual tube, with the vertical segment over the base point as arc. -/
def traceCobordism (D : DualTube X X' T) (h : X.basepoint ∉ T.closedTube) :
    BasedCobordism X X' where
  bordism := traceBordism T D
  connectedSpace := connectedSpace_traceSpace T
  arc :=
    { toFun := fun t => traceCylinder T (X.basepoint, t)
      continuous_toFun := (continuous_traceCylinder T).comp (Continuous.prodMk_right _)
      source' := (traceBordism_inEnd T D X.basepoint).symm
      target' := by
        refine Eq.symm ((traceBordism_outEnd T D X'.basepoint).trans ?_)
        rw [traceOut_of_notMem_closedTube T D (D.basepoint_notMem h), D.toBase_basepoint] }

variable {T}

/-- The cobordism of a dual tube is the two-handle cobordism of the tube. -/
theorem isTwoHandle_traceCobordism (D : DualTube X X' T)
    (hT : T.PreservesOrientation X.orientation) (h : X.basepoint ∉ T.closedTube) :
    (traceCobordism T D h).IsTwoHandle T (traceCylinder T) :=
  ⟨hT, h, traceSphere T hT, traceHandlePair T, (traceCobordism T D h).arc.toContinuousMap,
    fun u v _ h0 h1 => traceSphere_apply_of_cos_sin T hT u v h0 h1,
    isTraceWith_traceBordism D hT, fun _ => rfl, ContinuousMap.HomotopicRel.refl _⟩

/-- Above radius one a point of a tube is off the closed solid torus. -/
theorem notMem_closedTube_of_one_lt {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) : T 0 p ∉ T.closedTube := by
  intro h
  obtain ⟨q, hq, hqe⟩ := T.mem_closedTube_iff_one.1 h
  have := congrArg (fun y => ‖(handleCoord T y).2‖) hqe
  simp only [norm_handleCoord_snd] at this
  linarith

/-- The tube of a dual tube is that of the dual knot of the triangle. -/
theorem isDualTube_traceCobordism (D : DualTube X X' T) (h : X.basepoint ∉ T.closedTube) :
    (traceCobordism T D h).IsDualTube T (traceCylinder T) D.tube := by
  intro t u θ
  set z : ℂ := ((Real.exp u : ℝ) : ℂ) + (θ : ℂ) * Complex.I with hz
  have he : Complex.exp u = ((Real.exp u : ℝ) : ℂ) := (Complex.ofReal_exp u).symm
  rw [he, ← hz]
  have hre : z.re = Real.exp u := by simp [hz, Complex.exp_ofReal_re]
  have him : z.im = θ := by simp [hz]
  have hpt : D.tube 0 (t, Complex.exp z) = D.tube 0 (dualPolarMap (t, z)) := rfl
  have hnot : D.tube 0 (t, Complex.exp z) ∉ D.tube.closedTube := by
    refine notMem_closedTube_of_one_lt ?_
    rw [Complex.norm_exp, hre]
    exact Real.one_lt_exp_iff.2 (Real.exp_pos u)
  refine ((traceBordism_outEnd T D _).trans (traceOut_of_notMem_closedTube T D hnot)).trans ?_
  rw [hpt, D.toBase_dualPolarMap, dualTurn_apply, dualPolarMap, him, hre]
  refine congrArg (fun w => traceCylinder T (T 0 (θ - t, Complex.exp w), 1)) ?_
  apply Complex.ext <;> simp [Complex.exp_ofReal_re]

/-- Off the closed solid torus a point of the outgoing end over the top of the cylinder is the
corresponding point. -/
theorem eq_symm_of_outEnd_eq (D : DualTube X X' T) {x : X.carrier} (hx : x ∉ T.closedTube)
    {y : X'.carrier} (h : (traceBordism T D).outEnd y = traceCylinder T (x, 1)) :
    y = D.toBase.symm x ∧ y ∉ D.tube.closedTube := by
  have hx' : D.toBase.symm x ∉ D.tube.closedTube := by
    rw [← D.toBase_mem_closedTube_iff, Equiv.apply_symm_apply]
    exact hx
  have h' : traceOut T D y = traceOut T D (D.toBase.symm x) := by
    rw [← traceBordism_outEnd, h, traceOut_of_notMem_closedTube T D hx', Equiv.apply_symm_apply]
  obtain rfl : y = D.toBase.symm x :=
    Sum.inr_injective (injective_sumElim_traceEnds T D (a₁ := Sum.inr y)
      (a₂ := Sum.inr (D.toBase.symm x)) h')
  exact ⟨rfl, hx'⟩

variable (T)

/-- A point of the exterior off the boundary torus is off the closed solid torus. -/
theorem notMem_closedTube_of_mem_exterior {x : X.carrier}
    (hx : x ∈ T.exterior \ T.boundaryTorus 0) : x ∉ T.closedTube := by
  intro h
  obtain ⟨p, hp, rfl⟩ := T.mem_closedTube_iff_one.1 h
  rcases hp.lt_or_eq with hlt | heq
  · exact hx.1 (T.apply_mem_openTube_iff.2 hlt)
  · exact hx.2 ⟨p, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 heq⟩, rfl⟩

/-- **Existence of the surgery triangle.**  An orientation-preserving tube with the base point in
the exterior has the three cobordisms of its surgery triangle. -/
theorem exists_isSurgeryTriangle (hT : T.PreservesOrientation X.orientation)
    (hb : X.basepoint ∈ T.exterior \ T.boundaryTorus 0) :
    ∃ (X₀ X₁ : BasedThreeManifold) (W₀ : BasedCobordism X X₀) (W₁ : BasedCobordism X₀ X₁)
      (W₂ : BasedCobordism X₁ X), IsSurgeryTriangle T W₀ W₁ W₂ := by
  have h : X.basepoint ∉ T.closedTube := notMem_closedTube_of_mem_exterior T hb
  have hcore : ∀ {Y : BasedThreeManifold} {L : Knot.Link (𝓡 3) Y.carrier 1} (S : Knot.Tube L),
      Y.basepoint ∉ S.closedTube → Y.basepoint ∉ range (L 0) := by
    rintro Y L S hS ⟨t, ht⟩
    exact hS (S.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (S.core 0 t).trans ht⟩)
  obtain ⟨X₀, ⟨D₀⟩⟩ := exists_dualTube T hT (hcore T h)
  have h₀ := D₀.basepoint_notMem h
  obtain ⟨X₁, ⟨D₁⟩⟩ := exists_dualTube D₀.tube D₀.preservesOrientation (hcore _ h₀)
  have h₁ := D₁.basepoint_notMem h₀
  let D₂ : DualTube X₁ X D₁.tube := DualTube.last hT D₀ D₁
  refine ⟨X₀, X₁, traceCobordism T D₀ h, traceCobordism D₀.tube D₁ h₀,
    traceCobordism D₁.tube D₂ h₁, D₀.knot, D₀.tube, D₁.knot, D₁.tube, traceCylinder T,
    traceCylinder D₀.tube, traceCylinder D₁.tube, isTwoHandle_traceCobordism D₀ hT h,
    isDualTube_traceCobordism D₀ h, isTwoHandle_traceCobordism D₁ D₀.preservesOrientation h₀,
    isDualTube_traceCobordism D₁ h₀, isTwoHandle_traceCobordism D₂ D₁.preservesOrientation h₁,
    fun x hx x₀ x₁ e₀ e₁ => ?_⟩
  obtain ⟨r₀, hx₀⟩ := eq_symm_of_outEnd_eq D₀ hx e₀
  obtain ⟨r₁, hx₁⟩ := eq_symm_of_outEnd_eq D₁ hx₀ e₁
  have hx₂ : D₂.toBase x = x₁ := by
    rw [r₁, r₀]
    rfl
  have hnot : x ∉ D₂.tube.closedTube := fun hm => hx hm
  refine (traceBordism_outEnd D₁.tube D₂ x).trans ?_
  rw [traceOut_of_notMem_closedTube D₁.tube D₂ hnot, hx₂]

end FloerAnalysis

end
