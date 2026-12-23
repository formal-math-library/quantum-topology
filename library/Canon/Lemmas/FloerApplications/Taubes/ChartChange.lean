/-
At a holomorphic point the linearised equation of a curve does not depend on the chart.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Change of chart in the linearised equation

`linearisedEquation` differentiates a section, and the structure, in the chart at the point of the
curve.  Read in any other chart `x₀` the same expression is the image of it under the change of
charts, where the curve satisfies its equation `du + J̃ du i = 0`: the second derivatives of the
change of charts cancel by their symmetry and by that equation.

## Main results

* `FarFloer.Taubes.linearisedEquation_chartChange`: the change of chart.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- The structures read in two charts are conjugate by the derivative of the change of charts. -/
theorem structureInChart_change {x x₀ q : M} (hq : q ∈ (extChartAt (𝓡 3) x).source)
    (hq₀ : q ∈ (extChartAt (𝓡 3) x₀).source) (e : ℝ × Space) :
    structureInChart α J x₀ (extChartAt (𝓡 3) x₀ q) (e.1, tangentCoordChange (𝓡 3) x x₀ q e.2) =
      ((structureInChart α J x (extChartAt (𝓡 3) x q) e).1,
        tangentCoordChange (𝓡 3) x x₀ q (structureInChart α J x (extChartAt (𝓡 3) x q) e).2) := by
  have hqq : q ∈ (extChartAt (𝓡 3) q).source := mem_extChartAt_source q
  have e1 : tangentCoordChange (𝓡 3) x₀ q q (tangentCoordChange (𝓡 3) x x₀ q e.2) =
      tangentCoordChange (𝓡 3) x q q e.2 := tangentCoordChange_comp ⟨⟨hq, hq₀⟩, hqq⟩
  have e2 : ∀ w, tangentCoordChange (𝓡 3) x x₀ q (tangentCoordChange (𝓡 3) q x q w) =
      tangentCoordChange (𝓡 3) q x₀ q w := fun w => tangentCoordChange_comp ⟨⟨hqq, hq⟩, hq₀⟩
  simp only [structureInChart, (extChartAt (𝓡 3) x₀).left_inv hq₀,
    (extChartAt (𝓡 3) x).left_inv hq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map, ContinuousLinearMap.id_apply, e1, e2]

/-- The change of the chart at `x` to the chart at `x₀` near the point: its derivative is the
change of coordinates of vectors, and it is twice continuously differentiable. -/
theorem chartChange_spec {x x₀ : M} (hx₀ : x ∈ (extChartAt (𝓡 3) x₀).source) :
    let Φ : Space → Space := fun w => extChartAt (𝓡 3) x₀ ((extChartAt (𝓡 3) x).symm w)
    (∀ᶠ w in 𝓝 (extChartAt (𝓡 3) x x),
      (extChartAt (𝓡 3) x).symm w ∈ (extChartAt (𝓡 3) x).source ∧
      (extChartAt (𝓡 3) x).symm w ∈ (extChartAt (𝓡 3) x₀).source ∧
      extChartAt (𝓡 3) x ((extChartAt (𝓡 3) x).symm w) = w) ∧
    (∀ᶠ w in 𝓝 (extChartAt (𝓡 3) x x),
      fderiv ℝ Φ w = tangentCoordChange (𝓡 3) x x₀ ((extChartAt (𝓡 3) x).symm w)) ∧
    ContDiffAt ℝ 2 Φ (extChartAt (𝓡 3) x x) := by
  intro Φ
  have hx : x ∈ (extChartAt (𝓡 3) x).source := mem_extChartAt_source x
  set y : Space := extChartAt (𝓡 3) x x
  have hU : ∀ᶠ w in 𝓝 y, (extChartAt (𝓡 3) x).symm w ∈ (extChartAt (𝓡 3) x).source ∧
      (extChartAt (𝓡 3) x).symm w ∈ (extChartAt (𝓡 3) x₀).source ∧
      extChartAt (𝓡 3) x ((extChartAt (𝓡 3) x).symm w) = w := by
    have h1 : (extChartAt (𝓡 3) x).target ∈ 𝓝 y :=
      (isOpen_extChartAt_target x).mem_nhds ((extChartAt (𝓡 3) x).map_source hx)
    have h2 : ∀ᶠ w in 𝓝 y, (extChartAt (𝓡 3) x).symm w ∈ (extChartAt (𝓡 3) x₀).source :=
      (continuousAt_extChartAt_symm x).preimage_mem_nhds
        ((isOpen_extChartAt_source x₀).mem_nhds (by
          rw [(extChartAt (𝓡 3) x).left_inv hx]; exact hx₀))
    filter_upwards [h1, h2] with w hw hw'
    exact ⟨(extChartAt (𝓡 3) x).map_target hw, hw', (extChartAt (𝓡 3) x).right_inv hw⟩
  have hΦ1 : ∀ᶠ w in 𝓝 y,
      fderiv ℝ Φ w = tangentCoordChange (𝓡 3) x x₀ ((extChartAt (𝓡 3) x).symm w) := by
    filter_upwards [hU] with w ⟨ha, hb, hc⟩
    have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := x) (y := x₀) ⟨ha, hb⟩
    rw [hc, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hd
    exact hd.fderiv
  have hΦ2 : ContDiffAt ℝ 2 Φ y := by
    have := contDiffWithinAt_ext_coord_change (n := ∞) (I := 𝓡 3) x₀ x
      (show y ∈ ((extChartAt (𝓡 3) x).symm ≫ extChartAt (𝓡 3) x₀).source by
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
        exact ⟨(extChartAt (𝓡 3) x).map_source hx, by
          rw [mem_preimage, (extChartAt (𝓡 3) x).left_inv hx]; exact hx₀⟩)
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at this
    exact this.of_le (by norm_cast)
  exact ⟨hU, hΦ1, hΦ2⟩

/-- The derivative of the conjugation `N₀ (Φ w) ∘ DΦ = DΦ ∘ N w` of two fields of operators by
the change of variables `Φ`. -/
theorem fderiv_conjugation {Φ : Space → Space} {y : Space} {Q : Space →L[ℝ] Space}
    {H : Space →L[ℝ] Space →L[ℝ] Space} {N N₀ : Space → ℝ × Space →L[ℝ] ℝ × Space}
    (hΦd : HasFDerivAt Φ Q y) (hdΦ : HasFDerivAt (fderiv ℝ Φ) H y) (hN : DifferentiableAt ℝ N y)
    (hN₀ : DifferentiableAt ℝ N₀ (Φ y)) (e : ℝ × Space) (a : Space)
    (heq : (fun w => N₀ (Φ w) (e.1, fderiv ℝ Φ w e.2)) =ᶠ[𝓝 y]
      fun w => ((N w e).1, fderiv ℝ Φ w (N w e).2)) :
    N₀ (Φ y) ((0 : ℝ), H a e.2) + fderiv ℝ N₀ (Φ y) (Q a) (e.1, Q e.2) =
      ((fderiv ℝ N y a e).1, Q (fderiv ℝ N y a e).2 + H a (N y e).2) := by
  have he : HasFDerivAt (fun w => (e.1, fderiv ℝ Φ w e.2))
      ((0 : Space →L[ℝ] ℝ).prod (H.flip e.2)) y := by
    refine (hasFDerivAt_const e.1 y).prodMk ?_
    simpa using hdΦ.clm_apply (hasFDerivAt_const e.2 y)
  have hl := (hN₀.hasFDerivAt.comp y hΦd).clm_apply he
  have hNe := hN.hasFDerivAt.clm_apply (hasFDerivAt_const e y)
  have hr := hNe.fst.prodMk (hdΦ.clm_apply hNe.snd)
  have huniq := hl.unique (hr.congr_of_eventuallyEq heq)
  have := congrArg (fun T : Space →L[ℝ] ℝ × Space => T a) huniq
  simpa [hΦd.fderiv] using this

/-- The derivative of a section in a second chart: the chain rule. -/
theorem hasMFDerivAt_fderiv_apply {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {c s : D → Space} {A B : ℂ →L[ℝ] Space} {z : D} {Φ : Space → Space} {y : Space}
    {H : Space →L[ℝ] Space →L[ℝ] Space} (hy : c z = y)
    (hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) c z A) (hs : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) s z B)
    (hdΦ : HasFDerivAt (fderiv ℝ Φ) H y) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun z' => fderiv ℝ Φ (c z') (s z')) z
      (((fderiv ℝ Φ y).comp (ContinuousLinearMap.snd ℝ Space Space) +
        (H.comp (ContinuousLinearMap.fst ℝ Space Space)).flip (s z)).comp (A.prod B)) := by
  subst hy
  have hK : HasFDerivAt (fun p : Space × Space => fderiv ℝ Φ p.1 p.2)
      ((fderiv ℝ Φ (c z)).comp (ContinuousLinearMap.snd ℝ Space Space) +
        (H.comp (ContinuousLinearMap.fst ℝ Space Space)).flip (s z)) (c z, s z) :=
    HasFDerivAt.clm_apply (c := fun p : Space × Space => fderiv ℝ Φ p.1)
      (hdΦ.comp (c z, s z) (hasFDerivAt_fst (p := (c z, s z))))
      (hasFDerivAt_snd (p := (c z, s z)))
  exact hK.hasMFDerivAt.comp z (f := fun z' => (c z', s z'))
    ⟨hc.1.prodMk hs.1, hc.2.prodMk hs.2⟩

/-- **The linearised equation does not depend on the chart**: at a point where the curve satisfies
its equation, the section, the structure and the curve read in the chart at `x₀` give the image of
`linearisedEquation` under the change of charts. -/
theorem linearisedEquation_chartChange (v : Parametrisation M) (η : v.Domain → ℝ × Space)
    (z : v.Domain) {x₀ : M} (hx₀ : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (v.map z').2) z)
    (hη : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
      (fun z' => tangentCoordChange (𝓡 3) (v.map z').2 (v.map z).2 (v.map z').2 (η z').2) z)
    (hN : DifferentiableAt ℝ (structureInChart α J (v.map z).2)
      (extChartAt (𝓡 3) (v.map z).2 (v.map z).2))
    (hN₀ : DifferentiableAt ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ (v.map z).2))
    (hol : ∀ h : ℂ, curveDeriv v z h +
      complexStructure α J (v.map z).2 (curveDeriv v z (Complex.I * h)) = 0) (h : ℂ) :
    let x := (v.map z).2
    let L := (ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x x₀ x)
    let dη : ℂ →L[ℝ] ℝ × Space :=
      (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (η z').1) z).prod
        (show ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
          (fun z' => tangentCoordChange (𝓡 3) (v.map z').2 x₀ (v.map z').2 (η z').2) z)
    dη h + structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x) (dη (Complex.I * h)) +
        fderiv ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ x) (L (η z)).2
          (L (curveDeriv v z (Complex.I * h))) =
      L (linearisedEquation α J v η z h) := by
  intro x L dη
  have hx : x ∈ (extChartAt (𝓡 3) x).source := mem_extChartAt_source x
  set y : Space := extChartAt (𝓡 3) x x
  set Φ : Space → Space := fun w => extChartAt (𝓡 3) x₀ ((extChartAt (𝓡 3) x).symm w)
  set Q := tangentCoordChange (𝓡 3) x x₀ x
  set H : Space →L[ℝ] Space →L[ℝ] Space := fderiv ℝ (fderiv ℝ Φ) y
  -- the change of charts
  obtain ⟨hU, hΦ1, hΦ2⟩ := chartChange_spec hx₀
  have hQ : fderiv ℝ Φ y = Q := by
    rw [hΦ1.self_of_nhds, (extChartAt (𝓡 3) x).left_inv hx]
  have hsymm : ∀ a b, H a b = H b a := fun a b =>
    (hΦ2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq a b
  have hdΦ : HasFDerivAt (fderiv ℝ Φ) H y :=
    ((hΦ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦy : Φ y = extChartAt (𝓡 3) x₀ x := by
    simp only [Φ, y, (extChartAt (𝓡 3) x).left_inv hx]
  -- the derivative of the conjugation of the structures
  set N := structureInChart α J x
  set N₀ := structureInChart α J x₀
  have hNy : N y = complexStructure α J x := by
    refine ContinuousLinearMap.ext fun e => ?_
    simp only [N, y, structureInChart, (extChartAt (𝓡 3) x).left_inv hx,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map,
      ContinuousLinearMap.id_apply, tangentCoordChange_self hx]
  have conj : ∀ e : ℝ × Space, N₀ (Φ y) (e.1, Q e.2) = ((N y e).1, Q (N y e).2) := by
    intro e
    rw [hΦy]
    exact structureInChart_change hx hx₀ e
  have key : ∀ e : ℝ × Space,
      N₀ (Φ y) ((0 : ℝ), H (η z).2 e.2) +
          fderiv ℝ N₀ (Φ y) (Q (η z).2) (e.1, Q e.2) =
        ((fderiv ℝ N y (η z).2 e).1, Q (fderiv ℝ N y (η z).2 e).2 + H (η z).2 (N y e).2) := by
    intro e
    refine fderiv_conjugation (hQ ▸ (hΦ2.differentiableAt (by norm_num)).hasFDerivAt) hdΦ hN
      (hΦy ▸ hN₀) e _ ?_
    filter_upwards [hU, hΦ1] with w ⟨ha, hb, hc⟩ hw
    have := structureInChart_change (α := α) (J := J) ha hb e
    rw [hc] at this
    rw [hw]
    exact this
  -- the section in the two charts
  set s : v.Domain → Space :=
    fun z' => tangentCoordChange (𝓡 3) (v.map z').2 x (v.map z').2 (η z').2
  set c : v.Domain → Space := fun z' => extChartAt (𝓡 3) x (v.map z').2
  have hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) c z (v.projDeriv z) := by
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓡 3) (mem_chart_source _ x)).hasMFDerivAt.comp z
      hv.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h1
    exact h1
  have hs₀ : (fun z' => tangentCoordChange (𝓡 3) (v.map z').2 x₀ (v.map z').2 (η z').2) =ᶠ[𝓝 z]
      fun z' => fderiv ℝ Φ (c z') (s z') := by
    have hcont : ContinuousAt (fun z' => (v.map z').2) z := hv.continuousAt
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hΦ1.and hU),
      hcont.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hx),
      hcont.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hx₀)] with z' hz hz₁ hz₀
    rw [hz.1, (extChartAt (𝓡 3) x).left_inv hz₁]
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hz₁⟩, hz₀⟩).symm
  have hsz : s z = (η z).2 := tangentCoordChange_self hx
  have hd₀ := (hasMFDerivAt_fderiv_apply (c := c) (s := s) (y := y) rfl hc hη.hasMFDerivAt
    hdΦ).congr_of_eventuallyEq hs₀
  have hdη : ∀ k : ℂ, dη k = ((alongDeriv v η z k).1,
      Q (alongDeriv v η z k).2 + H (v.projDeriv z k) (η z).2) := fun k => by
    refine Prod.ext rfl ?_
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) _ z k = _
    rw [hd₀.mfderiv, ← hsz, ← hQ]
    rfl
  -- the computation
  have hI := congrArg Prod.snd (hol h)
  rw [← hNy] at hI
  set A := curveDeriv v z (Complex.I * h)
  set B := alongDeriv v η z (Complex.I * h)
  have hkey := key A
  have hB := conj B
  have hlin : N₀ (Φ y) (B.1, Q B.2 + H A.2 (η z).2) =
      N₀ (Φ y) (B.1, Q B.2) + N₀ (Φ y) ((0 : ℝ), H (η z).2 A.2) := by
    rw [← map_add, hsymm A.2]
    simp
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, mulI, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_add, hdη]
  rw [← hΦy, ← hNy]
  show _ + N₀ (Φ y) (B.1, Q B.2 + H A.2 (η z).2) + fderiv ℝ N₀ (Φ y) (Q (η z).2) (A.1, Q A.2) = _
  rw [hlin, hB, add_assoc, add_assoc, hkey]
  have hz : H (v.projDeriv z h) (η z).2 + H (η z).2 (N y A).2 = 0 := by
    rw [hsymm (v.projDeriv z h), ← map_add]
    exact (congrArg (H (η z).2) hI).trans (map_zero _)
  refine Prod.ext ?_ ?_
  · simp [L, A, B, N, y, x, add_assoc]
  · show Q (alongDeriv v η z h).2 + H (v.projDeriv z h) (η z).2 +
        (Q (N y B).2 + (Q (fderiv ℝ N y (η z).2 A).2 + H (η z).2 (N y A).2)) =
      Q (alongDeriv v η z h).2 + Q (N y B).2 + Q (fderiv ℝ N y (η z).2 A).2
    linear_combination (norm := abel) hz

end FarFloer.Taubes

end
