/-
An injective continuous map of a plane open set into a surface is made a local diffeomorphism near
a compact set by an isotopy of the surface.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Smoothing a plane chart of a surface

The plane open set is embedded in the interior of the model half-space or quadrant, and its image
in the surface gets charts from it.  The identity from this second structure to the given one is
made a local diffeomorphism near the compact set by a motion supported in the image
(`Canon.exists_motion_localDiffeomorphAt`).

## Main result

* `BordismPresentation.Twist.exists_isotopy_isLocalDiffeomorphAt`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace BordismPresentation.Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S]

/-- A space regarded as a charted space by chosen charts at its points. -/
@[nolint unusedArguments]
def Recharted (c : S → OpenPartialHomeomorph S H) (_hc : ∀ x, x ∈ (c x).source) : Type _ :=
  S

variable (c : S → OpenPartialHomeomorph S H) (hc : ∀ x, x ∈ (c x).source)

instance : TopologicalSpace (Recharted c hc) :=
  inferInstanceAs (TopologicalSpace S)

instance [T2Space S] : T2Space (Recharted c hc) :=
  inferInstanceAs (T2Space S)

instance [CompactSpace S] : CompactSpace (Recharted c hc) :=
  inferInstanceAs (CompactSpace S)

/-- The identity from the recharted space to the space. -/
def Recharted.homeo : Recharted c hc ≃ₜ S :=
  Homeomorph.refl S

instance : ChartedSpace H (Recharted c hc) where
  atlas := range c
  chartAt := c
  mem_chart_source := hc
  chart_mem_atlas x := mem_range_self x

variable [T2Space S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An injective continuous map of a bounded open set of the plane into the interior of a compact
surface becomes a local diffeomorphism near a compact part of the set after an isotopy of the
surface supported in its image. -/
theorem exists_isotopy_isLocalDiffeomorphAt (hE : Module.finrank ℝ E = 2) {W C : Set ℂ}
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) {ψ : ℂ → S} (hψ : ContinuousOn ψ W)
    (hi : InjOn ψ W) (hint : ∀ z ∈ W, I.IsInteriorPoint (ψ z)) (hC : IsCompact C) (hCW : C ⊆ W) :
    ∃ T : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => T p.1 p.2) ∧
      T 0 = 1 ∧ (∀ t, ∀ x, x ∉ ψ '' W → T t x = x) ∧
      ∀ z ∈ C, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ (T 1 ∘ ψ) z := by
  classical
  obtain ⟨e, hes, het, hee⟩ := exists_openPartialHomeomorph hE hW hψ hi hint
  -- the plane set in the interior of the model
  obtain ⟨p, hp⟩ := I.nonempty_interior
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  obtain ⟨R, hR0, hR⟩ := hWb.exists_pos_norm_le
  set L : ℂ ≃L[ℝ] E := planeEquiv hE
  set ε : ℝ := η / (2 * (‖(L : ℂ →L[ℝ] E)‖ + 1) * R) with hεdef
  have hε : 0 < ε := by positivity
  let j : ℂ ≃ₜ E := L.toHomeomorph.trans ((Homeomorph.smulOfNeZero ε hε.ne').trans
    (Homeomorph.addLeft p))
  have hj : ∀ z, j z = p + ε • L z := fun z => rfl
  have hjs : ∀ v, j.symm v = L.symm (ε⁻¹ • (-p + v)) := fun v => rfl
  have hjW : ∀ z ∈ W, j z ∈ interior (range I) := fun z hz => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, hj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      hε.le]
    have h1 : ‖L z‖ ≤ ‖(L : ℂ →L[ℝ] E)‖ * R := ((L : ℂ →L[ℝ] E).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))
    have h2 : ‖L z‖ < 2 * (‖(L : ℂ →L[ℝ] E)‖ + 1) * R := by
      nlinarith [norm_nonneg (L : ℂ →L[ℝ] E), norm_nonneg (L z)]
    calc ε * ‖L z‖ < ε * (2 * (‖(L : ℂ →L[ℝ] E)‖ + 1) * R) := mul_lt_mul_of_pos_left h2 hε
      _ = η := by rw [hεdef]; field_simp
  let J : OpenPartialHomeomorph E H :=
    { toFun := I.symm
      invFun := I
      source := interior (range I)
      target := I ⁻¹' interior (range I)
      map_source' := fun v hv => show I (I.symm v) ∈ interior (range I) by
        rwa [I.right_inv (interior_subset hv)]
      map_target' := fun x hx => hx
      left_inv' := fun v hv => I.right_inv (interior_subset hv)
      right_inv' := fun x _ => I.left_inv x
      open_source := isOpen_interior
      open_target := isOpen_interior.preimage I.continuous
      continuousOn_toFun := I.continuous_symm.continuousOn
      continuousOn_invFun := I.continuous.continuousOn }
  let cV : OpenPartialHomeomorph S H := e.symm.trans (j.toOpenPartialHomeomorph.trans J)
  have hcVs : cV.source = ψ '' W := by
    ext x
    simp only [cV, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, het,
      mem_inter_iff, mem_preimage, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and]
    refine ⟨fun h => h.1, fun h => ⟨h, hjW _ ?_⟩⟩
    rw [← hes]
    exact e.map_target (het.symm ▸ h)
  let ch : S → OpenPartialHomeomorph S H := fun x => if x ∈ ψ '' W then cV else chartAt H x
  have hch : ∀ x, x ∈ (ch x).source := fun x => by
    simp only [ch]
    split_ifs with h
    · rwa [hcVs]
    · exact mem_chart_source H x
  have hin : ∀ x ∈ ψ '' W, e.symm x ∈ W := fun x hx => hes ▸ e.map_target (het.symm ▸ hx)
  have hext : ∀ x : Recharted ch hch, (x : S) ∈ ψ '' W →
      (∀ y : S, y ∈ ψ '' W → extChartAt I x y = j (e.symm y)) ∧
      ∀ v ∈ interior (range I), (extChartAt I x).symm v = e (j.symm v) := fun x hx => by
    have h : chartAt H x = cV := show ch x = cV from if_pos hx
    constructor
    · intro y hy
      show I (chartAt H x y) = _
      rw [h]
      exact I.right_inv (interior_subset (hjW _ (hin y hy)))
    · intro v hv
      show (chartAt H x).symm (I.symm v) = _
      rw [h]
      show e (j.symm (I (I.symm v))) = _
      rw [I.right_inv (interior_subset hv)]
  -- the chart of the second structure
  let pd : PartialDiffeomorph I 𝓘(ℝ, ℂ) (Recharted ch hch) ℂ ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := by
        intro x hx
        have hx' : (x : S) ∈ ψ '' W := het ▸ hx
        obtain ⟨h1, h2⟩ := hext x hx'
        refine ContMDiffAt.contMDiffWithinAt ?_
        rw [contMDiffAt_iff]
        refine ⟨e.symm.continuousAt hx, ?_⟩
        have hv : extChartAt I x x ∈ interior (range I) := by
          rw [h1 x hx']
          exact hjW _ (hin x hx')
        have hjd : ContDiff ℝ ∞ (fun v => j.symm v) := by
          simp only [hjs]
          exact L.symm.contDiff.comp ((contDiff_const.add contDiff_id).const_smul ε⁻¹)
        refine (hjd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
        filter_upwards [isOpen_interior.mem_nhds hv,
          (j.symm.continuous.continuousAt (x := extChartAt I x x)).preimage_mem_nhds
            (hW.mem_nhds (show j.symm (extChartAt I x x) ∈ W by
              rw [h1 x hx', j.symm_apply_apply]
              exact hin x hx'))] with v hv' hvW
        show e.symm ((extChartAt I x).symm v) = j.symm v
        rw [h2 v hv']
        exact e.left_inv (hes.symm ▸ hvW)
      contMDiffOn_invFun := by
        intro z hz
        have hzW : z ∈ W := hes ▸ hz
        have hzI : ψ z ∈ ψ '' W := mem_image_of_mem ψ hzW
        refine ContMDiffAt.contMDiffWithinAt ?_
        rw [contMDiffAt_iff]
        refine ⟨e.continuousAt hz, ?_⟩
        have hjd : ContDiff ℝ ∞ (fun v => j v) := by
          simp only [hj]
          exact contDiff_const.add (L.contDiff.const_smul ε)
        refine (hjd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
          id_eq]
        filter_upwards [hW.mem_nhds hzW] with w hw
        obtain ⟨h1, -⟩ := hext (e z) (by rw [hee]; exact hzI)
        show extChartAt I (show Recharted ch hch from e z) (e w) = j w
        refine (h1 _ ?_).trans (congrArg j (e.left_inv (hes.symm ▸ hw)))
        rw [hee]
        exact mem_image_of_mem ψ hw }
  -- the motion
  have hC' : IsCompact (ψ '' C) := hC.image_of_continuousOn (hψ.mono hCW)
  obtain ⟨T, hT, hTb, hT0, hTV, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := I)
    (Recharted.homeo ch hch) (K := ∅) (C := ψ '' C) (U := ψ '' W)
    isClosed_empty (fun x hx => absurd hx (notMem_empty x)) hC'
    (fun x hx => ⟨pd, show x ∈ e.target from het.symm ▸ image_mono hCW hx,
      fun y hy => show y ∈ ψ '' W from het ▸ hy⟩)
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact exists_planeChart hE (hint z (hCW hz)))
  have hT' : Continuous fun p : unitInterval × S => (T p.1 p.2 : S) := hT
  let F : unitInterval → S ≃ₜ S := fun u => (show Continuous (Equiv.ofBijective
      (fun x : S => (T u x : S)) (hTb u)) from
    hT'.comp (Continuous.prodMk_right u)).homeoOfEquivCompactToT2
  refine ⟨F, hT', Homeomorph.ext hT0, hTV, fun z hz => ?_⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ pd.symm z :=
    ⟨pd.symm, show z ∈ e.source from hes.symm ▸ hCW hz, fun _ _ => rfl⟩
  have h2 : IsLocalDiffeomorphAt I I ∞ (fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x))
      (pd.symm z) :=
    hTd _ (Or.inr ⟨z, hz, (hee z).symm⟩)
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞
      ((fun x : Recharted ch hch => Recharted.homeo ch hch (T 1 x)) ∘ pd.symm) z :=
        h1.comp (K := I) (P := S) h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show T 1 (ψ w) = T 1 (e w)
  rw [hee]

end BordismPresentation.Twist
