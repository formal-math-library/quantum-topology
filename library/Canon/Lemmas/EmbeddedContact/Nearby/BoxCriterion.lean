/-
A criterion for normal discs in charts with uniform bounds.
-/
import Canon.Lemmas.EmbeddedContact.Ends.ChartDeriv
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBox
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LocalAddition
import Canon.Lemmas.EmbeddedContact.Nearby.BoxCriterion.Basic

/-!
# A criterion for normal discs in charts

Over a part of the surface in which the curve and the frame of its normal planes have bounded
derivatives in a chart, and the frame stays transverse to the curve, the small normal discs have
uniform bounds.

## Main definitions

* `EmbeddedContact.frameInChart x₀ α J e z`: the multiples of the frame, in the chart at `x₀`.

## Main results

* `EmbeddedContact.hasFDerivAt_curve`: the derivative of a curve in a chart.
* `EmbeddedContact.exists_isNormalBox_of_isBoundedMap`: the criterion.
-/

universe u

open Complex FarFloer.Taubes Filter Manifold Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

section Moves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem moveDeriv_apply (N : F × F → F) (V : F) (A : ℂ × ℂ →L[ℝ] ℝ × F)
    (W' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ × F) (w a b : ℂ) : moveDeriv N V A W' w (a, b) =
      ((A (a, b)).1 + (W' a w).1, fderiv ℝ N (V, (A (0, w)).2)
        ((A (a, 0)).2, (A (0, b)).2 + (W' a w).2)) := by
  have h (x y : F) : ContinuousLinearMap.inl ℝ F F x + ContinuousLinearMap.inr ℝ F F y = (x, y) :=
    by simp
  exact Prod.ext (add_zero _)
    ((zero_add _).trans (congrArg (fderiv ℝ N (V, (A (0, w)).2)) (h _ _)))

theorem hasFDerivAt_move {N : F × F → F} {h : ℂ → ℝ} {V : ℂ → F} {W : ℂ → ℂ →L[ℝ] ℝ × F}
    {h' : ℂ →L[ℝ] ℝ} {V' : ℂ →L[ℝ] F} {W' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ × F} {ζ w : ℂ}
    (hh : HasFDerivAt h h' ζ) (hV : HasFDerivAt V V' ζ) (hW : HasFDerivAt W W' ζ)
    (hN : DifferentiableAt ℝ N (V ζ, (W ζ w).2)) :
    HasFDerivAt (fun x : ℂ × ℂ => (h x.1 + (W x.1 x.2).1, N (V x.1, (W x.1 x.2).2)))
      (moveDeriv N (V ζ) ((h'.prod V').coprod (W ζ)) W' w) (ζ, w) := by
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => W x.1) (W'.comp (.fst ℝ ℂ ℂ)) (ζ, w) :=
    hW.comp (ζ, w) hasFDerivAt_fst
  have h2 := h1.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (ζ, w)))
  have h3 := ((hh.comp (ζ, w) hasFDerivAt_fst).add (hasFDerivAt_fst.comp (ζ, w) h2)).prodMk
    (hN.hasFDerivAt.comp (ζ, w) ((hV.comp (ζ, w) hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd.comp (ζ, w) h2)))
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨a, b⟩ := x
  rw [moveDeriv_apply]
  simp [add_assoc]

end Moves

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {x₀ : M} {E : TangentBundle (𝓡 3) M → M}

/-- The derivative of a curve in a chart and a coordinate of the surface. -/
theorem hasFDerivAt_curve {u : Parametrisation M} {κ : ℂ → u.Domain} {ζ : ℂ} {D : ℂ →L[ℝ] ℂ}
    (hκ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ D)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map (κ ζ))
    (hx : (u.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    HasFDerivAt (fun ζ => ((u.map (κ ζ)).1, extChartAt (𝓡 3) x₀ (u.map (κ ζ)).2))
      (((lineChange (u.map (κ ζ)).2 x₀ (u.map (κ ζ)).2).comp (curveDeriv u (κ ζ))).comp D) ζ := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Space) (extChartAt (𝓡 3) x₀) (u.map (κ ζ)).2
      (tangentCoordChange (𝓡 3) (u.map (κ ζ)).2 x₀ (u.map (κ ζ)).2) := by
    rw [extChartAt_source] at hx
    rw [← mfderiv_extChartAt_eq_tangentCoordChange hx]
    exact (mdifferentiableAt_extChartAt hx).hasMFDerivAt
  exact ((hu.fst.hasMFDerivAt.comp ζ hκ).hasFDerivAt).prodMk
    ((h1.comp (κ ζ) hu.snd.hasMFDerivAt).comp ζ hκ).hasFDerivAt

variable (x₀ E) in
/-- A local addition in the chart at `x₀`. -/
def chartAddition (q : Space × Space) : Space := extChartAt (𝓡 3) x₀ (E (chartVector x₀ q.1 q.2))

variable (x₀ E) in
/-- The part of the tangent bundle over the chart at `x₀` where a local addition is smooth and has
values in the chart. -/
def additionDomain : Set (Space × Space) :=
  (extChartAt (𝓡 3) x₀).target ×ˢ univ ∩ (fun q => chartVector x₀ q.1 q.2) ⁻¹'
    (interior {w | ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ E w} ∩ E ⁻¹' (extChartAt (𝓡 3) x₀).source)

theorem isOpen_additionDomain : IsOpen (additionDomain x₀ E) :=
  (contMDiffOn_chartVector x₀).continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target x₀).prod isOpen_univ) (ContinuousOn.isOpen_inter_preimage
      (fun _ hw => (interior_subset hw).continuousAt.continuousWithinAt) isOpen_interior
        (isOpen_extChartAt_source x₀))

theorem mem_additionDomain (hE : IsLocalAddition E) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) : (y, 0) ∈ additionDomain x₀ E := by
  refine ⟨⟨hy, mem_univ _⟩, ?_⟩
  have h3 : chartVector x₀ y 0 = ⟨(extChartAt (𝓡 3) x₀).symm y, 0⟩ := by
    simp only [chartVector, map_zero]
    rfl
  rw [mem_preimage, h3]
  refine ⟨mem_interior_iff_mem_nhds.2 (hE.contMDiffAt _), ?_⟩
  rw [mem_preimage, hE.apply_zero]
  exact (extChartAt (𝓡 3) x₀).map_target hy

theorem contMDiffAt_chartVector {q : Space × Space} (hq : q ∈ additionDomain x₀ E) :
    ContMDiffAt 𝓘(ℝ, Space × Space) (𝓡 3) ∞
      (fun q : Space × Space => E (chartVector x₀ q.1 q.2)) q :=
  have h : ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ E (chartVector x₀ q.1 q.2) := interior_subset hq.2.1
  h.comp q ((contMDiffOn_chartVector x₀).contMDiffAt
    (((isOpen_extChartAt_target x₀).prod isOpen_univ).mem_nhds hq.1))

theorem contDiffOn_chartAddition : ContDiffOn ℝ ∞ (chartAddition x₀ E) (additionDomain x₀ E) := by
  intro q hq
  have h1 := hq.2.2
  rw [mem_preimage, extChartAt_source] at h1
  exact ((contMDiffAt_extChartAt' h1).comp q
    (contMDiffAt_chartVector hq)).contDiffAt.contDiffWithinAt

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}

theorem chartVector_frameInChart {z : v.Domain}
    (hz : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (w : ℂ) :
    chartVector x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (frameInChart x₀ α J e z w).2 =
      ⟨(v.map z).2, (frameSection α J v e (fun _ => w) () z).2⟩ := by
  rw [chartVector_extChartAt hz]
  exact congrArg (Bundle.TotalSpace.mk _) ((tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _)))

/-- The points of the normal discs in a chart. -/
theorem constantMove_map {z : v.Domain} (hz : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (w : ℂ) :
    (constantMove α J E v e w).map z = ((v.map z).1 + (frameInChart x₀ α J e z w).1,
      E (chartVector x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (frameInChart x₀ α J e z w).2)) :=
  Prod.ext rfl (congrArg E (chartVector_frameInChart hz w).symm)

theorem normalDerivInChart_eq {κ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ}
    (hκ : IsCoordinate v Y κ b Ω) (hx : ∀ ζ ∈ Ω, (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source)
    {ζ w : ℂ} (hζ : ζ ∈ Ω) {h' : ℂ →L[ℝ] ℝ} {V' : ℂ →L[ℝ] Space} {W' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ × Space}
    (hh : HasFDerivAt (fun ζ => (v.map (κ ζ)).1) h' ζ)
    (hV : HasFDerivAt (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) V' ζ)
    (hW : HasFDerivAt (fun ζ => frameInChart x₀ α J e (κ ζ)) W' ζ)
    (hq : (extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2, (frameInChart x₀ α J e (κ ζ) w).2) ∈
      additionDomain x₀ E) :
    normalDerivInChart α J E v e Y x₀ (κ ζ) w =
      (chartAddition x₀ E (extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2, (frameInChart x₀ α J e (κ ζ) w).2),
        (moveDeriv (chartAddition x₀ E) (extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2)
          ((h'.prod V').coprod (frameInChart x₀ α J e (κ ζ))) W' w).comp
            ((conj (b ζ))⁻¹ • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
              (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ))) := by
  set V := fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2
  set W := fun ζ => frameInChart x₀ α J e (κ ζ)
  set u := constantMove α J E v e w
  set L := moveDeriv (chartAddition x₀ E) (V ζ) ((h'.prod V').coprod (W ζ)) W' w
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => ((v.map (κ x.1)).1 + (W x.1 x.2).1,
      chartAddition x₀ E (V x.1, (W x.1 x.2).2))) L (ζ, w) :=
    hasFDerivAt_move hh hV hW ((contDiffOn_chartAddition.contDiffAt
      (isOpen_additionDomain.mem_nhds hq)).differentiableAt (by simp))
  have hu (ζ : ℂ) (hζ : ζ ∈ Ω) (w : ℂ) :=
    constantMove_map (α := α) (J := J) (E := E) (e := e) (hx ζ hζ) w
  have h2 := ((contMDiffAt_chartVector hq).mdifferentiableAt (by simp))
  -- the moved curve is differentiable
  have hV0 : DifferentiableAt ℝ V ζ := hV.differentiableAt
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map (κ ζ) := by
    obtain ⟨Φ, hΦ, hΦ', h⟩ := hκ.exists_inverse hζ
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun ζ => ((v.map (κ ζ)).1 + (W ζ w).1, E (chartVector x₀ (V ζ) (W ζ w).2))) (Φ (κ ζ)) := by
      rw [hΦ]
      have h5 : DifferentiableAt ℝ (fun ζ => W ζ w) ζ :=
        (hW.clm_apply (hasFDerivAt_const w ζ)).differentiableAt
      exact (hh.differentiableAt.add h5.fst).mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := fun q : Space × Space => E (chartVector x₀ q.1 q.2)) ζ h2
          (hV0.prodMk h5.snd).mdifferentiableAt)
    refine (h4.comp (κ ζ) (hΦ'.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    have h6 : Φ ⁻¹' Ω ∈ 𝓝 (κ ζ) := hΦ'.continuousAt (by rw [hΦ]; exact hκ.isOpen.mem_nhds hζ)
    filter_upwards [h, h6] with z hz hz'
    conv_lhs => rw [← hz]
    exact hu (Φ z) hz' w
  have hs (w : ℂ) (hw : (V ζ, (W ζ w).2) ∈ additionDomain x₀ E) :
      ((constantMove α J E v e w).map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source := by
    rw [hu ζ hζ w]
    exact hw.2.2
  have hκ' := (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)
  have h7 := hasFDerivAt_curve (u := u) (κ := κ) hκ'.hasMFDerivAt h3 (hs w hq)
  have h8 : (fun ζ => ((v.map (κ ζ)).1 + (W ζ w).1, chartAddition x₀ E (V ζ, (W ζ w).2))) =ᶠ[𝓝 ζ]
      fun ζ => ((u.map (κ ζ)).1, extChartAt (𝓡 3) x₀ (u.map (κ ζ)).2) := by
    filter_upwards [hκ.isOpen.mem_nhds hζ] with ζ hζ
    rw [hu ζ hζ w]
    rfl
  have h9 : HasFDerivAt
      (fun ζ => ((v.map (κ ζ)).1 + (W ζ w).1, chartAddition x₀ E (V ζ, (W ζ w).2)))
      (L.comp (.inl ℝ ℂ ℂ)) ζ :=
    h1.comp (f := fun ζ => (ζ, w)) ζ (hasFDerivAt_prodMk_left ζ w)
  have h10 := (h7.congr_of_eventuallyEq h8).unique h9
  have h11 : HasFDerivAt
      (fun w => ((v.map (κ ζ)).1 + (W ζ w).1, chartAddition x₀ E (V ζ, (W ζ w).2)))
      (L.comp (.inr ℝ ℂ ℂ)) w :=
    h1.comp (f := fun w => (ζ, w)) w (hasFDerivAt_prodMk_right ζ w)
  let U : Parametrisation M := planeMap ∅ fun w => (constantMove α J E v e w).map (κ ζ)
  have h12 (w : ℂ) : ((U.map w).1, extChartAt (𝓡 3) x₀ (U.map w).2) =
      ((v.map (κ ζ)).1 + (W ζ w).1, chartAddition x₀ E (V ζ, (W ζ w).2)) := by
    change (((constantMove α J E v e w).map (κ ζ)).1,
        extChartAt (𝓡 3) x₀ ((constantMove α J E v e w).map (κ ζ)).2) = _
    rw [hu ζ hζ w]
    rfl
  have h13 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) U.map w := by
    have h14 : U.map = fun w => ((v.map (κ ζ)).1 + (W ζ w).1,
        E (chartVector x₀ (V ζ) (W ζ w).2)) := funext fun w => hu ζ hζ w
    rw [h14]
    exact ((differentiableAt_const _).add (W ζ).differentiableAt.fst).mdifferentiableAt.prodMk
      (MDifferentiableAt.comp (g := fun q : Space × Space => E (chartVector x₀ q.1 q.2)) w h2
        ((differentiableAt_const _).prodMk (W ζ).differentiableAt.snd).mdifferentiableAt)
  have h14 := (hasFDerivAt_curve (u := U) (κ := id) (hasMFDerivAt_id w) h13 (hs w hq)).unique
    (h11.congr_of_eventuallyEq (.of_forall h12))
  refine Prod.ext (congrArg Prod.snd (h12 w)) (ContinuousLinearMap.ext fun x => ?_)
  have h15 := DFunLike.congr_fun h10 ((conj (b ζ))⁻¹ * x.1)
  have h16 := DFunLike.congr_fun h14 x.2
  have h17 : lineChange (u.map (κ ζ)).2 x₀ (u.map (κ ζ)).2 (curveDeriv u (κ ζ) (Y (κ ζ) * x.1)) =
      L ((conj (b ζ))⁻¹ * x.1, 0) := by
    refine (congrArg (fun a => lineChange (u.map (κ ζ)).2 x₀ (u.map (κ ζ)).2
      (curveDeriv u (κ ζ) a)) ?_).trans h15
    refine Eq.trans ?_ (hκ.mfderiv_apply hζ _).symm
    have h17 : conj (b ζ) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hζ)
    field_simp
  refine (map_add (lineChange (u.map (κ ζ)).2 x₀ (u.map (κ ζ)).2) _ _).trans
    ((congrArg₂ (· + ·) h17 h16).trans ?_)
  refine (map_add L _ _).symm.trans (congrArg L ?_)
  simp

theorem isOpen_isInvertible {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] :
    IsOpen {L : X →L[ℝ] Y | L.IsInvertible} := by
  have := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := X) (F := Y)
  exact this

/-- The derivative of a local addition in a chart, at the zero vectors. -/
theorem fderiv_chartAddition (hE : IsLocalAddition E) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (a w : Space) :
    fderiv ℝ (chartAddition x₀ E) (y, 0) (a, w) = a + w := by
  have h0 := mem_additionDomain hE hy
  have hd := (((contDiffOn_chartAddition (x₀ := x₀) (E := E)).contDiffAt
    (isOpen_additionDomain.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  set x := (extChartAt (𝓡 3) x₀).symm y with hxy
  have hx : x ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  -- the derivative along the manifold
  have h1 : (fun y => chartAddition x₀ E (y, 0)) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y hy
    have h1 : chartVector x₀ y 0 = ⟨(extChartAt (𝓡 3) x₀).symm y, 0⟩ := by
      simp only [chartVector, map_zero]
      rfl
    rw [chartAddition, h1, hE.apply_zero, (extChartAt (𝓡 3) x₀).right_inv hy, id]
  have h2 := DFunLike.congr_fun ((HasFDerivAt.comp (f := fun y => (y, (0 : Space))) y hd
    (hasFDerivAt_prodMk_left y (0 : Space))).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq h1)) a
  -- the derivative along the tangent space
  let T : Space →L[ℝ] Space := tangentCoordChange (𝓡 3) x₀ x x
  let F (w : Space) : M := E ⟨x, w⟩
  have h3 : MDifferentiableAt 𝓘(ℝ, Space) (𝓡 3) F (T 0) := by
    rw [map_zero]
    by_contra h
    obtain ⟨w, hw⟩ := exists_ne (0 : Space)
    refine hw ((hE.mfderiv_zero x w).symm.trans ?_)
    exact DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt h) w
  have hF : F (T 0) = x := (congrArg F (map_zero T)).trans (hE.apply_zero x)
  have h4 := h3.hasMFDerivAt.comp (0 : Space) T.hasMFDerivAt
  have h5 := hasFDerivAt_extChartAt_comp (x₀ := x₀) h4.mdifferentiableAt
    (by rwa [Function.comp_apply, hF])
  have h6 := DFunLike.congr_fun ((HasFDerivAt.comp (f := fun w => (y, w)) (0 : Space) hd
    (hasFDerivAt_prodMk_right y (0 : Space))).unique h5) w
  have h7 : Ends.modelDeriv (F ∘ T) 0 w = T w := by
    refine (DFunLike.congr_fun h4.mfderiv w).trans ?_
    change mfderiv 𝓘(ℝ, Space) (𝓡 3) F (T 0) (T w) = T w
    rw [map_zero]
    exact hE.mfderiv_zero x _
  have h8 : fderiv ℝ (chartAddition x₀ E) (y, 0) (0, w) = w := by
    refine h6.trans ?_
    rw [ContinuousLinearMap.comp_apply, h7, Function.comp_apply, hF]
    exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  rw [show ((a, w) : Space × Space) = (a, 0) + (0, w) by simp, map_add, h8]
  exact congrArg (· + w) h2

theorem moveDeriv_zero (hE : IsLocalAddition E) {y : Space} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (A : ℂ × ℂ →L[ℝ] ℝ × Space) (W' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ × Space) :
    moveDeriv (chartAddition x₀ E) y A W' 0 = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := x
  have h2 : A (a, b) = A (a, 0) + A (0, b) := by rw [← map_add]; simp
  rw [moveDeriv_apply, map_zero, Prod.fst_zero, Prod.snd_zero, add_zero, add_zero]
  have h3 : (A (0, 0)).2 = 0 := by
    rw [show ((0, 0) : ℂ × ℂ) = 0 from rfl, map_zero]
    rfl
  rw [h3]
  refine Prod.ext rfl ((fderiv_chartAddition hE hy _ _).trans ?_)
  rw [h2]
  rfl

/-- The derivative in coordinates as a function of bounded quantities. -/
def jetMap (N : Space × Space → Space)
    (x : (Space × (ℂ × ℂ →L[ℝ] ℝ × Space) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ × Space) × ℂ) × ℂ) :
    Space × (ℂ × ℂ →L[ℝ] ℝ × Space) :=
  (N (x.1.1, (x.1.2.1 (0, x.2)).2), (moveDeriv N x.1.1 x.1.2.1 x.1.2.2.1 x.2).comp
    (x.1.2.2.2 • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ)))

theorem contDiffOn_jetMap {N : Space × Space → Space} {O : Set (Space × Space)} (hO : IsOpen O)
    (hN : ContDiffOn ℝ ∞ N O) :
    ContDiffOn ℝ ∞ (jetMap N) ((fun x => (x.1.1, (x.1.2.1 (0, x.2)).2)) ⁻¹' O) := by
  have h0 : ContDiff ℝ ∞ fun x : (Space × (ℂ × ℂ →L[ℝ] ℝ × Space) ×
      (ℂ →L[ℝ] ℂ →L[ℝ] ℝ × Space) × ℂ) × ℂ => (x.1.1, (x.1.2.1 (0, x.2)).2) := by
    fun_prop
  have h1 := hN.comp h0.contDiffOn (mapsTo_preimage _ _)
  have h2 := (hN.fderiv_of_isOpen hO (m := ∞) le_rfl).comp h0.contDiffOn (mapsTo_preimage _ _)
  refine h1.prodMk ?_
  simp only [moveDeriv]
  simp only [Function.comp_def] at h2
  fun_prop

/-- Smaller discs. -/
theorem IsNormalBox.mono {κ : ℂ → v.Domain} {Ω : Set ℂ} {r r' : ℝ}
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hr : r' ≤ r) : IsNormalBox α J E v e Y r' x₀ κ Ω := by
  obtain ⟨b, hκ, hb⟩ := h.exists_isCoordinate
  exact
    { exists_isCoordinate := ⟨b, hκ, hb⟩
      contMDiffAt := fun hζ hw => h.contMDiffAt hζ (hw.trans_le hr)
      mem_source := fun hζ hw => h.mem_source hζ (hw.trans_le hr)
      isBoundedMap := h.isBoundedMap.mono (hκ.isOpen.prod isOpen_ball) (hκ.isOpen.prod isOpen_ball)
        (prod_mono le_rfl (ball_subset_ball hr)) le_rfl }

/-- **A criterion for normal discs in charts.** -/
theorem exists_isNormalBox_of_isBoundedMap (hE : IsLocalAddition E) {κ : ℂ → v.Domain} {b : ℂ → ℂ}
    {Ω : Set ℂ} (hκ : IsCoordinate v Y κ b Ω) (hb : IsBoundedMap Ω {0}ᶜ b)
    (hx : ∀ ζ ∈ Ω, (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hh : ContDiffOn ℝ ∞ (fun ζ => (v.map (κ ζ)).1) Ω)
    (hV : IsBoundedMap Ω (extChartAt (𝓡 3) x₀).target
      fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2)
    (hA : IsBoundedMap Ω {L | L.IsInvertible} fun ζ =>
      ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
        (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
          (frameInChart x₀ α J e (κ ζ))) :
    ∃ r > 0, IsNormalBox α J E v e Y r x₀ κ Ω := by
  have hΩ := hκ.isOpen
  set V := fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2
  set A := fun ζ => ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod (fderiv ℝ V ζ)).coprod
    (frameInChart x₀ α J e (κ ζ))
  -- the bounded quantities
  have hW : IsBoundedMap Ω univ fun ζ => frameInChart x₀ α J e (κ ζ) :=
    (hA.comp hΩ (g := fun L => L.comp (.inr ℝ ℂ ℂ)) (by fun_prop) isOpen_isInvertible
      (mapsTo_univ _ _)).congr fun ζ _ => (ContinuousLinearMap.coprod_comp_inr _ _).symm
  have hβ : IsBoundedMap Ω {0}ᶜ fun ζ => (conj (b ζ))⁻¹ :=
    hb.comp hΩ (g := fun z => (conj z)⁻¹)
      (conjCLE.contDiff.contDiffOn.inv fun z hz => (map_ne_zero conj).2 hz) isOpen_compl_singleton
        fun z hz => inv_ne_zero ((map_ne_zero conj).2 hz)
  have hp := hV.prodMk (hA.prodMk ((hW.fderiv hΩ).prodMk hβ hΩ) hΩ) hΩ
  set p := fun ζ => (V ζ, A ζ, fderiv ℝ (fun ζ => frameInChart x₀ α J e (κ ζ)) ζ, (conj (b ζ))⁻¹)
  -- the radius
  set N := chartAddition x₀ E
  have hN : ContDiffOn ℝ ∞ N (additionDomain x₀ E) := contDiffOn_chartAddition
  have hj := contDiffOn_jetMap isOpen_additionDomain hN
  set T := (extChartAt (𝓡 3) x₀).target ×ˢ {L : ℂ × ℂ →L[ℝ] ℝ × Space | L.IsInvertible}
  have hT : IsOpen T := (isOpen_extChartAt_target x₀).prod isOpen_isInvertible
  set D := (fun x : (Space × (ℂ × ℂ →L[ℝ] ℝ × Space) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ × Space) × ℂ) × ℂ =>
    (x.1.1, (x.1.2.1 (0, x.2)).2)) ⁻¹' additionDomain x₀ E
  have hpre : IsOpen D := isOpen_additionDomain.preimage (by fun_prop)
  have hD := hj.continuousOn.isOpen_inter_preimage hpre hT
  obtain ⟨C, hC, hC', hCp⟩ := hp.2
  have hCD : C ×ˢ {(0 : ℂ)} ⊆ D ∩ jetMap N ⁻¹' T := by
    rintro ⟨⟨y, B, W', β⟩, w⟩ ⟨hc, rfl : w = 0⟩
    obtain ⟨hy : y ∈ _, hB : B.IsInvertible, -, hβ0 : β ≠ 0⟩ := hC hc
    have h1 : (y, (B (0, 0)).2) ∈ additionDomain x₀ E := by
      rw [show ((0, 0) : ℂ × ℂ) = 0 from rfl, map_zero]
      exact mem_additionDomain hE hy
    refine ⟨h1, (extChartAt (𝓡 3) x₀).map_source h1.2.2, ?_⟩
    change ((moveDeriv N y B W' 0).comp _).IsInvertible
    rw [moveDeriv_zero hE hy]
    refine hB.comp (.of_inverse (g := β⁻¹ • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ)) ?_ ?_)
    · ext <;> simp [hβ0]
    · ext <;> simp [hβ0]
  obtain ⟨U, U', hU, hU', hCU, h0, hUU⟩ := generalized_tube_lemma hC' isCompact_singleton hD hCD
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU'.mem_nhds (h0 rfl))
  have hB : IsOpen (Ω ×ˢ ball (0 : ℂ) r) := hΩ.prod isOpen_ball
  have h1 : IsBoundedMap (Ω ×ˢ ball (0 : ℂ) r) U fun x => p x.1 := by
    have h2 : IsBoundedMap Ω U p := ⟨hp.1, C, hCU, hC', hCp⟩
    simpa using h2.comp_affine hΩ hB (.fst ℝ ℂ ℂ) 0 fun x hx => by simpa using hx.1
  have h2 : IsBoundedMap (Ω ×ˢ ball (0 : ℂ) r) U' fun x => x.2 := by
    have h2 : IsBoundedMap (ball (0 : ℂ) r) U' id :=
      .of_isCompact contDiffOn_id isOpen_univ (isCompact_closedBall 0 r) (subset_univ _) isOpen_ball
        ball_subset_closedBall hrU
    simpa using h2.comp_affine isOpen_ball hB (.snd ℝ ℂ ℂ) 0 fun x hx => by simpa using hx.2
  have h3 := (h1.prodMk h2 hB).comp hB (hj.mono (hUU.trans inter_subset_left)) (hU.prod hU')
    (P := T) fun x hx => (hUU hx).2
  have hdom (x : ℂ × ℂ) (hx : x ∈ Ω ×ˢ ball (0 : ℂ) r) :
      (V x.1, (frameInChart x₀ α J e (κ x.1) x.2).2) ∈ additionDomain x₀ E := by
    have h6 : (p x.1, x.2) ∈ D := (hUU ⟨h1.mapsTo hx, h2.mapsTo hx⟩).1
    simpa [D, p, A] using h6
  have h4 : IsBoundedMap (Ω ×ˢ ball (0 : ℂ) r) T
      fun x => normalDerivInChart α J E v e Y x₀ (κ x.1) x.2 := by
    refine h3.congr fun x hx' => ?_
    have h6 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ → X}
        (hf : ContDiffOn ℝ ∞ f Ω) : HasFDerivAt f (fderiv ℝ f x.1) x.1 :=
      ((hf.contDiffAt (hΩ.mem_nhds hx'.1)).differentiableAt (by simp)).hasFDerivAt
    refine (normalDerivInChart_eq hκ hx hx'.1 (h6 hh) (h6 hV.contDiffOn) (h6 hW.contDiffOn)
      (hdom x hx')).trans ?_
    have h7 : A x.1 (0, x.2) = frameInChart x₀ α J e (κ x.1) x.2 := by simp [A]
    change _ = (N (V x.1, (A x.1 (0, x.2)).2), _)
    rw [h7]
  exact ⟨r, hr,
    { exists_isCoordinate := ⟨b, hκ, hb⟩
      contMDiffAt := fun {ζ w} hζ hw => by
        rw [← chartVector_frameInChart (hx ζ hζ)]
        exact interior_subset (hdom (ζ, w) ⟨hζ, mem_ball_zero_iff.2 hw⟩).2.1
      mem_source := fun {ζ w} hζ hw => by
        rw [constantMove_map (hx ζ hζ)]
        exact (hdom (ζ, w) ⟨hζ, mem_ball_zero_iff.2 hw⟩).2.2
      isBoundedMap := h4 }⟩

end EmbeddedContact
