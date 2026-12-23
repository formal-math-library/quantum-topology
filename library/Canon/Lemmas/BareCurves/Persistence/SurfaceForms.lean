/-
Tangent forms along a curve as changes of the complex structure of the surface.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.BareCurves.Persistence.SmoothFamilies
import Canon.Lemmas.BareCurves.Persistence.TiltedStructure
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Tangent forms along a curve

## Main results

* `BareCurves.HasSignFor.exists_isNormalRotation`: the normal operator of a curve with a sign is
  onto.
* `BareCurves.exists_eq_structureAt_curveDeriv`: antilinear forms with values in the tangent lines
  of a curve are changes of the complex structure of the surface.
-/

open Manifold Set SkeinCount
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {closes : C(Circle, OrientedFrameBundle o) → Prop} {u : S → X}

/-- The normal operator of a curve with a sign is onto. -/
theorem HasSignFor.exists_isNormalRotation {σ : ℤˣ} (h : HasSignFor J i closes u σ) :
    ∃ I : S → E →L[ℝ] E, IsNormalRotation J u I ∧
      ∀ f ∈ normalForms J u I, ∃ w ∈ normalSections u i I, normalOperator J u I 0 w = f := by
  obtain ⟨-, I, f, c, hI, -, -, -, -, h⟩ := h
  refine ⟨I, hI, fun f hf => ?_⟩
  obtain ⟨w, hw, -⟩ := isFraming_noBorder_iff.1 (h.isFraming (by simp)).1 f hf
  exact ⟨w, hw⟩

end Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- Antilinear forms with values in the tangent lines of a curve are forms on the surface. -/
theorem exists_eq_structureAt_curveDeriv (hu : IsBorderedCurve J i u)
    {h : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hh : h ∈ bundleForms J u fun _ => .id ℝ E)
    (hr : ∀ p v, h p v ∈ range (curveDeriv (E := E) u p)) :
    ∃ μ : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
        (⟨v.1, μ v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      (∀ p v, μ p (turn v) = -turn (μ p v)) ∧ (∀ p, h p = 0 → μ p = 0) ∧
      ∀ p v, structureAt J (u p) (curveDeriv u p (μ p v)) = h p v := by
  choose Λ hΛ using fun p => (curveDeriv (E := E) u p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hu.injective p))
  have hΛ' (p v) : Λ p (curveDeriv u p v) = v := DFunLike.congr_fun (hΛ p) v
  let η (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Λ p).toContinuousLinearMap.comp (h p)
  have hη (p v) : curveDeriv u p (η p v) = h p v := by
    obtain ⟨x, hx⟩ := hr p v
    change curveDeriv u p (Λ p (h p v)) = h p v
    rw [← hx, hΛ']
  refine ⟨fun p => -turn.comp (η p), ?_, fun p v => ?_, fun p hp => ?_, fun p v => ?_⟩
  · intro v₀
    have hg : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ (fun v : TangentBundle (𝓡∂ 2) S => v.1) v₀ :=
      Bundle.contMDiff_proj _ v₀
    have hgp : ∀ᶠ v : TangentBundle (𝓡∂ 2) S in 𝓝 v₀, v.1 ∈ (extChartAt (𝓡∂ 2) v₀.1).source :=
      hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2) v₀.1)
    have hf (c : EuclideanSpace ℝ (Fin 2)) : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
        (fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, tangentCoordChange (𝓡∂ 2) v₀.1 v.1 v.1 c⟩ :
          TangentBundle (𝓡∂ 2) S)) v₀ := by
      refine contMDiffAt_vectors_iff.2 ⟨hg, (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_⟩
      filter_upwards [hgp] with v hv
      exact (tangentCoordChange_comp ⟨⟨hv, mem_extChartAt_source _⟩, hv⟩).trans
        (tangentCoordChange_self hv)
    have h1 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun v : TangentBundle (𝓡∂ 2) S => tangentCoordChange (𝓡∂ 2) v.1 v₀.1 v.1 (η v.1 v.2))
        v₀ := by
      refine contMDiffAt_of_field_apply (E := E) (X := X) (g := fun v => u v.1)
        (M := fun v => (curveDeriv u v.1).comp (tangentCoordChange (𝓡∂ 2) v₀.1 v.1 v.1))
        (π := fun _ => (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (fun c => ?_)
        (fun _ => contMDiffAt_const) (fun v hv _ => ?_) ?_ contMDiffAt_const
      · exact (hu.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp v₀ (hf c)
      · exact (tangentCoordChange_self (mem_extChartAt_source v₀.1)).symm.trans
          (hu.injective v₀.1 (hv.trans (map_zero _).symm))
      · refine hh.1.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hgp] with v hv
        have h2 : tangentCoordChange (𝓡∂ 2) v₀.1 v.1 v.1
            (tangentCoordChange (𝓡∂ 2) v.1 v₀.1 v.1 (η v.1 v.2)) = η v.1 v.2 :=
          (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hv⟩, mem_extChartAt_source _⟩).trans
            (tangentCoordChange_self (mem_extChartAt_source _))
        exact congrArg (fun w : E => (⟨u v.1, w⟩ : TangentBundle 𝓘(ℝ, E) X))
          ((congrArg (curveDeriv (E := E) u v.1) h2).trans (hη _ _))
    refine (((contMDiff_turn.comp contMDiff_turn).comp contMDiff_turn).contMDiffAt.comp v₀
      (contMDiffAt_vectors_iff.2 ⟨hg, h1⟩)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [Function.comp_apply, turn_turn, map_neg]
    rfl
  · have h1 : η p (turn v) = -turn (η p v) := hu.injective p (by
      rw [hη, (hh.2 p v).2, map_neg, hu.isHolomorphic, hη])
    simp [h1]
  · simp [η, hp]
  · rw [← hu.isHolomorphic]
    simp [hη, turn_turn]

end BareCurves
