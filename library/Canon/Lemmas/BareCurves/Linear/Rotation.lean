/-
Rotations of the normal planes of a curve that keep the boundary condition.
-/
import Canon.Lemmas.BareCurves.Linear.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings

/-!
# Rotations that keep the boundary condition

The sign of a rigid curve is read off a rotation of its normal planes that keeps the boundary
condition: the operators that commute with the rotation have a complex orientation.

## Main definitions

* `BareCurves.IsBoundaryRotation J i u I`: the rotations.
* `BareCurves.HasRotationSign J i u I σ`: the sign.

## Main result

* `BareCurves.IsBoundaryRotation.exists_isComplexFraming`: **complex framings** of operators that
  commute with a rotation.
-/

open Manifold SingularInstanton SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X) (u : S → X)

/-- The rotation `I` of normal planes of `u` keeps the boundary condition. -/
def IsBoundaryRotation (I : S → E →L[ℝ] E) : Prop :=
  IsNormalRotation J u I ∧
    ∀ w ∈ normalSections u i I, (fun p => I p (w p)) ∈ normalSections u i I

variable [BorderedRiemannSurface S]

/-- The sign of the normal operator against the complex orientation of its part that commutes with
the rotation `I`. -/
def HasRotationSign (I : S → E →L[ℝ] E) (σ : ℤ) : Prop :=
  ∃ c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
    c.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p)) (fun h p => (I p).comp (h p))
      (normalSections u i I) (normalForms J u I) (pointForms S E) ∧
    TransportSign (normalOperator J u I) (normalSections u i I) (normalForms J u I) (pointForms S E)
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ c σ

variable {J i u} {I : S → E →L[ℝ] E}

/-- A rotation of the normal planes turns the forms with values in them. -/
theorem comp_mem_normalForms [FiniteDimensional ℝ E] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : IsNormalRotation J u I) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : f ∈ normalForms J u I) : (fun p => (I p).comp (f p)) ∈ normalForms J u I := by
  refine ⟨contMDiff_field_apply hu hI.1 (Bundle.contMDiff_proj _) hf.1, fun p v => ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, (hf.2.1 p v).1, (hf.2.1 p v).2, map_neg,
      (hI.2 p _).2.2, and_self]
  · filter_upwards [hf.2.2] with p hp
    rw [hp, ContinuousLinearMap.comp_zero]

/-- **Complex framings.**  A linear operator on the normal fields that commutes with a rotation has
a complex framing, if it has a framing. -/
theorem IsBoundaryRotation.exists_isComplexFraming [FiniteDimensional ℝ E]
    (hI : IsBoundaryRotation J i u I) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {U0 : Submodule ℝ (S → E)} (hU : (U0 : Set _) = normalSections u i I)
    {D : (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hD : IsLinearMap ℝ fun w : U0 => D w)
    (hc : ∀ w ∈ normalSections u i I, ∀ p, D (fun q => I q (w q)) p = (I p).comp (D w p))
    {b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hb : b.IsFraming D (normalSections u i I) (normalForms J u I) (pointForms S E)) :
    ∃ c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E), c.IsComplexFraming D
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (normalForms J u I) (pointForms S E) := by
  obtain ⟨T0, hT⟩ := exists_normalForms_eq (J := J) (I := I) hu
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ normalForms J u I := Set.ext_iff.1 hT f
  have hJT : ∀ f ∈ T0, (fun p => (I p).comp (f p)) ∈ T0 := fun f hf =>
    (hT' _).2 (comp_mem_normalForms hu hI.1 ((hT' f).1 hf))
  rw [← hU, ← hT] at hb ⊢
  obtain ⟨c, hc, -⟩ := FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming (Ψ := T0)
    (J := fun w p => I p (w p)) (J' := fun h p => (I p).comp (h p)) hb hb.1 hD
    ⟨fun _ _ => funext fun _ => map_add _ _ _, fun _ _ => funext fun _ => map_smul _ _ _⟩
    (fun w hw => (hU' _).2 (hI.2 w ((hU' w).1 hw)))
    (fun w hw => funext fun p => ((hU' w).1 hw).2.1 p)
    ⟨fun _ _ => funext fun _ => ContinuousLinearMap.comp_add _ _ _,
      fun _ _ => funext fun _ => ContinuousLinearMap.comp_smul _ _ _⟩ hJT
    (fun f hf => funext fun p => ContinuousLinearMap.ext fun v => (((hT' f).1 hf).2.1 p v).1) hJT
    (fun w hw => funext (hc w ((hU' w).1 hw)))
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨fun _ _ => map_add _ _ _, fun _ _ => map_smul _ _ _⟩)
    (fun w _ h => funext fun p =>
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun a => h _ ⟨p, a, rfl⟩)
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨p, -a.comp (I p), rfl⟩)
  exact ⟨c, hc⟩

end BareCurves

end
