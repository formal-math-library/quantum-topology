/-
Product rules for the linearised equation of a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.Fields
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# Product rules for the linearised equation

## Main results

* `BareCurves.linearisedEquation_smul_apply`: products of a field and a real function.
* `BareCurves.exists_linearisedEquation_apply`: complex linear maps commute with the linearised
  equation up to a smooth term of order zero.
-/

open SkeinCount Manifold
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}

section Functions

variable {w : S → E} {f : S → ℝ}

/-- The product of a smooth field and a smooth function is smooth. -/
theorem isSmoothAlong_smul (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f) (hw : IsSmoothAlong u w) :
    IsSmoothAlong u fun p => f p • w p :=
  contMDiff_field_iff.2 fun p => ⟨(contMDiff_field_iff.1 hw p).1,
    ((hf p).smul (contMDiff_field_iff.1 hw p).2).congr_of_eventuallyEq
      (.of_forall fun _ => map_smul _ _ _)⟩

/-- **The product rule** for the linearised equation. -/
theorem linearisedEquation_smul_apply (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f) (hw : IsSmoothAlong u w)
    (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u (fun q => f q • w q) p v = f p • linearisedEquation J u w p v +
      (mvfderiv (𝓡∂ 2) f p v • w p + mvfderiv (𝓡∂ 2) f p (turn v) • structureAt J (u p) (w p)) := by
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : alongDeriv u (fun q => f q • w q) p v =
      f p • alongDeriv u w p v + mvfderiv (𝓡∂ 2) f p v • w p := by
    have h2 := mvfderiv_smul ((hf p).mdifferentiableAt (by simp))
      ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp))
    have h3 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (f q • w q)) =
        f • fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) :=
      funext fun _ => map_smul _ _ _
    rw [alongDeriv, h3]
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h2).trans ?_
    exact congrArg (fun e => f p • alongDeriv u w p v + mvfderiv (𝓡∂ 2) f p v • e)
      (tangentCoordChange_self (mem_extChartAt_source (u p)))
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, h1, map_add, map_smul,
    smul_apply]
  module

end Functions

variable {I : S → E →L[ℝ] E}

/-- The linearised equation commutes with complex linear maps up to a term of order zero. -/
private theorem exists_commutator [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ E]
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
    (hJ : ∀ p e, I p (structureAt J (u p) e) = structureAt J (u p) (I p e)) :
    ∃ B : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E, ∀ w, IsSmoothAlong u w → ∀ p,
      linearisedEquation J u (fun q => I q (w q)) p =
        (I p).comp (linearisedEquation J u w p) + B p (w p) := by
  let F (p q : S) : E →L[ℝ] E := (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)).comp
    ((I q).comp (tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q)))
  let D (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E →L[ℝ] E :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] E) (F p) p
  have hD {w : S → E} (hw : IsSmoothAlong u w) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      alongDeriv u (fun q => I q (w q)) p v = I p (alongDeriv u w p v) + D p v (w p) := by
    have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
    have h1 := ((contMDiffAt_inChart hu hI p).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (hasMFDerivAt_clm_apply h1 h2).congr_of_eventuallyEq
      (f₁ := fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (I q (w q))) (by
      filter_upwards [(hu p).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))] with q hq
      have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q)
      simp only [ContinuousLinearMap.comp_apply]
      rw [tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq'])
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h3.mfderiv).trans ?_
    change F p p (alongDeriv u w p v) +
      D p v (tangentCoordChange 𝓘(ℝ, E) (u p) (u p) (u p) (w p)) = _
    simp only [F, ContinuousLinearMap.comp_apply, tangentCoordChange_self hx]
  let N (p : S) : E →L[ℝ] E →L[ℝ] E :=
    fderiv ℝ (structureInChart J (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p))
  refine ⟨fun p => (D p).flip + (ContinuousLinearMap.compL ℝ _ E E (structureAt J (u p))).comp
    ((D p).comp turn).flip + ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E).flip
      ((curveDeriv u p).comp turn)).comp ((N p).comp (I p) -
        (ContinuousLinearMap.compL ℝ E E E (I p)).comp (N p)), fun w hw p =>
          ContinuousLinearMap.ext fun v => ?_⟩
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, hD hw, map_add, hJ,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, sub_apply, map_sub, N]
  abel

/-- **Complex linear maps commute with the linearised equation** up to a smooth term of order
zero. -/
theorem exists_linearisedEquation_apply [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hJ : IsAlmostComplexStructure J)
    (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
    (hIJ : ∀ p e, I p (structureAt J (u p) e) = structureAt J (u p) (I p e)) :
    ∃ B ∈ bundlePotentials J u (fun _ => .id ℝ E), ∀ w, IsSmoothAlong u w → ∀ p,
      linearisedEquation J u (fun q => I q (w q)) p =
        (I p).comp (linearisedEquation J u w p) + B p (w p) := by
  obtain ⟨B, hB⟩ := exists_commutator hs hI hIJ
  refine ⟨B, fun w hw => ?_, hB⟩
  have h1 (p : S) (v : EuclideanSpace ℝ (Fin 2)) : B p (w p) v =
      linearisedEquation J u (fun q => I q (w q)) p v +
        (-1 : ℝ) • I p (linearisedEquation J u w p v) := by
    simp [hB w hw]
  refine ⟨?_, fun p v => ⟨rfl, ?_⟩⟩
  · exact (contMDiff_field_add (contMDiff_linearisedEquation hJ (hI w hw) hu)
      (contMDiff_field_smul (-1) (contMDiff_field_apply hs hI (Bundle.contMDiff_proj _)
        (contMDiff_linearisedEquation hJ hw hu)))).congr fun v =>
          congrArg (Bundle.TotalSpace.mk _) (h1 v.1 v.2)
  · simp only [h1, linearisedEquation_turn hJ (hu p), map_neg, hIJ, map_add, map_smul]
    module

end BareCurves

end
