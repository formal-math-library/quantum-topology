/-
The spliced switch theories of interpolating data with a trajectory before or after them.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedModelInstances
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedSigns

/-!
# Trajectories before and after interpolating data

Between admissible perturbations the irreducible critical points are non-degenerate, so the
Hessians along a path of the first perturbation and the data along one after it are spliced
models, and so are the data and the Hessians of the second perturbation after them.  Where models
are spliced the pieces glue, so the data have both spliced switch theories.

## Main results

* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_hessian_homotopy`: a trajectory before.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_homotopy_hessian`: a trajectory after.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')

include hπ hπ'

/-- **A trajectory before interpolating data**: along spliced paths the data are glued from the
Hessians along the first path and themselves along the second. -/
theorem hasSplicedSwitchTheory_hessian_homotopy :
    HasSplicedSwitchTheory P π P π P' π' (fun _ => hessian P π) H.operatorAt
      (fun _ => H.operatorAt) 1 := by
  have hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A :=
    fun A hA _ => hπ'.2.1 A hA
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun A hA _ => hπ.2.1 A hA
  refine hasSplicedSwitchTheory_of_glued
    (fun α γ fα fγ hα hγ => .of_forall fun _ A hA =>
      (hasMovingSwitchTheory_homotopy H hπ hπ').switchable () _ _ _ _ _ hα hγ hA)
    fun α β γ A B fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ => ?_
  have hend : ∀ T, IsEndPath e α γ fun t => preglue β A B T (t + 1 * T) := fun T =>
    (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
      T).comp_add_time hα.1.1 hγ.1.1 (1 * T)
  have hm := exists_splicedModels_hessian_homotopy H hA hB hα.1.1 hβ.1.1 hγ.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd β hβ.1 hβ.2.1))
    (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2.1 (hnd' γ hγ.1 hγ.2.1))
  have hmx : ∀ᶠ T in atTop, HasSwitchModels e
      (fun t => H.operatorAt t (preglue β A B T (t + 1 * T))) (endOperator P π α)
      (endOperator P' π' γ) :=
    .of_forall fun T => hasSwitchModels_homotopy H hnd hnd' hα hγ (hend T)
  have hL : ∀ᶠ T in atTop, IsLocallyFramed e
      (fun t => H.operatorAt t (preglue β A B T (t + 1 * T))) :=
    .of_forall fun T => isLocallyFramed_of_isEndFraming H hnd' hα hγ (hend T)
  exact ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
    exists_spliced_of_models hL hmx hm hα.2.2 hβ.2.2 hγ.isFraming_base hx₁ hx₂ hc₁ hc₂⟩

/-- **A trajectory after interpolating data**: along spliced paths the data are glued from
themselves along the first path and the Hessians of their late end along the second. -/
theorem hasSplicedSwitchTheory_homotopy_hessian :
    HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
      (fun _ => H.operatorAt) (-1) := by
  have hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A :=
    fun A hA _ => hπ'.2.1 A hA
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun A hA _ => hπ.2.1 A hA
  refine hasSplicedSwitchTheory_of_glued
    (fun α γ fα fγ hα hγ => .of_forall fun _ A hA =>
      (hasMovingSwitchTheory_homotopy H hπ hπ').switchable () _ _ _ _ _ hα hγ hA)
    fun α β γ A B fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ => ?_
  have hend : ∀ T, IsEndPath e α γ fun t => preglue β A B T (t + -1 * T) := fun T =>
    (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
      T).comp_add_time hα.1.1 hγ.1.1 (-1 * T)
  have hm := exists_splicedModels_homotopy_hessian H hA hB hα.1.1 hβ.1.1 hγ.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1))
    (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2.1 (hnd' γ hγ.1 hγ.2.1))
  have hmx : ∀ᶠ T in atTop, HasSwitchModels e
      (fun t => H.operatorAt t (preglue β A B T (t + -1 * T))) (endOperator P π α)
      (endOperator P' π' γ) :=
    .of_forall fun T => hasSwitchModels_homotopy H hnd hnd' hα hγ (hend T)
  have hL : ∀ᶠ T in atTop, IsLocallyFramed e
      (fun t => H.operatorAt t (preglue β A B T (t + -1 * T))) :=
    .of_forall fun T => isLocallyFramed_of_isEndFraming H hnd' hα hγ (hend T)
  exact ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
    exists_spliced_of_models hL hmx hm hα.2.2 hβ.isFraming_base hγ.isFraming_base hx₁ hx₂ hc₁
      hc₂⟩

end FarTopology.InstantonClosed

end
