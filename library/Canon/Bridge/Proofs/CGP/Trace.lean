/-
The modified traces on the projective weight modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple

/-!
# Partial traces and the modified trace under the correspondence of weight modules

The correspondence of weight modules carries the evaluations, the coevaluations and hence the
partial traces to those of the quotient algebra. So the typical trace on the projective modules
over the quotient algebra, read on weight modules, is the modified trace.

## Main results

* `CGP.Bridge.map_rightPartialTrace`: the functor commutes with right partial traces.
* `CGP.Bridge.isModifiedTrace_transportedTrace`, `CGP.Bridge.trace_eq`: the modified traces agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2
open scoped TensorProduct

namespace CGP.Bridge

variable {r : ℕ} [r.AtLeastTwo]

/-- The coevaluations have the same linear map. -/
theorem linearMap_coevaluation (X : WeightModuleB r) :
    (η_ (toOtherObj X) (toOtherObj X)ᘁ).hom.hom.hom.hom = (η_ X Xᘁ).hom.1 :=
  rfl

/-- The evaluations have the same linear map. -/
theorem linearMap_evaluation (X : WeightModuleB r) :
    (ε_ (toOtherObj X) (toOtherObj X)ᘁ).hom.hom.hom.hom = (ε_ X Xᘁ).hom.1 :=
  TensorProduct.ext' fun _ _ => rfl

/-- The dual of the image is the image of the dual, by the identity of the space. -/
def dualComparison (X : WeightModuleB r) : (toOtherObj X)ᘁ ≅ toOtherObj Xᘁ :=
  ObjectProperty.isoMk _ <| Canon.FinDimModule.isoMk (Iso.refl _) fun h =>
    LinearMap.ext fun (φ : Module.Dual ℂ X.obj.V) => LinearMap.ext fun (x : X.obj.V) => by
      obtain ⟨b, rfl⟩ := restrictedMap_surjective h
      refine Eq.trans ?_ (congrArg (fun ψ : Module.Dual ℂ X.obj.V => ψ x)
        (LinearMap.congr_fun (restrictedAction_restrictedMap Xᘁ b) φ)).symm
      change φ (restrictedAction X (HopfAlgebra.antipode ℂ (restrictedMap r b)) x) =
        φ (X.obj.ρ (HopfAlgebra.antipode ℂ b) x)
      rw [antipode_restrictedMap, restrictedAction_restrictedMap]

/-- The braidings of a module with its dual have the same linear map. -/
theorem linearMap_braiding_dual (X : WeightModuleB r) :
    (β_ (toOtherObj X) (toOtherObj X)ᘁ).hom.hom.hom.hom.hom = (β_ X Xᘁ).hom.hom.1 := by
  refine TensorProduct.ext' fun x φ => ?_
  have h := LinearMap.congr_fun (congrArg (fun k => k.hom.hom.hom.hom)
    (BraidedCategory.braiding_naturality_right (toOtherObj X) (dualComparison X).hom))
      (x ⊗ₜ φ)
  refine (LinearMap.congr_fun TensorProduct.map_id _).symm.trans (h.symm.trans ?_)
  exact congrArg (TensorProduct.comm ℂ X.obj.V (Xᘁ).obj.V)
    (LinearMap.congr_fun (rMatrixAction_eq X Xᘁ) (x ⊗ₜ φ))

/-- The two evaluations on the other side have the same linear map. -/
theorem linearMap_pivotalEvaluation (X : WeightModuleB r) :
    (Canon.pivotalEvaluation (toOtherObj X)).hom.hom.hom.hom =
      (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) X).hom.1 := by
  rw [Canon.pivotalEvaluation_eq]
  change (ε_ (toOtherObj X) (toOtherObj X)ᘁ).hom.hom.hom.hom ∘ₗ
      (β_ (toOtherObj X) (toOtherObj X)ᘁ).hom.hom.hom.hom.hom ∘ₗ
        LinearMap.rTensor _ (Canon.RibbonCategory.twist (toOtherObj X)).hom.hom.hom.hom.hom =
    (ε_ X Xᘁ).hom.1 ∘ₗ (β_ X Xᘁ).hom.hom.1 ∘ₗ
      LinearMap.rTensor _ ((WeightModuleB.twist r).hom.app X).hom.1
  rw [linearMap_evaluation, linearMap_braiding_dual]
  exact congrArg (fun k : X.obj.V →ₗ[ℂ] X.obj.V =>
    (ε_ X Xᘁ).hom.1 ∘ₗ (β_ X Xᘁ).hom.hom.1 ∘ₗ LinearMap.rTensor _ k)
      (congrArg (fun k => k.hom.hom.hom.hom) (map_twist X)).symm

/-- The closing up of the last tensor factor, on the level of linear maps. -/
def closeUp {V V' W D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup D] [Module ℂ D]
    (η : ℂ →ₗ[ℂ] W ⊗[ℂ] D) (e : W ⊗[ℂ] D →ₗ[ℂ] ℂ) (f : V ⊗[ℂ] W →ₗ[ℂ] V' ⊗[ℂ] W) :
    V →ₗ[ℂ] V' :=
  (TensorProduct.rid ℂ V').toLinearMap ∘ₗ LinearMap.lTensor V' e ∘ₗ
    (TensorProduct.assoc ℂ V' W D).toLinearMap ∘ₗ LinearMap.rTensor D f ∘ₗ
      (TensorProduct.assoc ℂ V W D).symm.toLinearMap ∘ₗ LinearMap.lTensor V η ∘ₗ
        (TensorProduct.rid ℂ V).symm.toLinearMap

/-- The functor commutes with right partial traces. -/
theorem map_rightPartialTrace {V V' : WeightModuleB r} (W : WeightModuleB r)
    (f : V ⊗ W ⟶ V' ⊗ W) :
    (toOtherModule r).map (ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W f) =
      Canon.rightPartialTrace (toOtherObj W)
        ((tensorComparison V W).hom ≫ (toOtherModule r).map f ≫ (tensorComparison V' W).inv) := by
  refine otherHom_ext ?_
  change closeUp (η_ W Wᘁ).hom.1
      (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) W).hom.1 f.hom.1 =
    closeUp (η_ (toOtherObj W) (toOtherObj W)ᘁ).hom.hom.hom.hom
      (Canon.pivotalEvaluation (toOtherObj W)).hom.hom.hom.hom f.hom.1
  rw [linearMap_pivotalEvaluation, linearMap_coevaluation]
  rfl

/-- The typical trace of the modules over the quotient algebra, read on weight modules. -/
def transportedTrace (P : (isProjective (WeightModuleB r)).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ :=
  Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj P.obj)
      ((projective_toOtherObj_iff P.obj).2 P.property) ∘ₗ
    (toOtherModule r).mapLinearMap ℂ

/-- The transported trace on a module is the trace on any module equal to its image. -/
theorem projectiveTrace_congr {P Q : Canon.UnrolledWeightModule r} (h : P = Q) (hP : Projective P)
    (hQ : Projective Q) :
    Canon.UnrolledWeightModule.projectiveTrace r P hP (𝟙 P) =
      Canon.UnrolledWeightModule.projectiveTrace r Q hQ (𝟙 Q) := by
  subst h
  rfl

/-- The transported trace is the modified trace. -/
theorem isModifiedTrace_transportedTrace :
    IsModifiedTrace r (transportedTrace (r := r)) := by
  obtain ⟨s, ⟨hribbon, hideal, -, -⟩, -⟩ := exists_isModifiedTrace r
  refine ⟨⟨hribbon, hideal, fun V W f g => ?_, fun V W h f => ?_⟩, fun α hP hα => ?_⟩
  · have hV := (projective_toOtherObj_iff _).2 V.property
    have hW := (projective_toOtherObj_iff _).2 W.property
    change Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj V.obj) hV
        ((toOtherModule r).map (f ≫ g)) =
      Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj W.obj) hW
        ((toOtherModule r).map (g ≫ f))
    rw [Functor.map_comp, Functor.map_comp]
    exact Canon.UnrolledWeightModule.isModifiedTrace_projectiveTrace.cyclic hV hW
      ((toOtherModule r).map f) ((toOtherModule r).map g)
  · have hV := (projective_toOtherObj_iff _).2 V.property
    have hI : Projective (toOtherObj (V.obj ⊗ W)) := (projective_toOtherObj_iff _).2 h
    have hT : Projective (toOtherObj V.obj ⊗ toOtherObj W) :=
      Projective.of_iso (tensorComparison V.obj W).symm hI
    change Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj (V.obj ⊗ W)) hI
        ((toOtherModule r).map f) =
      Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj V.obj) hV
        ((toOtherModule r).map
          (ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W f))
    have hc := Canon.UnrolledWeightModule.isModifiedTrace_projectiveTrace.cyclic hI hT
      (tensorComparison V.obj W).inv ((tensorComparison V.obj W).hom ≫ (toOtherModule r).map f)
    refine ((congrArg _ ((tensorComparison V.obj W).inv_hom_id_assoc _)).symm.trans
      (hc.trans (congrArg _ (Category.assoc _ _ _)))).trans ?_
    rw [map_rightPartialTrace]
    exact Canon.UnrolledWeightModule.isModifiedTrace_projectiveTrace.right_partial hV hT
      ((tensorComparison V.obj W).hom ≫ (toOtherModule r).map f ≫
        (tensorComparison V.obj W).inv)
  · have hP' := (projective_toOtherObj_iff _).2 hP
    change Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj (typicalModule r α)) hP'
      ((toOtherModule r).map (𝟙 (typicalModule r α))) = _
    rw [CategoryTheory.Functor.map_id]
    rw [← modifiedDim_eq]
    have hQ : Projective (Canon.UnrolledWeightModule.highestWeightModule r α) :=
      (toOtherObj_typicalModule (r := r) α) ▸ hP'
    refine (projectiveTrace_congr (toOtherObj_typicalModule (r := r) α) hP' hQ).trans ?_
    exact Canon.UnrolledWeightModule.projectiveTrace_highestWeightModule hα _

/-- The modified trace is the typical trace of the image. -/
theorem trace_eq
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (P : (isProjective (WeightModuleB r)).FullSubcategory)
    (f : P.obj ⟶ P.obj) (h : Projective (toOtherObj P.obj)) :
    t P f =
      Canon.UnrolledWeightModule.projectiveTrace r (toOtherObj P.obj) h
        ((toOtherModule r).map f) := by
  rw [ht.eq isModifiedTrace_transportedTrace]
  rfl

end CGP.Bridge
