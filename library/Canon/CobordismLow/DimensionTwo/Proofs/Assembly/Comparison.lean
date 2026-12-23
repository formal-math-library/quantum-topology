import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Forget
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Point

/-!
# Framed field theories out of the bordisms with fields

The continuous framed bordisms of dimension two are the bordisms with fields of two vectors, so
framed field theories are coherent transformations out of these, evaluated at the positively
framed point. With zero labels this point belongs to every class of critical data, since it has no
critical point of the last time.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.framesPoint`: the positively framed point with its two vectors.
* `CobordismLow.DimensionTwo.Framed.labelledPoint Q`: this point with zero labels, in the class
  of `Q`.

## Main results

* `CobordismLow.DimensionTwo.exists_coreToFieldBord`: field theories as coherent transformations
  out of the bordisms with fields of two vectors.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

noncomputable section

namespace CobordismLow.DimensionTwo

namespace Framed

/-- The positively framed point, as a bordism with two vectors. -/
def framesPoint : ((Opens.fieldBord (frameType 2 2)).obj (objectIndex 2)) _⦋0⦌ :=
  (Slices.framesIso.hom.app (objectIndex 2)).app (op ⦋0⦌) (continuousPoint 2)

/-- With zero labels the point has no critical point of the last time. -/
theorem zeroLabels_framesPoint_mem :
    (criticalSub fun _ ↦ False).Mem
      ((zeroLabels.app (objectIndex 2)).app (op ⦋0⦌) framesPoint) := by
  rw [Slices.criticalSub_false_eq]
  exact Slices.continuousPoint_mem_regularSub 1

/-- The positively framed point with zero labels, in a class of critical data. -/
def labelledPoint (Q : CriticalData → Prop) :
    ((criticalSub Q).toDiagram.obj (objectIndex 2)) _⦋0⦌ :=
  ⟨(zeroLabels.app (objectIndex 2)).app (op ⦋0⦌) framesPoint,
    criticalSub_mono (fun _ ↦ False.elim) _ zeroLabels_framesPoint_mem⟩

/-- Forgetting the labels of the labelled point gives back the point. -/
theorem forgetLabels_labelledPoint (Q : CriticalData → Prop) :
    (((criticalSub Q).ι ≫ forgetLabels).app (objectIndex 2)).app (op ⦋0⦌) (labelledPoint Q) =
      framesPoint :=
  rfl

end Framed

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **Field theories are coherent transformations out of the bordisms with two vectors**, and
evaluation at the point is evaluation at the positively framed one. -/
theorem exists_coreToFieldBord (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶
        coherentNat (Opens.fieldBord (frameType 2 2)) (Functor.uncurry.obj C),
      IsWeakEquivalence E ∧ HomotopyClass.mk (PBordFrGamma.evalPoint 2 C) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2)
          Framed.framesPoint) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToContinuousBord 2 C hC
  have hr := Bridge.isWeakEquivalence_precomp (α := Slices.framesIso.inv)
    (G := Functor.uncurry.obj C) (fun d ↦ isWeakEquivalence_of_isIso _)
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hp : (Slices.framesIso.inv.app (objectIndex 2)).app (op ⦋0⦌) Framed.framesPoint =
      continuousPoint 2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (Slices.framesIso.hom_inv_id_app (objectIndex 2)) (op ⦋0⦌)) (continuousPoint 2)
  refine ⟨E ≫ coherentNat.precomp Slices.framesIso.inv _, hE.comp hr, hEeval.trans ?_⟩
  rw [Category.assoc, coherentNat.precomp_evalAt, hp]

end CobordismLow.DimensionTwo
