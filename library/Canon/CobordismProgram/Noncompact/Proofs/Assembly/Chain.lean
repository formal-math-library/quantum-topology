import Canon.CobordismProgram.Noncompact.Proofs.Assembly.ForgetRising
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Deformation
import Canon.CobordismProgram.Noncompact.Proofs.RisingStage
import Canon.CobordismProgram.Noncompact.Proofs.Transfer
import Canon.CobordismProgram.Noncompact.Proofs.Values.Evaluation

/-!
# From the births to the surfaces meeting their upper cuts

The labelled surfaces whose critical points are minima, saddles and births of indices zero and one
rise; forgetting their labels gives surfaces which meet their upper cuts.  Both inclusions of
classes are local, so evaluation at the point is the same on the theories of either class.

## Main definitions

* `CobordismProgram.Noncompact.birthToUpper`: the comparison of the two classes.

## Main results

* `CobordismProgram.Noncompact.liftsTo_evalAt_upperPoint_iff`
* `CobordismProgram.Noncompact.liftsTo_evalAt_upperPoint_of_part`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart (dualizableObjects)
open CobordismLow.DimensionTwo.Framed (labelType labelledPoint)
open CobordismLow.DimensionTwo.Generation (birthSub)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The births among the surfaces meeting their upper cuts, without labels. -/
def birthToUpper : birthSub.toDiagram ⟶ (upperSub (frameType 2 2)).toDiagram :=
  Local.Sub.homOfLE birthSub_le_risingSub ≫ forgetRising ≫
    Local.Sub.homOfLE (risingSub_le_upperSub (frameType 2 2))

/-- The comparison is local. -/
theorem isLocal_birthToUpper : Local.IsLocal birthToUpper :=
  isLocal_birthSub_risingSub.comp
    (isLocal_forgetRising.comp (isLocal_homOfLE_risingSub_upperSub (frameType 2 2)))

/-- **Evaluation at the point on the surfaces meeting their upper cuts is evaluation at the
labelled point on the births**. -/
theorem liftsTo_evalAt_upperPoint_iff
    (hC : IsSymmetricMonoidalComplete C)
    (H : Set (SSet.π₀ ((Functor.uncurry.obj C).obj (objectIndex 2)))) :
    LiftsTo H (coherentNat.evalAt (F := (upperSub (frameType 2 2)).toDiagram)
        (G := Functor.uncurry.obj C) (objectIndex 2) upperPoint) ↔
      LiftsTo H (coherentNat.evalAt (F := birthSub.toDiagram) (G := Functor.uncurry.obj C)
        (objectIndex 2) (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)) := by
  have hw : Canon.IsWeakEquivalence (coherentNat.precomp birthToUpper (Functor.uncurry.obj C)) :=
    (Bridge.isWeakEquivalence_iff _).2 (isLocal_birthToUpper C
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  rw [← liftsTo_comp_iff hw, coherentNat.precomp_evalAt,
    show (birthToUpper.app (objectIndex 2)).app (op ⦋0⦌)
      (labelledPoint fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) = upperPoint from
        Subtype.ext rfl]

/-- **Evaluation at the point on the surfaces meeting their upper cuts**, for every target, is a
weak equivalence onto the image of the objects with a good cap in the part on the objects with
duals. -/
theorem liftsTo_evalAt_upperPoint_of_part
    (hC : IsSymmetricMonoidalComplete C) {ι : D ⟶ C}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        ∀ v : zeroIndex 2 ⟶ K.unop,
          ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)
    (hD : IsSymmetricMonoidalComplete D)
    (hT' : HasDuals (D ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    LiftsTo (SSet.mapπ₀ ((Functor.uncurry.map ι).app (objectIndex 2)) '' capCoreObjects hD)
      (coherentNat.evalAt (F := (upperSub (frameType 2 2)).toDiagram)
        (G := Functor.uncurry.obj C) (objectIndex 2) upperPoint) :=
  (liftsTo_evalAt_upperPoint_iff hC _).2
    (liftsTo_evalAt_labelledPoint_birth_of_part hC hι hD hT')

end CobordismProgram.Noncompact
