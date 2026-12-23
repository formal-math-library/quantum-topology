/-
Evaluation at the positive point of a bicategory presented by the free fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Classification
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.CobordismLow.FramedBicategory.Proofs.EvaluationEquivalence

/-!
# Evaluation in a bicategory presented by the free fully dual pair

If evaluation in a model of the presentation of a fully dual pair in `B` is a biequivalence and
`x` is equivalent to the value of the positive point, evaluation at `x` is an equivalence from the
homomorphisms out of `B` onto the fully dualizable objects of the target.

## Main results

* `CobordismLow.FreeFramed.exists_isEquivalence_evaluationToCore`: the equivalence.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FreeFramed

attribute [local instance] Canon.Bridge.symMon

open Canon.SymmetricMonoidalPresentation.Free in
/-- In a symmetric monoidal bicategory presented by the free fully dual pair, evaluation at an
object equivalent to the positive point is an equivalence onto the core of the fully dualizable
objects. -/
theorem exists_isEquivalence_evaluationToCore {B : SymMonBicat.{w₁, v₁, u₁}}
    {I : presentation.Model B.carrier} (hI : Canon.IsBiequivalence (evalPseudofunctor I))
    {x : B.carrier} (hx : Nonempty (I.obj Canon.Bord2.Oriented.Point.plus ≌ x))
    (M : SymMonBicat.{w₂, v₂, u₂}) :
    ∃ hx : B.monoidal.IsFullyDualizableObject x, (evaluationToCore B M x hx).IsEquivalence :=
  exists_isEquivalence_evaluationToCore_of_model hI hx isFullyDualizableObject_plus
    (classifiesFullyDualizable M.carrier)

end CobordismLow.FreeFramed
