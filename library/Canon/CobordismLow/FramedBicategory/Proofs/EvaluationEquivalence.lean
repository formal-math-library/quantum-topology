/-
Evaluation at a generator of a presented bicategory as an equivalence onto the core.
-/
import Canon.CobordismLow.FramedBicategory.Evaluation
import Canon.CobordismLow.FramedBicategory.Proofs.Presented

/-!
# Evaluation is an equivalence onto the core

## Main results

* `CobordismLow.isEquivalence_evaluationToCore`: if `x` is fully dualizable and evaluation at it
  satisfies the three conditions, evaluation is an equivalence of bicategories onto the core.
* `CobordismLow.exists_isEquivalence_evaluationToCore_of_model`: the same at an object equivalent
  to the value of a generator `g` of a presentation in a model whose evaluation is a biequivalence,
  if `g` is fully dualizable and evaluation at it satisfies the three conditions.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

attribute [local instance] Canon.Bridge.symMon

variable {B : SymMonBicat.{w₁, v₁, u₁}} {M : SymMonBicat.{w₂, v₂, u₂}} {x : B.carrier}

/-- Evaluation at a fully dualizable object that satisfies the three conditions is an equivalence
onto the core. -/
theorem isEquivalence_evaluationToCore (hx : B.monoidal.IsFullyDualizableObject x)
    (h : ClassifiesFullyDualizable x M.carrier) : (evaluationToCore B M x hx).IsEquivalence :=
  h.isEquivalence_of_agree _ (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl

open Canon Canon.SymmetricMonoidalPresentation.Free in
/-- Evaluation at an object equivalent to the value of a generator `g` of a presentation is an
equivalence onto the core when evaluation at `g` satisfies the three conditions, `g` is fully
dualizable and evaluation in the model is a biequivalence. -/
theorem exists_isEquivalence_evaluationToCore_of_model
    {P : Canon.SymmetricMonoidalPresentation.{u}} {I : P.Model B.carrier} {g : P.Obj}
    (hI : IsBiequivalence (evalPseudofunctor I)) (hg : Nonempty (I.obj g ≌ x))
    (hd : Canon.IsFullyDualizableObject (Canon.SymmetricMonoidalPresentation.Free.mk
      (P := P) (.of g)))
    (h : ClassifiesFullyDualizable (Canon.SymmetricMonoidalPresentation.Free.mk
      (P := P) (.of g)) M.carrier) :
    ∃ hx : B.monoidal.IsFullyDualizableObject x, (evaluationToCore B M x hx).IsEquivalence :=
  let hx := isFullyDualizableObject_of_model_obj hd hI hg
  ⟨hx, isEquivalence_evaluationToCore hx (h.of_model_obj hI hg)⟩

end CobordismLow
