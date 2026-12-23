import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Comparison

/-!
# Evaluation at the point from evaluation on framed functions

When forgetting the labels of the bordisms with a framed function as last time is local,
restriction to these bordisms is a weak equivalence on field theories with values in every
complete target. So evaluation at the point is one as soon as evaluation at the labelled point of
these bordisms is.

## Main results

* `CobordismLow.DimensionTwo.isWeakEquivalence_evalPoint_of_classes`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow.DimensionTwo

open Framed

/-- **Evaluation at the point from framed functions.** If forgetting the labels of framed functions
is local and evaluation at their labelled point is a weak equivalence for `C`, evaluation of framed
field theories at the point is a weak equivalence for `C`. -/
theorem isWeakEquivalence_evalPoint_of_classes
    (hlocal : Local.IsLocal (framedSub.ι ≫ forgetLabels))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C)
    (heval : IsWeakEquivalence (coherentNat.evalAt (F := framedSub.toDiagram)
      (G := Functor.uncurry.obj C) (objectIndex 2) (labelledPoint CriticalData.IsFramed))) :
    IsWeakEquivalence (PBordFrGamma.evalPoint 2 C) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToFieldBord C hC
  refine (hE.comp ?_).of_homotopyClass_eq hEeval.symm
  rw [← forgetLabels_labelledPoint CriticalData.IsFramed, ← coherentNat.precomp_evalAt]
  exact (hlocal C (Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp heval

end CobordismLow.DimensionTwo
