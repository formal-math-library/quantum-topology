/-
The value at the bounding circle of a theory with a fusion category at the point.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.LoopModel
import Canon.HigherFusion.GappedBoundary.Proofs.Pants.PartTheories
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.DrinfeldCenter.MultifusionCentre

/-!
# The Drinfeld centre as the value at the bounding circle

The value at the bounding circle of a theory with a fusion category at the point is its Drinfeld
centre, given linear comparisons of the double loops at the category among finite tensor
categories with the centre.

## Main results

* `HigherFusion.FusEmbedding.exists_isCircleValue_isCentreOf`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The circle value is the centre**, given linear comparisons of the double loops at the fusion
category with the centre. -/
theorem exists_isCircleValue_isCentreOf {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (c : GridComparisons (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) (DrinfeldCenter Φ.carrier))
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) c.realize)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B),
      E.IsCircleValue T B ∧ IsCentreOf B Φ := by
  have := hΦ.1
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  obtain ⟨x, hx, hl⟩ := E.exists_isObjLift_isLoopCategory c hc hT
  have h : E.IsCircleValue T (DrinfeldCenter Φ.carrier) := by
    obtain ⟨S, rfl⟩ := E.exists_imageTheory_eq T
    rw [evalPoint_imageTheory] at hx
    exact AdditionalLemmas.CircleCore.isCircleValue_imageTheory E (E.isEquivalentObj_of_objMap hx) hl
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h, IsBraidedEquivalent.refl ℂ _⟩

end HigherFusion.FusEmbedding

end
