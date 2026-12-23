/-
The Turaev–Viro boundary theorem reduced to the value at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.TVBoundary.Statements
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.Nonzero
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ObjValueTheories
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.TVExistence

/-!
# Reduction of the Turaev–Viro boundary theorem to the circle

Every conjunct of the theorem is known except the computation of the value at the bounding circle.

## Main results

* `HigherFusion.tvBoundary_of_circleValue`: the theorem, given that the value at the bounding
  circle is the Drinfeld centre.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- The Turaev–Viro boundary theorem holds once every theory with value a fusion category at the
point takes the Drinfeld centre of that category as its value at the bounding circle. -/
theorem tvBoundary_of_circleValue
    (h : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (E : FusEmbedding C)
      (Φ : FinTensorCat.{0, 0, 1} ℂ) (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj),
      IsFusionCat Φ → E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
        ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B),
          E.IsCircleValue T B ∧ IsCentreOf B Φ) :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        (∃ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) ∧
        (∀ T T', E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
          E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T') →
            IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) T T') ∧
        ∀ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
          (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
              (_ : MonoidalCategory B) (_ : BraidedCategory B),
            E.IsCircleValue T B ∧ IsCentreOf B Φ) ∧
            ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
              IsFramedBoundaryTheory Zb T ∧ IsNonzeroBoundaryTheory Zb ∧
                E.IsRegularBoundaryValue Zb Φ :=
  fun C _ _ E Φ hΦ =>
    ⟨E.exists_isObjValue_evalPoint hΦ,
      fun _ _ h₁ h₂ => E.isEquivalentObj_of_isObjValue_evalPoint h₁ h₂,
      fun T hT => ⟨h C E Φ T hΦ hT, E.exists_isFramedBoundaryTheory_nonzero_regular hΦ hT⟩⟩

end HigherFusion
