/-
Framed three-dimensional field theories with values in finite tensor categories: proof.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Assembly
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.FusionFieldTheory.Framed.Statements
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC

/-!
# Framed theories in dimension three with values in finite tensor categories

Proof of `FusionFieldTheory.framed_fieldTheory_iff_isSeparable`.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat HigherBord TensorCat

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Over an algebraically closed field the values at the point of framed field theories in a
presentation of the 3-category of finite tensor categories are the separable tensor categories,
which are also its fully dualizable objects, and a theory is determined up to equivalence by
this value; presentations exist.

Route: Douglas, Schommer-Pries and Snyder derive this from the dualizability of separable tensor
categories, from the separability of fully dualizable ones and from the framed cobordism
hypothesis. These are `FusionFieldTheory.Dualizable.isFullyDualizable_obj_of_isSeparable`,
`FusionFieldTheory.isSeparable_of_isFullyDualizable` and
`FusionFieldTheory.exists_framedTheory_iff_isFullyDualizable`; uniqueness is the injectivity in
the cobordism hypothesis (`HigherBord.cobordism_hypothesis_framed_proved`),
`FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj`. Departures: the first two are
proved for an arbitrary presentation from its labels, and the second does not pass through the
Drinfeld centre and algebras: adjoints make the evaluation and coevaluation of a duality
semisimple (`FusionFieldTheory.isSeparable_of_universal`), hence the category separable
(`FusionFieldTheory.isSeparable_of_exactPairing`). A presentation exists by
`TensorCat.TCPresentation.exists_presentation`. -/
theorem framed_fieldTheory_iff_isSeparable_proved (k : Type) [Field k] [IsAlgClosed k] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidalComplete A ∧ Nonempty (TCPresentation k A)) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete A →
        ∀ P : TCPresentation k A,
        (∀ B : FinTensorCat.{0, 0, 1} k,
          ((∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
              IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B)) ↔
            IsSeparable k B.carrier) ∧
          (IsFullyDualizable A (P.obj B) ↔ IsSeparable k B.carrier) ∧
          ∀ Z Z' : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) →
              IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z') (P.obj B) →
                SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z =
                  SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z') ∧
        (∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
              (P.obj (FinTensorCat.vect k))) ∧
        ∀ B : FinTensorCat.{0, 0, 1} k, ¬ IsSemisimple B.carrier →
          ¬ ∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) := by
  obtain ⟨A, h₁, h₂, hP⟩ := TCPresentation.exists_presentation k
  exact ⟨⟨A, ⟨h₁, h₂⟩, hP⟩, fun A hA P => framedTheory_clauses hA P fun B =>
    ⟨isSeparable_of_isFullyDualizable P B,
      fun hB => Dualizable.isFullyDualizable_obj_of_isSeparable P hA hB⟩⟩

end FusionFieldTheory
