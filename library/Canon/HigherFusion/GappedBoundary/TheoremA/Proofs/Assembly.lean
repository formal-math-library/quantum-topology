/-
Theorem A reduced to the boundary value.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.CentreInput
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.Reduction

/-!
# Theorem A from boundary values

Circle values exist, are multifusion and, when non-degenerate, are centres of the endomorphisms of
1-morphisms from a unit to an object over `F(+)`. So Theorem A needs of a nonzero boundary theory
only its value in the fully dualizable part, with fusion endomorphisms.

* `HigherFusion.theoremA_of_boundaryInput`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- Theorem A holds once boundary values with fusion endomorphisms lie in the part. -/
theorem theoremA_of_boundaryInput
    (hval : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
      (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj),
      IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
      ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsPartBoundaryValue Zb f ∧ IsUnitObj E.part a ∧
          E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
            IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f) :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
        IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
          ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
        IsFusionCat Ξ → E.IsObjValue Ξ s →
        (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
          [BraidedCategory B],
          E.IsCircleValue F B → IsInvertibleBraidedCategory ℂ B →
          ∀ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
            IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
            ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
              (Φ : FinTensorCat.{0, 0, 1} ℂ),
              E.IsPartBoundaryValue Zb f ∧
                IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                  IsCentreOf B Φ :=
  theoremA_of_boundaryValue
    (fun _ _ E F _ _ _ _ _ => ⟨E.exists_isCircleValue F,
      fun _ _ _ _ _ _ hB => hB.isMultifusion⟩)
    hval
    (fun _ _ E _ _ _ _ _ _ _ _ hcv hB _ _ _ _ ha hb hΦ hEnd =>
      E.isCentreOf_endCategory hcv hB ha hb hΦ hEnd)

end HigherFusion
