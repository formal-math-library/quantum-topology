/-
Theorem A reduced to the value at the circle and the two facts about a boundary value.
-/
import Canon.HigherFusion.GappedBoundary.TheoremA.Statements
import Canon.HigherFusion.GappedBoundary.Proofs.InvertibleNondegenerate
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reduction of Theorem A

What Theorem A takes are the existence of the value at the bounding
circle, a boundary value in the fully dualizable part with fusion endomorphisms `Φ`, and the
comparison of the circle value, once it is a non-degenerate fusion category, with the centre of
`Φ`.

## Main results

* `HigherFusion.theoremA_of_boundaryValue`: Theorem A from these three inputs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- Theorem A holds once circle values exist and are multifusion, boundary values with fusion
endomorphisms lie in the part, and non-degenerate circle values are the centres of these. -/
theorem theoremA_of_boundaryValue
    (hcirc : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
      (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
      IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
        ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
      IsFusionCat Ξ → E.IsObjValue Ξ s →
      (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
        (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B], E.IsCircleValue F B → IsMultifusion ℂ B)
    (hval : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
      (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj),
      IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
      ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsPartBoundaryValue Zb f ∧ IsUnitObj E.part a ∧
          E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
            IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f)
    (hcentre : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (B : Type 1)
      [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
      [IsFusion ℂ B],
      E.IsCircleValue F B → HasTrivialMugerCenter B →
      ∀ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ),
        IsUnitObj E.part a → E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) →
          IsFusionCat Φ → E.IsEndCategory Φ.carrier f → IsCentreOf B Φ) :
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
  fun C hC E F s Ξ hs hΞ hv => ⟨(hcirc C hC E F s Ξ hs hΞ hv).1,
      fun B _ _ _ _ _ hB hinv Zb hZ hnz => by
        have := (hcirc C hC E F s Ξ hs hΞ hv).2 B hB
        have := hinv.isFusion
        obtain ⟨a, b, f, Φ, hf, ha, hb, hΦ, hEnd⟩ := hval C hC E F Zb hZ hnz
        exact ⟨a, b, f, Φ, hf, hΦ, hEnd,
          hcentre C hC E F B hB hinv.hasTrivialMugerCenter a b f Φ ha hb hΦ hEnd⟩⟩

end HigherFusion
