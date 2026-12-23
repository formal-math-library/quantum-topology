/-
Theorem A′ from exact factors and splitting in a cocomplete target.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CoherentExtension
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.BoundaryEndomorphisms
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.RegularValue

/-!
# Assembly of Theorem A′

Circle values exist, fusion categories are algebra objects at the unit and nonzero boundary theories
have values in the part with fusion endomorphisms. Theorem A′ follows from exact factors with
regular value of these values and from the splitting of idempotents in a fusion tensor cocomplete
target.

* `HigherFusion.turaevViro_of_exactFactor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- Theorem A′ holds once boundary values over modular circle values have exact factors with
regular value and fusion tensor cocomplete targets split idempotents over `Fus`. -/
theorem turaevViro_of_exactFactor
    (hfactor : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C)
      (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (s : (C.obj (1 : ℕ)).Obj)
      (Ξ : FinTensorCat.{0, 0, 1} ℂ),
      IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
        ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
      IsFusionCat Ξ → E.IsObjValue Ξ s →
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B], E.IsCircleValue F B →
        (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
      ∀ (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj),
        IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
      ∀ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ), E.IsPartBoundaryValue Zb f → IsUnitObj E.part a →
          E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) →
            IsFusionCat Φ → E.IsEndCategory Φ.carrier f →
        ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
          (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj), IsFusionCat Ψ ∧
            E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
              (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
            IsExactFactor (n := 0) (E.part_complete.2 (1 : ℕ)) f r)
    (hsplit : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C),
        E.IsFusionTensorCocomplete → E.SplitsOverFus) :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      (∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        E.IsAlgebraObjectAtUnit Φ) ∧
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsFusionTensorCocomplete →
        IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
          ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
        IsFusionCat Ξ → E.IsObjValue Ξ s →
        (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
          [BraidedCategory B],
          E.IsCircleValue F B →
            (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
          ∀ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
            IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
            ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
              (Φ : FinTensorCat.{0, 0, 1} ℂ),
              E.IsPartBoundaryValue Zb f ∧ IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                (∃ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) ∧
                ∀ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
                  IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) F T ∧
                    ∃ Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
                      IsEquivalentObj (symmMonoidalFun (freeBoundaryBord 2) C) Zb Zb' ∧
                        IsFramedBoundaryTheory Zb' T ∧ E.IsRegularBoundaryValue Zb' Φ :=
  turaevViro_of_reconstruction
    (fun _ _ _ E F _ _ _ _ _ => by
      obtain ⟨x, hx⟩ := E.exists_isObjLift_evalPoint F
      obtain ⟨B, _, _, _, _, _, _, _, h⟩ := E.exists_isLoopCategory F hx
      exact ⟨B, _, _, _, _, _, E.isCircleValue_of_isLoopCategory F hx h⟩)
    (fun _ _ _ E _ hΦ => isAlgebraObjectAtUnit_of_isFusionCat E hΦ)
    (fun _ _ _ E _ _ hZ hnz => E.exists_boundaryInput hZ hnz)
    fun C hC hN E F s Ξ hco hs hΞ hv B _ _ _ _ _ hB hmod Zb hZ hnz a b f Φ hf ha hb hΦ hEnd => by
      obtain ⟨Ψ, p, r, hΨ, hr, h⟩ :=
        hfactor C hC hN E F s Ξ hs hΞ hv B hB hmod Zb hZ hnz a b f Φ hf ha hb hΦ hEnd
      obtain ⟨hE, hval⟩ :=
        E.regularValue_of_isExactFactor (hsplit C hC hN E hco) hs hv hΨ hb hr h
      exact ⟨Ψ, regularFromVect Ψ, hΨ, hE, isRegularModule_regularFromVect Ψ, hval⟩

end HigherFusion

end
