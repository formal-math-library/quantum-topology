import Canon.CobordismGeneral.Algebras.Statements
import Canon.CobordismGeneral.Algebras.Proofs.Assembly
import Canon.CobordismGeneral.Algebras.Proofs.FamilyAdjoints
import Canon.CobordismGeneral.Algebras.Proofs.HomClauses
import Canon.CobordismGeneral.Algebras.Proofs.HomTransfer
import Canon.CobordismGeneral.Algebras.Proofs.Model
import Canon.CobordismGeneral.Algebras.Proofs.Necessity
import Canon.CobordismGeneral.Algebras.Proofs.NerveHomSpace
import Canon.CobordismGeneral.Algebras.Proofs.OppositeDuals
import Canon.CobordismGeneral.Algebras.Proofs.SufficiencyObjects
import Canon.CobordismGeneral.Algebras.Proofs.UnitTensor

/-!
# Framed two-dimensional field theories with values in algebras: proof

The chains of bimodules over a field, with labels for tensor products, are a functor from Segal's
category to simplicial categories.  A completion of their nerve is the asserted symmetric monoidal
complete 2-fold Segal space.

## Main results

* `CobordismGeneral.exists_algebras_framedTheories_equiv_separable_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Morita
open HigherCat.NUpleSimplicialSpace
open scoped TensorProduct Cardinal

noncomputable section

namespace CobordismGeneral

open Algebras

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.Bicategory.homCategory

/-- **Framed two-dimensional theories with values in algebras are separable algebras.**

Route: the thesis takes from Lurie that an algebra which is separable and projective over the
ground ring is fully dualizable, works in a bicategory whose monoidal structure it leaves open,
and the framed theorem is added here.  The bicategory is here the completion
`Algebras.exists_completion_moritaModel` of the nerve of chains of bimodules, with
`Algebras.modelHomEquiv` for its categories of arrows and `Algebras.isTensorObj_algPoint` for the
product.  Finite separable algebras are fully dualizable by `Algebras.isFullyDualizable_algPoint`,
their strings having duals (`Algebras.admitsAdjoints_deloopingSpace_finiteSeparable`) and adjoints
(`Algebras.hasAdjoints_finiteSeparable`), conversely by
`Algebras.exists_finiteSeparable_of_isFullyDualizable`.  The framed theorem at n = 2,
`CobordismLow.cobordism_hypothesis_framed_dimension_two_proved`, enters through
`Algebras.exists_theoryClassEquiv`.
Departure: the converse and the model are proved in full, where the thesis states the criterion as
a definition. -/
theorem exists_algebras_framedTheories_equiv_separable_proved (k : Type) [Field k] :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      IsSymmetricMonoidalComplete C ∧
      ∃ obj : Alg2.{0} k → (C.obj (1 : ℕ)).Obj,
        (∀ x : (C.obj (1 : ℕ)).Obj, ∃ A : Alg2.{0} k,
          Module.rank k A.carrier ≤ ℵ₀ ∧ IsEquivalentObj (C.obj (1 : ℕ)) x (obj A)) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          ∀ f g : ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj,
            IsHomotopicallyDiscrete
              (((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace f g).core) ∧
        (∃ Φ : ∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
            (hoCat ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)) ≌
              ObjectProperty.FullSubcategory (C := A ⟶ B)
                (fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀)),
          (∀ A (hA : Module.rank k A.carrier ≤ ℵ₀) a,
            IsIdentityArrow (C.obj (1 : ℕ)) a →
              Nonempty (((Φ A A hA hA).functor.obj a).obj ≅ 𝟙 A)) ∧
          ∀ A B D (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀)
            (hD : Module.rank k D.carrier ≤ ℵ₀) a b c,
            IsCompositeArrow (C.obj (1 : ℕ)) a b c →
              Nonempty (((Φ A D hA hD).functor.obj c).obj ≅
                ((Φ A B hA hB).functor.obj a).obj ≫ ((Φ B D hB hD).functor.obj b).obj)) ∧
        TensorCat.IsUnitObj C (m := (1 : ℕ)) (obj ⟨k⟩) ∧
        (∀ A B : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ → Module.rank k B.carrier ≤ ℵ₀ →
          TensorCat.IsTensorObj C (obj A) (obj B) (obj ⟨A.carrier ⊗[k] B.carrier⟩)) ∧
        (∀ A : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ →
          (IsFullyDualizable C (obj A) ↔ ∃ B : Alg2.{0} k,
            Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
              Nonempty (Bicategory.Equivalence A B))) ∧
        (∃ e : SSet.π₀ (symmMonoidalFun (PBordFrGamma 2 2) C).core ≃
            Quot fun B B' : {B : Alg2.{0} k //
                Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier} =>
              Nonempty (Bicategory.Equivalence B.1 B'.1),
          ∀ Z B, e (SSet.π₀.mk Z) = Quot.mk _ B ↔
            IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj B.1)) ∧
        (∃ Z, IsEquivalentObj (C.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨k × k⟩)) ∧
        ∀ Z,
          ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨Polynomial k⟩) ∧
            ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨DualNumber k⟩) := by
  have hG := isSegalCategories_familyFunctor k
  have hd : HasDuals (gammaDoubleNerve (fullSub (familyFunctor k) (finiteSeparableString k))) :=
    ⟨admitsAdjoints_deloopingSpace_finiteSeparable, hasAdjoints_finiteSeparable k⟩
  obtain ⟨C, i, hC, hi⟩ := exists_completion_moritaModel k
  have hL := liftsIsoPairs_familyFunctor (k := k) (m := (1 : ℕ))
  exact algebras_framedTheories_of_model i hC hi algPoint exists_isEquivalentObj_algPoint
    (fun A B f g => isHomotopicallyDiscrete_homSpace_of_isCompletion (hi (1 : ℕ))
      (isCompleteNFoldSegal_homSpace_doubleNerve hL _ _)
      (isHomotopicallyDiscrete_homSpace_homSpace_doubleNerve hL) f g)
    (fun A B => isEquivalence_hoCat_map_homSpaceMap (hi (1 : ℕ)) _ _)
    (fun A B => modelHomEquiv A.1 B.1 A.2 B.2)
    (fun A => nonempty_modelHomEquiv_idHom_iso A.1 A.2)
    (fun A B D t => nonempty_modelHomEquiv_comp_iso A.1 B.1 D.1 A.2 B.2 D.2 t)
    (isUnitObj_algPoint i hC.1)
    (fun A B => isTensorObj_algPoint i A.1 B.1 A.2 B.2)
    (fun A h => by
      obtain ⟨F, hF, hs, he⟩ := exists_finiteSeparable_of_isFullyDualizable i hi h
      have eqv := equivalence_isEquivalentObj (hG.isSymmetricMonoidal_gammaDoubleNerve.1 (1 : ℕ))
      exact ⟨F.objAlg, hF, hs, eqv.trans (eqv.symm he)
        (isEquivalentObj_doubleNervePoint_of_iso _ F.isoObjFamily)⟩)
    (fun B hB hs => isFullyDualizable_algPoint i hG hd hB hs)

end CobordismGeneral
