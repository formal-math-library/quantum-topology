/-
Unit composites of `PrTensor.CentralAlg` from the unit laws of `Canon.CentralAlgebra`.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Units
import Canon.BraidedDualizability.CentralAdjunction.Proofs.RegularIso
import Canon.BraidedDualizability.CentralAdjunction.Proofs.UnitTransport

/-!
# Unit composites with regular algebras

A composite of a regular `PrTensor.CentralAlg` with an algebra, whose `algComposition` is the unit
composite of `Canon.CentralAlgebra` moved to the regular algebra, is a unit composite.

* `BraidedDualizability.isLeftUnitComposite_of_algComposition`,
  `BraidedDualizability.isRightUnitComposite_of_algComposition`: the two unit relations.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open PrTensor Canon.Bridge.PrTensorCells

universe u

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal brBraided

variable {k : Type u} [Field k]

/-- The passage between the two restrictions of the regular algebra, through the identity
`Canon.CentralAlgebra`, is by the unitors. -/
theorem regularIso_rightIso_inv_leftIso_hom (A : BrTensCat k) (a : A.carrier) :
    (((regularIso A).rightIso.inv.app a).f ≫ ((regularIso A).leftIso.hom.app a).f :
      𝟙_ A.carrier ⊗ a ⟶ a ⊗ 𝟙_ A.carrier) = (λ_ a).hom ≫ (ρ_ a).inv := by
  change ((η (Canon.CentralAlgebra.id (br A)).central.left ▷ _ ≫ (λ_ _).hom).f ≫
    ((ρ_ _).inv ≫ _ ◁ ε (Canon.CentralAlgebra.id (br A)).central.right).f) = _
  erw [Center.comp_f, Center.comp_f, Center.whiskerRight_f, Center.whiskerLeft_f,
    Center.leftUnitor_hom_f, Center.rightUnitor_inv_f]
  change (𝟙 (𝟙_ A.carrier) ▷ a ≫ (λ_ a).hom) ≫ (ρ_ a).inv ≫ a ◁ 𝟙 (𝟙_ A.carrier) = _
  simp

variable {A B : BrTensCat k} {F : CentralAlg A B}

/-- A composite whose `algComposition` is the left unit composite of `Canon.CentralAlgebra`, moved
to the regular algebra, is a left unit composite. -/
theorem isLeftUnitComposite_of_algComposition
    (l : CentralAlg.Composite (CentralAlg.regular A) F F)
    (h : algComposition l =
      (regularIso A).compositionFst (Canon.CentralAlgebraComposition.leftUnit (alg F))) :
    IsLeftUnitComposite l := by
  obtain ⟨ι, hι, h₁, h₂⟩ :=
    (regularIso A).exists_restriction_leftUnit_compositionFst (alg F)
  generalize hg : (regularIso A).compositionFst
    (Canon.CentralAlgebraComposition.leftUnit (alg F)) = g at h ι hι h₁ h₂
  subst h
  refine @isLeftUnitComposite_of_restriction _ _ _ _ _ l ι hι (fun a => ?_) (fun b => ?_)
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
      ((h₁ a).trans ?_)
    refine (congrArg₂ (fun s t => s ≫ t) (congrArg (fun t => (algComposition l).proj.map
      (t ×ₘ 𝟙 (𝟙_ F.carrier))) (regularIso_rightIso_inv_leftIso_hom A a))
      (algComposition_leftIso_inv_app l a)).trans ?_
    refine ((Functor.uncurry.obj l.balanced.functor).map_comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun t => (Functor.uncurry.obj l.balanced.functor).map t ≫ _)
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  · have key := congrArg (fun t => t ≫ ι.hom.app (F.right.obj b).1) (compositeRightIso_hom_app l b)
    refine (Eq.trans ?_ (key.symm.trans (h₂ b)))
    refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact congrArg (fun t => (compositeProj l).map (t ×ₘ 𝟙 _) ≫ ι.hom.app _)
      (η_left_forget (CentralAlg.regular A)).symm

/-- A composite whose `algComposition` is the right unit composite of `Canon.CentralAlgebra`,
moved to the regular algebra, is a right unit composite. -/
theorem isRightUnitComposite_of_algComposition
    (r : CentralAlg.Composite F (CentralAlg.regular B) F)
    (h : algComposition r =
      (regularIso B).compositionSnd (Canon.CentralAlgebraComposition.rightUnit (alg F))) :
    IsRightUnitComposite r := by
  obtain ⟨ι, hι, h₁, h₂⟩ :=
    (regularIso B).exists_restriction_rightUnit_compositionSnd (alg F)
  generalize hg : (regularIso B).compositionSnd
    (Canon.CentralAlgebraComposition.rightUnit (alg F)) = g at h ι hι h₁ h₂
  subst h
  refine @isRightUnitComposite_of_restriction _ _ _ _ _ r ι hι (fun a => ?_) (fun b => ?_)
  · have key := congrArg (fun t => t ≫ ι.hom.app (F.left.obj a).1) (compositeLeftIso_hom_app r a)
    refine (Eq.trans ?_ (key.symm.trans (h₂ a)))
    refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact congrArg (fun t => (compositeProj r).map (𝟙 _ ×ₘ t) ≫ ι.hom.app _)
      (η_right_forget (CentralAlg.regular B)).symm
  · refine (h₁ b).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg₂ (fun s t => s ≫ t) (compositeRightIso_hom_app r b)
      (congrArg (fun t => (algComposition r).proj.map (𝟙 (𝟙_ F.carrier) ×ₘ t))
        (regularIso_rightIso_inv_leftIso_hom B b))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun t => _ ≫ (compositeProj r).map (t ×ₘ 𝟙 _) ≫ _) (η_left_forget F)

end BraidedDualizability
