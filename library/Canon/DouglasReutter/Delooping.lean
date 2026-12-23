import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided
import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.DouglasReutter.RightOverTwist
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The delooping of a ribbon category as a pivotal 2-category

The delooping of a braided monoidal category `C` is the 2-category with one object whose
category of 1-endomorphisms is `C`; the braiding of `C` gives it the structure of a semistrict
monoidal 2-category.  If `C` is ribbon it is a pivotal 2-category: the object is its own dual,
the adjoints of 1-morphisms are the duals of `C`, and the twist is the right-over twist.  This
file says when a pivotal semistrict monoidal 2-category is this delooping, up to equivalence.

## Main definitions

* `DouglasReutter.IsRibbonDelooping k θ S`: the pivotal 2-category `S` is a delooping of the
  ribbon category `C` over `k` with the ribbon structure `θ`.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite

universe w' w v u v₁ u₁

variable (k : Type w') [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- The pivotal 2-category `S`, on a semistrict monoidal 2-category `M` whose spaces of
2-morphisms are linear over `k`, is a *delooping* of the ribbon category `C` over `k` (a braided
monoidal category with right duals `Xᘁ` and a ribbon structure `θ`, `TensorCat.IsRibbon θ`):

* `B` has only one object, with identity folds and identity cusps, and horizontal composition in
  `B` is linear in each 2-morphism;
* there is an equivalence `F` of categories from `C` to the category of 1-endomorphisms of the
  unit object `I`, additive and linear over `k`, braided monoidal for the composition of
  1-morphisms as tensor product and the interchangers as braiding
  (`CategoryTheory.Bicategory.GrayMonoid.endUnitBraided`);
* the chosen adjoint of the 1-morphism `F X` is the image of `Xᘁ`: an isomorphism between them
  carries the image of the coevaluation of `X` to the chosen unit and the image of
  `ε_X ∘ β ∘ (θ_X ⊗ 1)`, the evaluation on the other side that the ribbon structure gives, to
  the chosen counit;
* `F` takes the twist `θ_X` to the right-over twist of `F X`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.56
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
See more: douglas-reutter-fusion-2-categories-4-manifolds p.52
Convention: k-linear throughout, as the source (pp. 4, 11): ribbon category, hom-categories and the equivalence are linear; a property of a semistrict pivotal 2-category: being up to equivalence the delooping with induced pivotal structure, on a strict model of `C`: self-dual object, identity folds and cusps. -/
def IsRibbonDelooping (θ : 𝟭 C ≅ 𝟭 C) (S : Pivotal P) : Prop :=
  TensorCat.IsRibbon θ ∧ Subsingleton B ∧
    (∀ A : B, ∃ h : _ = _, S.coev A = eqToHom h) ∧
    (∀ A : B, ∃ h : _ = _, S.ev A = eqToHom h) ∧
    (∀ A : B, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h) ∧
    (∀ A : B, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h) ∧
    ((∀ (a b c : B) (f : a ⟶ b) (g g' : b ⟶ c) (r : k) (η η' : g ⟶ g'),
        f ◁ (r • η + η') = r • (f ◁ η) + f ◁ η') ∧
      ∀ (a b c : B) (f f' : a ⟶ b) (g : b ⟶ c) (r : k) (η η' : f ⟶ f'),
        (r • η + η') ▷ g = r • (η ▷ g) + η' ▷ g) ∧
    ∃ (F : C ⥤ (EndMonoidal M.toGrayMonoid.tensorUnit)ᴹᵒᵖ)
      (_ : @Functor.Braided C _ _ _ (EndMonoidal M.toGrayMonoid.tensorUnit)ᴹᵒᵖ _ _
        M.toGrayMonoid.endUnitBraided F),
      F.IsEquivalence ∧
      (∀ X : C, ∃ e : F.obj Xᘁ ≅ endDual P (F.obj X),
        Functor.LaxMonoidal.ε F ≫ F.map (ExactPairing.coevaluation X Xᘁ) ≫
            Functor.OplaxMonoidal.δ F X Xᘁ ≫
              MonoidalCategoryStruct.whiskerLeft (F.obj X) e.hom = endPairUnit P (F.obj X) ∧
          MonoidalCategoryStruct.whiskerLeft (F.obj X) e.hom ≫ endPairCounit P (F.obj X) =
            Functor.LaxMonoidal.μ F X Xᘁ ≫
              F.map (MonoidalCategoryStruct.whiskerRight (θ.hom.app X) Xᘁ ≫
                (BraidedCategory.braiding X Xᘁ).hom ≫ ExactPairing.evaluation X Xᘁ) ≫
              Functor.OplaxMonoidal.η F) ∧
      (∀ {X Y : C} (α β : X ⟶ Y),
        ((F.map (α + β)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) =
          (F.map α).unmop + (F.map β).unmop) ∧
      (∀ {X Y : C} (r : k) (α : X ⟶ Y),
        ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop) ∧
      ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
            ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
          rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
        IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
            ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
          HEq τ (F.map (θ.hom.app X)).unmop

end DouglasReutter
