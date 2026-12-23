import Canon.CategoryTheory.Idempotents.Condensation.Morita

/-!
# The Karoubi completion of a delooping, and condensable algebras

## Main definitions

* `CategoryTheory.SigmaConstruction C`: a Karoubi completion of the one-object bicategory on `C`.
* `CategoryTheory.IsCondensableAlgebra k A`: condensable algebras.
-/

universe w v u v₁ u₁

namespace CategoryTheory

open Limits MonoidalCategory

set_option linter.checkUnivs false in
/-- A Karoubi completion of the one-object bicategory on an idempotent complete monoidal category
`C`: a Karoubi complete bicategory with an object `star` whose category of endomorphisms is
monoidally equivalent to `C` and from which every object is condensed.  The condensation monads on
that one object form the bicategory `KarCondensation.KarObj`.

What is wrong with it: the Sigma construction `ΣC` of Johnson-Freyd, *On the classification of
topological orders*, Section II, is the completion among linear categories, for `C` linear and
additive, and is given by its universal property.  Here `C`, the bicategory and `loopEquiv` carry no
linear structure, and the universal property is replaced by `condensate`, without a proof that the
two agree.  Only monoidal categories `C` are treated, not higher categories with several monoidal
structures, so that the construction cannot be iterated.  For higher categories without linear
structure the completion is `HigherFusion.IsCondensationEnvelope`. -/
structure SigmaConstruction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [IsIdempotentComplete C] where
  /-- The objects of the completion. -/
  carrier : Type u
  [str : Bicategory.{w, v} carrier]
  /-- The object that comes from the delooping of `C`. -/
  star : carrier
  /-- Its endomorphisms are the objects of `C`. -/
  loopEquiv : EndMonoidal star ≌ C
  [monoidal : loopEquiv.functor.Monoidal]
  [isKaroubiComplete : Bicategory.IsKaroubiComplete carrier]
  /-- Every object is a condensate of it. -/
  condensate (X : carrier) : Nonempty (Bicategory.Condensation star X)

attribute [instance] SigmaConstruction.str SigmaConstruction.monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

structure IsCondensableAlgebra (k : Type w) [Field k] [Linear k C] [LeftRigidCategory C]
    [PivotalCategory C] (A : C) [MonObj A] [ComonObj A] : Prop where
  frobenius_right : ComonObj.comul ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul =
    MonObj.mul ≫ ComonObj.comul
  frobenius_left : A ◁ ComonObj.comul ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A =
    MonObj.mul ≫ ComonObj.comul
  comul_mul : ComonObj.comul ≫ MonObj.mul = 𝟙 A
  isIso_one_counit : IsIso (MonObj.one ≫ ComonObj.counit (X := A))
  connected : Module.finrank k (𝟙_ C ⟶ A) = 1
  symmetric : (ρ_ A).inv ≫
      A ◁ (η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ (PivotalCategory.pivot A).inv ▷ (ᘁA : C)) ≫
      (α_ A A (ᘁA : C)).inv ≫ (MonObj.mul ≫ ComonObj.counit) ▷ (ᘁA : C) ≫ (λ_ (ᘁA : C)).hom =
    (λ_ A).inv ≫ η_ (ᘁA : C) A ▷ A ≫ (α_ (ᘁA : C) A A).hom ≫
      (ᘁA : C) ◁ (MonObj.mul ≫ ComonObj.counit) ≫ (ρ_ (ᘁA : C)).hom

end CategoryTheory
