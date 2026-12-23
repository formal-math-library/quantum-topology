import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.Composite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeModifications
import Canon.Lemmas.HigherFusion.FusionTwo.Module.IdentityFunctor

/-!
# Identity and composite module 2-functors

The identity of a module 2-category is a module 2-functor with identity 1-morphisms as `χ`, and
the composite of two module 2-functors is one with `χ^G ≫ G (χ^F)` as `χ`.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.id A`: the identity module 2-functor.
* `HigherFusion.ModuleTwoFunctor.comp F G`: the composite module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

variable (A) in
/-- The *identity* module 2-functor of a module 2-category: the identity pseudofunctor with
identity 1-morphisms as `χ`.

See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
def id : ModuleTwoFunctor A A where
  toModuleTwoFunctorData := idModuleData A
  ω := idω A
  ω_naturality := idω_naturality A
  γ := idγ A
  γ_naturality := idγ_naturality A
  assoc_axiom := id_assoc_axiom A
  unit_axiom := id_unit_axiom A

/-- The *composite* `F` followed by `G` of two module 2-functors: the composite pseudofunctor with
the composite `c ▷ G (F m) → G (c ▷ F m) → G (F (c ▷ m))` as `χ`.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: composites are in diagrammatic order, so `F.comp G` is `F` followed by `G`, which the source writes `G ∘ F`. -/
def comp (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) : ModuleTwoFunctor A D where
  toPseudofunctor := F.toPseudofunctor.comp G.toPseudofunctor
  χ := compχ F G
  χ_isEquivalence := compχ_isEquivalence F G
  ω := compω F G
  ω_naturality := compω_naturality F G
  γ := compγ F G
  γ_naturality := compγ_naturality F G
  assoc_axiom := comp_assocAxiom F G
  unit_axiom := comp_unitAxiom F G

/-- The component of `χ` of a composite. -/
theorem comp_χApp (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    (F.comp G).χApp c m = compχApp F G c m := rfl

/-- The naturality squares of `χ` of a composite. -/
theorem comp_χNat (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) {c c' : C} {m m' : M}
    (f : c ⟶ c') (x : m ⟶ m') : (F.comp G).χNat f x = compχNat F G f x := rfl

/-- The two ways of forming `χ` of a composite of three module 2-functors differ by a composition
constraint and an associator. -/
def assocχIso {Q : Type u₅} [Bicategory.{w₅, v₅} Q] {R : ModuleTwoCategory MC Q}
    (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R) (c : C)
    (m : M) : compχApp (E.comp F) G c m ≅ compχApp E (F.comp G) c m :=
  whiskerLeftIso (G.χApp c (F.obj (E.obj m))) (G.mapComp (F.χApp c (E.obj m)) (F.map (E.χApp c m)))
    ≪≫ (α_ _ _ _).symm

end HigherFusion.ModuleTwoFunctor
