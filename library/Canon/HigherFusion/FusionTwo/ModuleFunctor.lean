import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory

/-!
# Module 2-functors, module transformations and module modifications

A module 2-functor between left module 2-categories over `C` is a pseudofunctor with a pseudonatural
equivalence that commutes it past the action and two invertible modifications for the
associativity and the unit of the action, subject to two axioms. A module transformation is a
pseudonatural transformation with an invertible modification against these equivalences, subject
to two axioms, and a module modification is a modification compatible with these.

## Main definitions

* `HigherFusion.ModuleTwoFunctor A B`: module 2-functors.
* `HigherFusion.ModuleTwoFunctor.Transformation F G`: module transformations.
* `HigherFusion.ModuleTwoFunctor.Transformation.IsModuleModification`: module modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- A pseudofunctor between the carriers of two module 2-categories with a pseudonatural
equivalence `χ : c ▷ F m → F (c ▷ m)`: a module 2-functor without its modifications and equations. The components of `χ` being equivalences, it
determines an adjoint inverse up to unique isomorphism. -/
structure ModuleTwoFunctorData (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N) extends
    Pseudofunctor M N where
  /-- The transformation `c ▷ F m → F (c ▷ m)`. -/
  χ : ((Pseudofunctor.id C).prod toPseudofunctor).comp B.act ⟶ A.act.comp toPseudofunctor
  /-- Every component of `χ` is an equivalence. -/
  χ_isEquivalence : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence χ

namespace ModuleTwoFunctorData

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctorData A B)

/-- The component `c ▷ F m ⟶ F (c ▷ m)`. -/
def χApp (c : C) (m : M) : B.actObj c (F.obj m) ⟶ F.obj (A.actObj c m) := F.χ.app (c, m)

/-- The pseudonaturality 2-morphism of `χ`. -/
def χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (F.map x) ≫ F.χApp c' m' ≅ F.χApp c m ≫ F.map (A.actHom f x) :=
  F.χ.naturality (f ×ₘ x)

/-- The path `χ, F (α ▷ 1), F α, F (1 ▷ α)` at which both sides of the equation at
`(a, b, c, m)` start. -/
abbrev assocSource (a b c : C) (m : M) :
    B.actObj (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ⟶
      F.obj (A.actObj a (A.actObj b (A.actObj c m))) :=
  F.χApp (MC.tensorObj (MC.tensorObj a b) c) m ≫ F.map (A.actHom (MC.assocApp a b c) (𝟙 m)) ≫
    F.map (A.assocApp a (MC.tensorObj b c) m) ≫ F.map (A.actHom (𝟙 a) (A.assocApp b c m))

/-- The path `α, α, 1 ▷ (1 ▷ χ), 1 ▷ χ, χ` at which both sides of that equation end. -/
abbrev assocTarget (a b c : C) (m : M) :
    B.actObj (MC.tensorObj (MC.tensorObj a b) c) (F.obj m) ⟶
      F.obj (A.actObj a (A.actObj b (A.actObj c m))) :=
  B.assocApp (MC.tensorObj a b) c (F.obj m) ≫ B.assocApp a b (B.actObj c (F.obj m)) ≫
    B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m)) ≫
    B.actHom (𝟙 a) (F.χApp b (A.actObj c m)) ≫ F.χApp a (A.actObj b (A.actObj c m))

/-- The type of the components of an associativity modification `ω_{a,b,m}`. -/
abbrev AssocCell (a b : C) (m : M) :=
  F.χApp (MC.tensorObj a b) m ≫ F.map (A.assocApp a b m) ≅
    B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)

/-- The type of the components of a unit modification `γ_m`. -/
abbrev UnitCell (m : M) :=
  B.unitApp (F.obj m) ≅ F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)

/-- The *associativity axiom* of a module 2-functor with cells `ω`: at all `a b c m` the pasting of
three cells `ω` with the pentagonator of `B` equals the pasting of two cells `ω` with the image of
the pentagonator of `A`. Composites are in diagrammatic order. -/
def AssocAxiom (ω : ∀ a b m, F.AssocCell a b m) : Prop :=
  ∀ (a b c : C) (m : M),
    (𝟙 (F.assocSource a b c m) ⊗≫
      ((F.χNat (MC.assocApp a b c) (𝟙 m)).inv ≫
          (B.actHomIso (Iso.refl (MC.assocApp a b c)) (F.toPseudofunctor.mapId m)).hom ▷
            F.χApp (MC.tensorObj a (MC.tensorObj b c)) m) ▷
        (F.map (A.assocApp a (MC.tensorObj b c) m) ≫
          F.map (A.actHom (𝟙 a) (A.assocApp b c m))) ⊗≫
      B.actHom (MC.assocApp a b c) (𝟙 (F.obj m)) ◁ (ω a (MC.tensorObj b c) m).hom ▷
        F.map (A.actHom (𝟙 a) (A.assocApp b c m)) ⊗≫
      (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m)) ≫ B.assocApp a (MC.tensorObj b c) (F.obj m) ≫
          B.actHom (𝟙 a) (F.χApp (MC.tensorObj b c) m)) ◁
        (F.χNat (𝟙 a) (A.assocApp b c m)).inv ⊗≫
      (B.actHom (MC.assocApp a b c) (𝟙 (F.obj m)) ≫ B.assocApp a (MC.tensorObj b c) (F.obj m)) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp (MC.tensorObj b c) m)
              (F.map (A.assocApp b c m)) ≪≫
            B.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (ω b c m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (B.assocApp b c (F.obj m))
              (B.actHom (𝟙 b) (F.χApp c m) ≫
                F.χApp b (A.actObj c m))).symm ≪≫
            whiskerLeftIso _ (B.actComp (𝟙 a) (𝟙 a)
              (B.actHom (𝟙 b) (F.χApp c m))
              (F.χApp b (A.actObj c m))).symm).hom ▷
          F.χApp a (A.actObj b (A.actObj c m)) ⊗≫
      (B.pentagonator a b c (F.obj m)).hom ▷
        (B.actHom (𝟙 a) (B.actHom (𝟙 b) (F.χApp c m)) ≫
          B.actHom (𝟙 a) (F.χApp b (A.actObj c m)) ≫
          F.χApp a (A.actObj b (A.actObj c m))) ⊗≫
      𝟙 (F.assocTarget a b c m)) =
    𝟙 _ ⊗≫
      F.χApp (MC.tensorObj (MC.tensorObj a b) c) m ◁
        ((F.toPseudofunctor.mapComp₃ _ _ _).inv ≫ F.map₂ (A.pentagonator a b c m).hom ≫
          (F.toPseudofunctor.mapComp _ _).hom) ⊗≫
      (ω (MC.tensorObj a b) c m).hom ▷ F.map (A.assocApp a b (A.actObj c m)) ⊗≫
      (B.assocApp (MC.tensorObj a b) c (F.obj m) ≫
          B.actHom (𝟙 (MC.tensorObj a b)) (F.χApp c m)) ◁
        (ω a b (A.actObj c m)).hom ⊗≫
      B.assocApp (MC.tensorObj a b) c (F.obj m) ◁
        ((B.actHomIso (MC.tensorIdIso a b).symm
              (Iso.refl (F.χApp c m))).hom ▷
            B.assocApp a b (F.obj (A.actObj c m)) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (F.χApp c m)).hom) ▷
        (B.actHom (𝟙 a) (F.χApp b (A.actObj c m)) ≫
          F.χApp a (A.actObj b (A.actObj c m))) ⊗≫ 𝟙 _

/-- The *unit axiom* of a module 2-functor with cells `ω` and `γ`: at all `a`, `m` the pasting of
`ω`, `γ` and the middle triangle of `B` equals the image of the middle triangle of `A`. Composites are in diagrammatic order. -/
def UnitAxiom (ω : ∀ a b m, F.AssocCell a b m) (γ : ∀ m, F.UnitCell m) : Prop :=
  ∀ (a : C) (m : M),
    (ω a MC.tensorUnit.unit m).hom ▷ F.map (A.actHom (𝟙 a) (A.unitApp m)) ⊗≫
      (B.assocApp a MC.tensorUnit.unit (F.obj m) ≫
          B.actHom (𝟙 a) (F.χApp MC.tensorUnit.unit m)) ◁
        (F.χNat (𝟙 a) (A.unitApp m)).inv ⊗≫
      B.assocApp a MC.tensorUnit.unit (F.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m)
            (F.map (A.unitApp m)) ≪≫ B.actHomIso (λ_ (𝟙 a)) (γ m).symm).hom ▷
          F.χApp a m ⊗≫
      (B.mu a (F.obj m)).inv ▷ F.χApp a m =
    𝟙 _ ⊗≫
      F.χApp (MC.tensorObj a MC.tensorUnit.unit) m ◁
        ((F.toPseudofunctor.mapComp _ _).inv ≫ F.map₂ (A.mu a m).inv) ⊗≫
      ((F.χNat (MC.tensorUnit.rApp a) (𝟙 m)).inv ≫
        (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (F.toPseudofunctor.mapId m)).hom ▷
          F.χApp a m)

end ModuleTwoFunctorData

/-- A *module 2-functor* from `A` to `B`: a pseudofunctor `F`, a pseudonatural equivalence
`χ : c ▷ F m → F (c ▷ m)`, invertible modifications `ω` and `γ` for the associativity and the unit
of the actions, and two equations, one at `(a, b, c, m)` and one at `(a, I, m)`.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: `χ` is pseudonatural with equivalences as components, which fixes an adjoint inverse up to unique isomorphism; composites are in diagrammatic order; `ω` and `γ` are oriented as for monoidal homomorphisms, whose two equations, with last variable in the module, are the two asked. -/
structure ModuleTwoFunctor (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N) extends
    ModuleTwoFunctorData A B where
  /-- The component `ω_{a,b,m}`. -/
  ω (a b : C) (m : M) : toModuleTwoFunctorData.AssocCell a b m
  /-- `ω` is a modification. -/
  ω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    B.actHom (MC.tensorHom f g) (map x) ◁ (ω a' b' m').hom ≫
        (pasteNat (B.assocNat f g (map x))
          (pasteNat (B.actNat (idNat f) (toModuleTwoFunctorData.χNat g x))
            (toModuleTwoFunctorData.χNat f (A.actHom g x)))).hom =
      (pasteNat (toModuleTwoFunctorData.χNat (MC.tensorHom f g) x)
          (toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
        (ω a b m).hom ▷ map (A.actHom f (A.actHom g x))
  /-- The component `γ_m`. -/
  γ (m : M) : toModuleTwoFunctorData.UnitCell m
  /-- `γ` is a modification. -/
  γ_naturality {m m' : M} (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (map x) ◁ (γ m').hom ≫
        (pasteNat (toModuleTwoFunctorData.χNat (𝟙 MC.tensorUnit.unit) x)
          (toPseudofunctor.mapSquare (A.unitNat x))).hom =
      (B.unitNat (map x)).hom ≫ (γ m).hom ▷ map x
  /-- The equation at `(a, b, c, m)`. -/
  assoc_axiom : toModuleTwoFunctorData.AssocAxiom ω
  /-- The equation at `(a, I, m)`. -/
  unit_axiom : toModuleTwoFunctorData.UnitAxiom ω γ

namespace ModuleTwoFunctor

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

open ModuleTwoFunctorData in
/-- A *module transformation* between module 2-functors `F` and `G`: a pseudonatural
transformation `θ` with an invertible modification
`χ^F ≫ θ_{c ▷ m} ≅ (c ▷ θ_m) ≫ χ^G`, subject to an equation at `(a, b, m)` and one at `m`.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: composites are in diagrammatic order. -/
structure Transformation (F G : ModuleTwoFunctor A B) where
  /-- The underlying pseudonatural transformation. -/
  trans : F.toPseudofunctor ⟶ G.toPseudofunctor
  /-- The component at `(c, m)` of the comparison. -/
  comparison (c : C) (m : M) :
    F.χApp c m ≫ trans.app (A.actObj c m) ≅ B.actHom (𝟙 c) (trans.app m) ≫ G.χApp c m
  /-- The comparison is a modification. -/
  comparison_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (F.map x) ◁ (comparison c' m').hom ≫
        (pasteNat (B.actNat (idNat f) (trans.naturality x)) (G.χNat f x)).hom =
      (pasteNat (F.χNat f x) (trans.naturality (A.actHom f x))).hom ≫
        (comparison c m).hom ▷ G.map (A.actHom f x)
  /-- The equation at `(a, b, m)`. -/
  assoc_axiom (a b : C) (m : M) :
    F.χApp (MC.tensorObj a b) m ◁ (trans.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ trans.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (comparison a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp b m) (trans.app (A.actObj b m)) ≪≫
            B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (comparison b m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (trans.app m)) (G.χApp b m)).symm).hom ▷
          G.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (comparison (MC.tensorObj a b) m).hom ▷ G.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (trans.app m) ◁ (G.ω a b m).hom ⊗≫
      ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (trans.app m))).hom ▷
            B.assocApp a b (G.obj m) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (trans.app m)).hom) ▷
        (B.actHom (𝟙 a) (G.χApp b m) ≫ G.χApp a (A.actObj b m)) ⊗≫ 𝟙 _
  /-- The equation at `m`. -/
  unit_axiom (m : M) :
    (F.γ m).hom ▷ trans.app m ⊗≫
      F.χApp MC.tensorUnit.unit m ◁ (trans.naturality (A.unitApp m)).hom ⊗≫
      (comparison MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m) =
    (B.unitNat (trans.app m)).inv ⊗≫
      B.actHom (𝟙 MC.tensorUnit.unit) (trans.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _

/-- A modification between the underlying transformations of two module transformations is a
*module modification* if it commutes with their comparisons.

See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
def Transformation.IsModuleModification {F G : ModuleTwoFunctor A B} {θ θ' : Transformation F G}
    (Γ : θ.trans ⟶ θ'.trans) : Prop :=
  ∀ (c : C) (m : M),
    F.χApp c m ◁ Γ.as.app (A.actObj c m) ≫ (θ'.comparison c m).hom =
      (θ.comparison c m).hom ≫ B.act.map₂ (𝟙 (𝟙 c) ×ₘ Γ.as.app m) ▷ G.χApp c m

end ModuleTwoFunctor

end HigherFusion
