import Canon.HigherFusion.FusionTwo.ModuleFunctor

/-!
# Composition cells for module 2-functors and module transformations

The comparison cells of identity and composite module transformations and of the composite of
module 2-functors with transformations on either side, and the cells `χ`, `ω`, `γ` of composite
module 2-functors.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The comparison of the identity transformation. -/
def idComparison (F : ModuleTwoFunctor A B) (c : C) (m : M) :
    F.χApp c m ≫ 𝟙 (F.obj (A.actObj c m)) ≅
      B.actHom (𝟙 c) (𝟙 (F.obj m)) ≫ F.χApp c m :=
  ρ_ (F.χApp c m) ≪≫ (λ_ (F.χApp c m)).symm ≪≫
    whiskerRightIso (B.actIdIso c (F.obj m)).symm (F.χApp c m)

/-- The comparison of a composite transformation. -/
def Transformation.compComparison {F G H : ModuleTwoFunctor A B} (θ : Transformation F G)
    (φ : Transformation G H) (c : C) (m : M) :
    F.χApp c m ≫ θ.trans.app (A.actObj c m) ≫ φ.trans.app (A.actObj c m) ≅
      B.actHom (𝟙 c) (θ.trans.app m ≫ φ.trans.app m) ≫ H.χApp c m :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.comparison c m) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (φ.comparison c m) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (B.actComp (𝟙 c) (𝟙 c) (θ.trans.app m) (φ.trans.app m) ≪≫
      B.actHomIso (λ_ (𝟙 c)) (Iso.refl _)) (H.χApp c m)

variable (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The component `χ^G ≫ G (χ^F)` of the composite `F` followed by `G`. -/
def compχApp (c : C) (m : M) :
    D.actObj c (G.obj (F.obj m)) ⟶ G.obj (F.obj (A.actObj c m)) :=
  G.χApp c (F.obj m) ≫ G.map (F.χApp c m)

/-- The pseudonaturality 2-morphism of `compχApp`. -/
def compχNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    D.actHom f (G.map (F.map x)) ≫ compχApp F G c' m' ≅
      compχApp F G c m ≫ G.map (F.map (A.actHom f x)) :=
  pasteNat (G.χNat f (F.map x)) (G.toPseudofunctor.mapSquare (F.χNat f x))

/-- The cell `ω` of a composite. -/
def compω (a b : C) (m : M) :
    compχApp F G (MC.tensorObj a b) m ≫ G.map (F.map (A.assocApp a b m)) ≅
      D.assocApp a b (G.obj (F.obj m)) ≫ D.actHom (𝟙 a) (compχApp F G b m) ≫
        compχApp F G a (A.actObj b m) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (G.χApp (MC.tensorObj a b) (F.obj m))
      ((G.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω a b m) ≪≫
        G.toPseudofunctor.mapComp₃ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (G.ω a b (F.obj m))
      (G.map (B.actHom (𝟙 a) (F.χApp b m)) ≫ G.map (F.χApp a (A.actObj b m))) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (D.assocApp a b (G.obj (F.obj m)))
      (α_ _ _ _ ≪≫
        whiskerLeftIso (D.actHom (𝟙 a) (G.χApp b (F.obj m)))
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso (G.χNat (𝟙 a) (F.χApp b m)).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj m)) (G.map (F.χApp b m)) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)) (compχApp F G a (A.actObj b m)))

/-- The cell `γ` of a composite. -/
def compγ (m : M) :
    D.unitApp (G.obj (F.obj m)) ≅
      compχApp F G MC.tensorUnit.unit m ≫ G.map (F.map (A.unitApp m)) :=
  G.γ (F.obj m) ≪≫
    whiskerLeftIso (G.χApp MC.tensorUnit.unit (F.obj m))
      (G.map₂Iso (F.γ m) ≪≫ G.mapComp _ _) ≪≫ (α_ _ _ _).symm

variable {F G}

/-- The comparison of a transformation followed by a module 2-functor. -/
def postComparison {F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    compχApp F G c m ≫ G.map (θ.trans.app (A.actObj c m)) ≅
      D.actHom (𝟙 c) (G.map (θ.trans.app m)) ≫ compχApp F' G c m :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (G.χApp c (F.obj m))
      ((G.mapComp _ _).symm ≪≫ G.map₂Iso (θ.comparison c m) ≪≫ G.mapComp _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (G.χNat (𝟙 c) (θ.trans.app m)).symm _ ≪≫ α_ _ _ _

/-- The comparison of a module 2-functor followed by a transformation. -/
def preComparison (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') (c : C) (m : M) :
    compχApp F G c m ≫ θ.trans.app (F.obj (A.actObj c m)) ≅
      D.actHom (𝟙 c) (θ.trans.app (F.obj m)) ≫ compχApp F G' c m :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.trans.naturality (F.χApp c m)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (θ.comparison c (F.obj m)) _ ≪≫ α_ _ _ _

end HigherFusion.ModuleTwoFunctor
