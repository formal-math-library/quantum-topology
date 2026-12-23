/-
Natural families of squares with bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.InverseSquares
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TensorCompanions

/-!
# Natural families of squares with bounding manifolds

Let two homomorphisms to the signature bordism bicategory have structural comparisons.  A family
of maps over diffeomorphisms of objects which commutes with 2-morphisms is natural as soon as
its laws for identities and composites hold below.  An inverse family is then natural as well.

## Main definitions

* `BordismPresentation.Signature.IsStructuralFunctor P F`.
* `BordismPresentation.Signature.naturalOfBase`: the natural family of squares.

## Main results

* `IsStructuralFunctor.sum`, `IsStructuralFunctor.comp_sum`, `IsStructuralFunctor.id`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

universe w v u

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop} {C : Type u} [Bicategory.{w, v} C]

/-- The comparisons of the homomorphism with identities and composites are structural. -/
structure IsStructuralFunctor (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop)
    (F : C ⥤ᵖ SigCat hO) : Prop where
  mapId (X : C) : IsStructuralIso P (F.mapId X)
  mapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : IsStructuralIso P (F.mapComp f g)

namespace IsStructuralFunctor

variable (hP : IsClosedCompanion O T P) (hS : SumLaws O)

/-- The disjoint union has structural comparisons. -/
theorem sum : IsStructuralFunctor P (sumFun hP hS (hO := hO)) where
  mapId X := ⟨hP.tensorIdHom X.1.as X.2.as, hP.tensorIdInv X.1.as X.2.as⟩
  mapComp f g := ⟨hP.tensorCompHom f.1 g.1 f.2 g.2, hP.tensorCompInv f.1 g.1 f.2 g.2⟩

/-- Disjoint union after a homomorphism into pairs with structural comparisons has them too. -/
theorem comp_sum {F : C ⥤ᵖ SigCat hO × SigCat hO}
    (h₁ : ∀ X, IsStructuralIso P ((sumFun hP hS).map₂Iso (F.mapId X)))
    (h₂ : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsStructuralIso P ((sumFun hP hS).map₂Iso (F.mapComp f g))) :
    IsStructuralFunctor P (F.comp (sumFun hP hS)) where
  mapId X := .trans hP.toIsClosedStructural (h₁ X) ((sum hP hS).mapId _)
  mapComp f g := .trans hP.toIsClosedStructural (h₂ f g) ((sum hP hS).mapComp _ _)

include hP in
/-- The identity homomorphism has structural comparisons. -/
theorem id : IsStructuralFunctor P (Pseudofunctor.id (SigCat hO)) where
  mapId _ := .refl hP.toIsClosedStructural _
  mapComp _ _ := .refl hP.toIsClosedStructural _

end IsStructuralFunctor

section Base

variable (hP : IsClosedCompanion O T P) (hS : SumLaws O) (F : C ⥤ᵖ SigCat hO × SigCat hO)

/-- The class of the comparison with an identity of a disjoint union of homomorphisms. -/
theorem baseCell_comp_sum_mapId (X : C) {u : baseHom (F.map (𝟙 X)).1 ⟶ baseHom (𝟙 (F.obj X).1)}
    {v : baseHom (F.map (𝟙 X)).2 ⟶ baseHom (𝟙 (F.obj X).2)}
    (hu : baseCell (F.mapId X).hom.1 = u) (hv : baseCell (F.mapId X).hom.2 = v) :
    baseCell ((F.comp (sumFun hP hS)).mapId X).hom =
      (Oriented.CobBicat.tensor 1).map₂ (a := (base (F.obj X).1, base (F.obj X).2))
          (b := (base (F.obj X).1, base (F.obj X).2))
          (f := baseHom (F.map (𝟙 X)).1 ×ₘ baseHom (F.map (𝟙 X)).2)
          (g := baseHom (𝟙 (F.obj X).1) ×ₘ baseHom (𝟙 (F.obj X).2)) (u ×ₘ v) ≫
        ((Oriented.CobBicat.tensor 1).mapId (base (F.obj X).1, base (F.obj X).2)).hom := by
  subst hu hv
  exact (baseCell_comp _ _).trans
    (congrArg₂ (fun a b => a ≫ b) (baseCell_map₂ hP hS _)
      (baseCell_mapId_hom hP hS (F.obj X).1 (F.obj X).2))

/-- The class of the comparison with a composite of a disjoint union of homomorphisms. -/
theorem baseCell_comp_sum_mapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    {u : baseHom (F.map (f ≫ g)).1 ⟶ baseHom ((F.map f).1 ≫ (F.map g).1)}
    {v : baseHom (F.map (f ≫ g)).2 ⟶ baseHom ((F.map f).2 ≫ (F.map g).2)}
    (hu : baseCell (F.mapComp f g).hom.1 = u) (hv : baseCell (F.mapComp f g).hom.2 = v) :
    baseCell ((F.comp (sumFun hP hS)).mapComp f g).hom =
      (Oriented.CobBicat.tensor 1).map₂ (a := (base (F.obj X).1, base (F.obj X).2))
          (b := (base (F.obj Z).1, base (F.obj Z).2))
          (f := baseHom (F.map (f ≫ g)).1 ×ₘ baseHom (F.map (f ≫ g)).2)
          (g := baseHom ((F.map f).1 ≫ (F.map g).1) ×ₘ baseHom ((F.map f).2 ≫ (F.map g).2))
          (u ×ₘ v) ≫
        ((Oriented.CobBicat.tensor 1).mapComp (a := (base (F.obj X).1, base (F.obj X).2))
          (b := (base (F.obj Y).1, base (F.obj Y).2)) (c := (base (F.obj Z).1, base (F.obj Z).2))
          (baseHom (F.map f).1 ×ₘ baseHom (F.map f).2)
          (baseHom (F.map g).1 ×ₘ baseHom (F.map g).2)).hom := by
  subst hu hv
  exact (baseCell_comp _ _).trans
    (congrArg₂ (fun a b => a ≫ b) (baseCell_map₂ hP hS _)
      (baseCell_mapComp_hom hP hS (F.map f).1 (F.map g).1 (F.map f).2 (F.map g).2))

end Base

variable {hP : IsClosedCompanion O T P} {F G : C ⥤ᵖ SigCat hO}

/-- The natural family of squares of maps over diffeomorphisms of objects which commute with
2-morphisms and whose laws hold below. -/
def naturalOfBase (hF : IsStructuralFunctor P F) (hG : IsStructuralFunctor P G)
    (app : ∀ X : C, TightMap (F.obj X).as (G.obj X).as)
    (core : ∀ {X Y : C} (f : X ⟶ Y), (baseHom (F.map f)).carrier → (baseHom (G.map f)).carrier)
    (isOver : ∀ {X Y : C} (f : X ⟶ Y), IsOverMap T P (app X) (app Y) (core f))
    (natural : ∀ {X Y : C} {f g : X ⟶ Y} (η : f ⟶ g),
      F.map₂ η ▷ companionHom T (app Y) ≫ (overCell hP (isOver g)).hom =
        (overCell hP (isOver f)).hom ≫ companionHom T (app X) ◁ G.map₂ η)
    (base_id : ∀ X : C,
      ((Oriented.CobBicat.companions 1).cell (baseTight (app X)) (baseTight (app X))
            (core (𝟙 X)) (isOver (𝟙 X)).choose).hom ≫
          baseHom (companionHom T (app X)) ◁ baseCell (G.mapId X).hom =
        baseCell (F.mapId X).hom ▷ baseHom (companionHom T (app X)) ≫
          (λ_ (baseHom (companionHom T (app X)))).hom ≫
          (ρ_ (baseHom (companionHom T (app X)))).inv)
    (base_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      ((Oriented.CobBicat.companions 1).cell (baseTight (app X)) (baseTight (app Z))
            (core (f ≫ g)) (isOver (f ≫ g)).choose).hom ≫
          baseHom (companionHom T (app X)) ◁ baseCell (G.mapComp f g).hom =
        baseCell (F.mapComp f g).hom ▷ baseHom (companionHom T (app Z)) ≫ (α_ _ _ _).hom ≫
          baseHom (F.map f) ◁ ((Oriented.CobBicat.companions 1).cell (baseTight (app Y))
            (baseTight (app Z)) (core g) (isOver g).choose).hom ≫ (α_ _ _ _).inv ≫
          ((Oriented.CobBicat.companions 1).cell (baseTight (app X)) (baseTight (app Y))
            (core f) (isOver f).choose).hom ▷ baseHom (G.map g) ≫ (α_ _ _ _).hom) :
    (companions hP).Natural F G where
  app := app
  core := core
  isOver := isOver
  naturality₂ := natural
  naturality_id X := by
    have s := hP.toIsClosedStructural
    exact IsStructuralIso.hom_ext s
      (IsStructuralIso.trans s (isStructuralIso_overCell hP (isOver (𝟙 X)))
        (.whiskerLeft s _ (hG.mapId X))).1
      (IsStructuralIso.trans s (.whiskerRight s (hF.mapId X) _)
        (.trans s (.leftUnitor s _) (.symm s (.rightUnitor s _)))).1
      (by simp [companions]; exact base_id X)
  naturality_comp f g := by
    have s := hP.toIsClosedStructural
    exact IsStructuralIso.hom_ext s
      (IsStructuralIso.trans s (isStructuralIso_overCell hP (isOver (f ≫ g)))
        (.whiskerLeft s _ (hG.mapComp f g))).1
      (IsStructuralIso.trans s (.whiskerRight s (hF.mapComp f g) _)
        (.trans s (.associator s _ _ _) (.trans s (.whiskerLeft s _
          (isStructuralIso_overCell hP (isOver g))) (.trans s (.symm s (.associator s _ _ _))
            (.trans s (.whiskerRight s (isStructuralIso_overCell hP (isOver f)) _)
              (.associator s _ _ _)))))).1 (by simp [companions]; exact base_comp f g)

end BordismPresentation.Signature

end
