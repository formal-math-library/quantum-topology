/-
Strong transformations read along a reassociation of composites of pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Transformations and reassociated composites

The composites `(P.comp Q).comp T` and `P.comp (Q.comp T)` have the same values and equal
constraints, as do `(Pseudofunctor.id).comp P`, `P.comp Pseudofunctor.id` and `P`. A strong
transformation between the first is one between the others, with the same components and squares.

## Main definitions

* `CategoryTheory.Pseudofunctor.StrongTrans.assocSource`,
  `CategoryTheory.Pseudofunctor.StrongTrans.assocSource'`,
  `CategoryTheory.Pseudofunctor.StrongTrans.assocTarget`,
  `CategoryTheory.Pseudofunctor.StrongTrans.assocTarget'`: reading along associativity.
* `CategoryTheory.Pseudofunctor.StrongTrans.targetCompId`,
  `CategoryTheory.Pseudofunctor.StrongTrans.targetIdComp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.sourceCompId`: along unitality.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]
  {P : A ⥤ᵖ B} {Q : B ⥤ᵖ C} {T : C ⥤ᵖ D} {G : A ⥤ᵖ D}

/-- A transformation out of `(P.comp Q).comp T`, out of `P.comp (Q.comp T)`. -/
@[simps]
def assocSource (η : (P.comp Q).comp T ⟶ G) : P.comp (Q.comp T) ⟶ G where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := by
    have h := η.naturality_id a
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h
  naturality_comp f g := by
    have h := η.naturality_comp f g
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h

/-- A transformation out of `P.comp (Q.comp T)`, out of `(P.comp Q).comp T`. -/
@[simps]
def assocSource' (η : P.comp (Q.comp T) ⟶ G) : (P.comp Q).comp T ⟶ G where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := by
    have h := η.naturality_id a
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h
  naturality_comp f g := by
    have h := η.naturality_comp f g
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h

/-- A transformation into `(P.comp Q).comp T`, into `P.comp (Q.comp T)`. -/
@[simps]
def assocTarget (η : G ⟶ (P.comp Q).comp T) : G ⟶ P.comp (Q.comp T) where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := by
    have h := η.naturality_id a
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h
  naturality_comp f g := by
    have h := η.naturality_comp f g
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h

/-- A transformation into `P.comp (Q.comp T)`, into `(P.comp Q).comp T`. -/
@[simps]
def assocTarget' (η : G ⟶ P.comp (Q.comp T)) : G ⟶ (P.comp Q).comp T where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := by
    have h := η.naturality_id a
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h
  naturality_comp f g := by
    have h := η.naturality_comp f g
    dsimp +instances only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
      Category.assoc] using h

variable {F H : A ⥤ᵖ D}

/-- A transformation into `H.comp Pseudofunctor.id`, into `H`. -/
@[simps]
def targetCompId (η : F ⟶ H.comp (Pseudofunctor.id D)) : F ⟶ H where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := Eq.trans (congrArg (fun z => (η.naturality (𝟙 a)).hom ≫ η.app a ◁ z)
    (Category.comp_id (H.mapId a).hom).symm) (η.naturality_id a)
  naturality_comp f g := Eq.trans (congrArg (fun z => (η.naturality (f ≫ g)).hom ≫ η.app _ ◁ z)
    (Category.comp_id (H.mapComp f g).hom).symm) (η.naturality_comp f g)

/-- A transformation into `(Pseudofunctor.id A).comp H`, into `H`. -/
@[simps]
def targetIdComp (η : F ⟶ (Pseudofunctor.id A).comp H) : F ⟶ H where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := Eq.trans (congrArg (fun z => (η.naturality (𝟙 a)).hom ≫ η.app a ◁ z)
    ((Category.id_comp (H.mapId a).hom).symm.trans
      (congrArg (· ≫ (H.mapId a).hom) (H.map₂_id _).symm))) (η.naturality_id a)
  naturality_comp f g := Eq.trans (congrArg (fun z => (η.naturality (f ≫ g)).hom ≫ η.app _ ◁ z)
    ((Category.id_comp (H.mapComp f g).hom).symm.trans
      (congrArg (· ≫ (H.mapComp f g).hom) (H.map₂_id _).symm))) (η.naturality_comp f g)

/-- A transformation out of `F.comp Pseudofunctor.id`, out of `F`. -/
@[simps]
def sourceCompId (η : F.comp (Pseudofunctor.id D) ⟶ H) : F ⟶ H where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := (η.naturality_id a).trans (congrArg (fun z => z ▷ η.app a ≫ _)
    (Category.comp_id (F.mapId a).hom))
  naturality_comp f g := (η.naturality_comp f g).trans (congrArg (fun z => z ▷ η.app _ ≫ _)
    (Category.comp_id (F.mapComp f g).hom))

end CategoryTheory.Pseudofunctor.StrongTrans
