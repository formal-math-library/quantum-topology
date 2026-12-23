/-
Homomorphisms of bicategories lifted along an equivalence on categories of 1-cells.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.InverseBiequivalence
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence

/-!
# Lifting a homomorphism

Let `F : A ⥤ᵖ D` be an equivalence on every category of 1-cells and `G : C ⥤ᵖ D` a homomorphism,
with chosen objects `X c` of `A` and equivalences `G c ⟶ F (X c)`.  Then the cells of `G` have
unique cells over them, and these form a homomorphism `C ⥤ᵖ A` (`Pseudofunctor.Ends.lift`).  If
`G` is a biequivalence and `F` is surjective on objects up to equivalence, so is the lift
(`Pseudofunctor.Ends.isBiequivalence_lift`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Objects of `A` lying over those of `G`, by equivalences. -/
structure Ends (F : A ⥤ᵖ D) (G : C ⥤ᵖ D) where
  /-- The object over the value of `G`. -/
  obj : C → A
  /-- The end at the object. -/
  app (c : C) : G.obj c ⟶ F.obj (obj c)
  /-- Every end is an equivalence. -/
  isEquivalence (c : C) : Bicategory.IsEquivalence (app c)

variable {F : A ⥤ᵖ D} {G : C ⥤ᵖ D}

namespace Ends

variable [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Ends F G)

/-- The 1-cell over the value of `G`. -/
def liftMap {a b : C} (f : a ⟶ b) : E.obj a ⟶ E.obj b :=
  (F.exists_over (E.isEquivalence a) (G.map f) (E.app b)).choose

/-- The square under the 1-cell over the value of `G`. -/
def square {a b : C} (f : a ⟶ b) : G.map f ≫ E.app b ≅ E.app a ≫ F.map (E.liftMap f) :=
  (F.exists_over (E.isEquivalence a) (G.map f) (E.app b)).choose_spec.some

/-- The lift of `G`. -/
def lift : C ⥤ᵖ A where
  obj := E.obj
  map := E.liftMap
  map₂ η := F.reflect₂ (E.isEquivalence _) (E.square _) (E.square _) (G.map₂ η)
  map₂_id _ := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    (OverCell.refl _) (G.map₂_id _)
  map₂_comp η θ := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) (E.square _) (E.square _) (G.map₂ η)).comp
      (F.overCell_reflect₂ (E.isEquivalence _) (E.square _) (E.square _) (G.map₂ θ)))
    (G.map₂_comp η θ)
  mapId a := F.reflect₂Iso (E.isEquivalence a) (E.square (𝟙 a)) (F.idOver (E.app a)) (G.mapId a)
  mapComp f g := F.reflect₂Iso (E.isEquivalence _) (E.square (f ≫ g))
    (F.compOver (E.square f) (E.square g)) (G.mapComp f g)
  map₂_whisker_left f g h η := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).comp (((F.overCell_reflect₂ (E.isEquivalence _) (E.square g)
      (E.square h) (G.map₂ η)).whiskerLeft (E.square f)).comp (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)))
    (G.map₂_whisker_left f η)
  map₂_whisker_right {_ _ _ f g} η h := OverCell.unique (E.isEquivalence _)
    (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).comp (((F.overCell_reflect₂ (E.isEquivalence _) (E.square f)
      (E.square g) (G.map₂ η)).whiskerRight (E.square h)).comp (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)))
    (G.map₂_whisker_right η h)
  map₂_associator f g h := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).comp <| ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).whiskerRight _).comp <|
      (OverCell.associator_hom (E.square f) (E.square g) (E.square h)).comp <|
      ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).whiskerLeft _).comp (F.overCell_reflect₂ (E.isEquivalence _) _ _ _))
    (G.map₂_associator f g h)
  map₂_left_unitor f := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).comp <| ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).whiskerRight _).comp
      (OverCell.leftUnitor_hom (E.square f)))
    (G.map₂_left_unitor f)
  map₂_right_unitor f := OverCell.unique (E.isEquivalence _) (F.overCell_reflect₂ (E.isEquivalence _) _ _ _)
    ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).comp <| ((F.overCell_reflect₂ (E.isEquivalence _) _ _ _).whiskerLeft _).comp
      (OverCell.rightUnitor_hom (E.square f)))
    (G.map₂_right_unitor f)

/-- The value of the lift on a 2-cell lies over that of `G`. -/
theorem overCell_map₂ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    F.OverCell (E.square f) (E.square g) (G.map₂ η) (E.lift.map₂ η) :=
  F.overCell_reflect₂ (E.isEquivalence _) _ _ _

/-- The identity comparison of the lift lies over that of `G`. -/
theorem overCell_mapId (a : C) :
    F.OverCell (E.square (𝟙 a)) (F.idOver (E.app a)) (G.mapId a).hom (E.lift.mapId a).hom :=
  F.overCell_reflect₂ (E.isEquivalence _) _ _ _

/-- The composition comparison of the lift lies over that of `G`. -/
theorem overCell_mapComp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    F.OverCell (E.square (f ≫ g)) (F.compOver (E.square f) (E.square g)) (G.mapComp f g).hom
      (E.lift.mapComp f g).hom :=
  F.overCell_reflect₂ (E.isEquivalence _) _ _ _

/-- The lift is an equivalence on every category of 1-cells on which `G` is one. -/
theorem isEquivalence_mapFunctor (a b : C) [(G.mapFunctor a b).IsEquivalence] :
    (E.lift.mapFunctor a b).IsEquivalence where
  faithful := ⟨fun {f g η θ} h => by
    have h₁ := E.overCell_map₂ η
    rw [show E.lift.map₂ η = E.lift.map₂ θ from h] at h₁
    exact (G.mapFunctor a b).map_injective
      ((F.existsUnique_underCell (E.isEquivalence b) _ _ _).unique h₁ (E.overCell_map₂ θ))⟩
  full := ⟨fun {f g} s => by
    obtain ⟨t, ht, -⟩ :=
      F.existsUnique_underCell (E.isEquivalence b) (E.square f) (E.square g) s
    obtain ⟨η, hη⟩ := (G.mapFunctor a b).map_surjective t
    exact ⟨η, OverCell.unique (E.isEquivalence a) (E.overCell_map₂ η) ht hη⟩⟩
  essSurj := ⟨fun p => by
    obtain ⟨u, ⟨n⟩⟩ := F.exists_under (E.isEquivalence b) (E.app a) p
    exact ⟨_, ⟨F.reflect₂Iso (E.isEquivalence a) (E.square _) n
      ((G.mapFunctor a b).objObjPreimageIso u)⟩⟩⟩

end Ends

/-- Objects over those of `G` exist if `F` is surjective on objects up to equivalence. -/
theorem nonempty_ends (hF : F.IsBiequivalence) (G : C ⥤ᵖ D) : Nonempty (Ends F G) :=
  ⟨{ obj := fun c => (hF.1 (G.obj c)).choose
     app := fun c => (hF.1 (G.obj c)).choose_spec.some.inv
     isEquivalence := fun c => ⟨_, ⟨(hF.1 (G.obj c)).choose_spec.some.counit.symm⟩,
       ⟨(hF.1 (G.obj c)).choose_spec.some.unit.symm⟩⟩ }⟩

/-- The lift of a biequivalence is a biequivalence. -/
theorem Ends.isBiequivalence_lift [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Ends F G)
    (hG : G.IsBiequivalence) : E.lift.IsBiequivalence := by
  refine ⟨fun X => ?_, fun a b => haveI := hG.2 a b; E.isEquivalence_mapFunctor a b⟩
  obtain ⟨c, ⟨ε⟩⟩ := hG.1 (F.obj X)
  obtain ⟨p, ⟨n⟩⟩ := F.exists_over (E.isEquivalence c) ε.hom (𝟙 (F.obj X))
  obtain ⟨q, ⟨η⟩, ⟨ζ⟩⟩ := F.isEquivalence_of_over (E.isEquivalence c)
    ⟨_, ⟨(λ_ (𝟙 (F.obj X))).symm⟩, ⟨λ_ (𝟙 (F.obj X))⟩⟩ ⟨_, ⟨ε.unit⟩, ⟨ε.counit⟩⟩ n
  exact ⟨c, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ζ⟩⟩

end CategoryTheory.Pseudofunctor

end
