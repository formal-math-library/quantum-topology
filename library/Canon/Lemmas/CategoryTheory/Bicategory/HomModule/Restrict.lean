/-
Endomorphisms of an object acting through a pseudofunctor.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Action

/-!
# The action restricted along a pseudofunctor

For a pseudofunctor `F` and an object `a`, the category `EndCat a` acts on the 1-morphisms out of
`F a` by composing first with the images.

* `CategoryTheory.Bicategory.HomCat.restrictAction`: the action.
* `CategoryTheory.Bicategory.restrictModule`: the module category.
-/

universe w w' v u v₁ u₁

noncomputable section

namespace CategoryTheory.Bicategory

open MonoidalCategory.MonoidalRightAction

variable {A : Type u₁} [Bicategory.{w', v₁} A] {B : Type u} [Bicategory.{w', v} B] (F : A ⥤ᵖ B)
  (a : A) (d : B)

/-- `EndCat a` acts on `HomCat (F a) d` by composing first with images. -/
@[reducible]
def HomCat.restrictAction :
    MonoidalCategory.MonoidalRightAction (EndCat a) (HomCat (F.obj a) d) where
  actionObj c x := ⟨F.map x.hom ≫ c.hom⟩
  actionHomRight c _ _ f := F.map₂ f ▷ c.hom
  actionHomLeft f x := F.map x.hom ◁ f
  actionAssocIso c x y := HomCat.isoMk
    (whiskerRightIso (F.mapComp y.hom x.hom) c.hom ≪≫ α_ (F.map y.hom) (F.map x.hom) c.hom)
  actionUnitIso c := HomCat.isoMk (whiskerRightIso (F.mapId a) c.hom ≪≫ λ_ c.hom)
  actionHom_def _ _ := rfl
  actionHomRight_id x c := by
    change F.map₂ (𝟙 x.hom) ▷ c.hom = 𝟙 (F.map x.hom ≫ c.hom)
    simp
  id_actionHomLeft x c := whiskerLeft_id (F.map x.hom) c.hom
  actionHom_comp {x x' x'' c c' c''} f₁ f₂ g₁ g₂ := by
    change F.map x.hom ◁ (f₁ ≫ f₂) ≫ F.map₂ (g₁ ≫ g₂) ▷ c''.hom =
      (F.map x.hom ◁ f₁ ≫ F.map₂ g₁ ▷ c'.hom) ≫ (F.map x'.hom ◁ f₂ ≫ F.map₂ g₂ ▷ c''.hom)
    rw [F.map₂_comp]
    exact HomCat.actionHom_comp_aux _ _ _ _
  actionAssocIso_hom_naturality {c c' x₁ y₁ x₂ y₂} f g h := by
    change (F.map (x₂.hom ≫ x₁.hom) ◁ f ≫ F.map₂ (x₂.hom ◁ g ≫ h ▷ y₁.hom) ▷ c'.hom) ≫
        (F.mapComp y₂.hom y₁.hom).hom ▷ c'.hom ≫ (α_ (F.map y₂.hom) (F.map y₁.hom) c'.hom).hom =
      ((F.mapComp x₂.hom x₁.hom).hom ▷ c.hom ≫ (α_ (F.map x₂.hom) (F.map x₁.hom) c.hom).hom) ≫
        F.map x₂.hom ◁ (F.map x₁.hom ◁ f ≫ F.map₂ g ▷ c'.hom) ≫
          F.map₂ h ▷ (F.map y₁.hom ≫ c'.hom)
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right, comp_whiskerRight, Category.assoc]
    simp only [Category.assoc, whiskerLeft_comp, whisker_assoc, whiskerRight_comp]
    rw [whisker_exchange_assoc]
    simp
  actionUnitIso_hom_naturality {c c'} f := by
    change ((F.mapId a).hom ▷ c.hom ≫ (λ_ c.hom).hom) ≫ f =
      F.map (𝟙 a) ◁ f ≫ (F.mapId a).hom ▷ c'.hom ≫ (λ_ c'.hom).hom
    rw [whisker_exchange_assoc]
    simp
  actionHomRight_whiskerRight {y y'} f z c := by
    change F.map₂ (z.hom ◁ f) ▷ c.hom =
      ((F.mapComp z.hom y.hom).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
        F.map z.hom ◁ (F.map₂ f ▷ c.hom) ≫
          (α_ _ _ _).inv ≫ (F.mapComp z.hom y'.hom).inv ▷ c.hom
    simp
  whiskerRight_actionHomLeft x {y y'} f c := by
    change F.map₂ (f ▷ x.hom) ▷ c.hom =
      ((F.mapComp y.hom x.hom).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
        F.map₂ f ▷ (F.map x.hom ≫ c.hom) ≫
          (α_ _ _ _).inv ≫ (F.mapComp y'.hom x.hom).inv ▷ c.hom
    simp
  actionHom_associator x y z c := by
    change F.map₂ (α_ z.hom y.hom x.hom).inv ▷ c.hom ≫
        ((F.mapComp (z.hom ≫ y.hom) x.hom).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
          (F.mapComp z.hom y.hom).hom ▷ (F.map x.hom ≫ c.hom) ≫ (α_ _ _ _).hom =
      ((F.mapComp z.hom (y.hom ≫ x.hom)).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
        F.map z.hom ◁ ((F.mapComp y.hom x.hom).hom ▷ c.hom ≫ (α_ _ _ _).hom)
    have h : F.map₂ (α_ z.hom y.hom x.hom).inv ≫ (F.mapComp (z.hom ≫ y.hom) x.hom).hom ≫
        (F.mapComp z.hom y.hom).hom ▷ F.map x.hom =
        (F.mapComp z.hom (y.hom ≫ x.hom)).hom ≫ F.map z.hom ◁ (F.mapComp y.hom x.hom).hom ≫
          (α_ _ _ _).inv := by
      rw [← cancel_epi (F.map₂ (α_ z.hom y.hom x.hom).hom)]
      rw [← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id, Category.id_comp, F.map₂_associator]
      simp
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← cancel_mono ((F.map z.hom) ◁ (α_ (F.map y.hom) (F.map x.hom) c.hom).inv)]
    simp
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h]
    simp
  actionHom_leftUnitor x c := by
    change F.map₂ (ρ_ x.hom).hom ▷ c.hom =
      ((F.mapComp x.hom (𝟙 a)).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
        F.map x.hom ◁ ((F.mapId a).hom ▷ c.hom ≫ (λ_ c.hom).hom)
    simp
  actionHom_rightUnitor x c := by
    change F.map₂ (λ_ x.hom).hom ▷ c.hom =
      ((F.mapComp (𝟙 a) x.hom).hom ▷ c.hom ≫ (α_ _ _ _).hom) ≫
        (F.mapId a).hom ▷ (F.map x.hom ≫ c.hom) ≫ (λ_ _).hom
    simp

variable [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : A, Linear k (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k A]
  [LocallyLinear k B] [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]

/-- The 1-morphisms out of `F a` as a module category over `EndCat a`. -/
def restrictModule [(F.mapFunctor a a).Additive] [(F.mapFunctor a a).Linear k]
    (h : Linear.IsFiniteSemisimple k (F.obj a ⟶ d)) :
    SemisimpleModuleCat.{w', max v w'} k (EndCat a) where
  carrier := HomCat (F.obj a) d
  action := HomCat.restrictAction F a d
  isFiniteAbelian := HomCat.isFiniteAbelian h
  isSemisimple := HomCat.isSemisimple h
  isLinearRightAction :=
    letI := HomCat.restrictAction F a d
    { add_actionHomLeft := fun f g c => LocallyLinear.whiskerLeft_add k (F.map c.hom) f g
      smul_actionHomLeft := fun r _ _ f c => LocallyLinear.whiskerLeft_smul (F.map c.hom) r f
      actionHomRight_add := fun c x y f g => by
        change F.map₂ (f + g) ▷ c.hom = F.map₂ f ▷ c.hom + F.map₂ g ▷ c.hom
        rw [show F.map₂ (f + g) = F.map₂ f + F.map₂ g from (F.mapFunctor a a).map_add,
          LocallyLinear.add_whiskerRight k]
      actionHomRight_smul := fun r c x y f => by
        change F.map₂ (r • f) ▷ c.hom = r • (F.map₂ f ▷ c.hom)
        rw [show F.map₂ (r • f) = r • F.map₂ f from (F.mapFunctor a a).map_smul r f,
          LocallyLinear.smul_whiskerRight] }

end CategoryTheory.Bicategory

end
