/-
Maps of strict monoidal categories with duals as monoidal functors.
-/
import Canon.Lemmas.CategoryTheory.Dagger.UnitaryInserter

/-!
# Maps of strict monoidal categories with duals

A map of strict monoidal categories with duals preserves tensor products, duals, units and counits
up to equality.  So it is a pivotal monoidal functor.  Conversely a pivotal functor from a strict
monoidal category with duals that respects adjoints, with unitary comparison isomorphisms, pairs the
images of an object and its dual unitarily.

## Main definitions

* `CategoryTheory.MonoidalCategoryWithDuals.Hom.monoidal`: the map as a monoidal functor.

## Main results

* `CategoryTheory.MonoidalCategoryWithDuals.Hom.isPivotal`: the functor is pivotal.
* `CategoryTheory.MonoidalCategoryWithDuals.isUnitaryFunctor`: a functor respects the structure up
  to unitary isomorphisms.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory ExactPairing PivotalCategory TensorCat
open ComplementaryLemmas.DaggerDuals Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalCategoryWithDuals

/-- The adjoint of the identification of equal objects is their identification. -/
theorem dagger_eqToHom {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (D : MonoidalCategoryWithDuals C) {X Y : C} (h : X = Y) :
    D.dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact D.daggerCategory.dagger_id X

/-- A pivotal functor from a strict monoidal category with duals that respects adjoints, and whose
comparison isomorphisms are unitary, pairs the images of an object and its dual unitarily. -/
theorem isUnitaryFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [IsStrictMonoidal C]
    (D : MonoidalCategoryWithDuals C) {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
    [DaggerCategory E] [LeftRigidCategory E] [PivotalCategory E] [IsDaggerPivotal E] {F : C ⥤ E}
    [F.Monoidal] [F.IsUnitaryMonoidal]
    (hF : ∀ {X Y : C} (f : X ⟶ Y), F.map (D.dagger f) = (F.map f)†)
    (h : letI := D.leftRigidCategory; letI := D.pivotalCategory; F.IsPivotal) :
    D.IsUnitaryFunctor F where
  map_dagger := hF
  isUnitary_pairing X := by
    let _ := D.daggerCategory
    let _ := D.leftRigidCategory
    let _ := D.pivotalCategory
    have := D.isDaggerPivotal
    have hm := (F.isPivotal_iff_isUnitary hF).1 h X
    let _ := F.mapExactPairing (ᘁX : C) X
    have h₁ : AreMates (Y₁ := F.obj X) (Y₂ := F.obj X) (F.mapLeftDualIso X).hom (𝟙 (F.obj X)) :=
      areMates_leftDualIso_hom (F.mapExactPairing (ᘁX : C) X) HasLeftDual.exact
    have h₂ := areMates_dagger h₁
    have h₃ := F.dagger_mapExactPairing hF (HasLeftDual.exact (Y := X))
    have h₄ : @ExactPairing.dagger C _ _ _ _ (ᘁX : C) X HasLeftDual.exact = D.pairing X :=
      ExactPairing.dagger_dagger _
    rw [h₄] at h₃
    rw [DaggerCategory.dagger_id, CategoryTheory.IsUnitary.dagger_hom hm] at h₂
    exact h₃ ▸ (isUnitary_iff
      (@AreMates.inv _ _ _ _ _ _ _ (_) (_) (Iso.refl _) (F.mapLeftDualIso X).symm h₂)).2 hm

namespace Hom

variable {C C' : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C]
  [Category.{u} C'] [MonoidalCategory C'] [IsStrictMonoidal C'] {D : MonoidalCategoryWithDuals C}
  {D' : MonoidalCategoryWithDuals C'} (F : MonoidalCategoryWithDuals.Hom D D')

/-- The identity of a strict monoidal category with duals. -/
protected def id (D : MonoidalCategoryWithDuals C) : Hom D D where
  toFunctor := 𝟭 C
  map_star _ := rfl
  map_dagger _ := rfl
  obj_one := rfl
  obj_tensor _ _ := rfl
  map_tensor _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_unit _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_counit _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The composite of two maps of strict monoidal categories with duals. -/
def comp {C'' : Type u} [Category.{u} C''] [MonoidalCategory C''] [IsStrictMonoidal C'']
    {D'' : MonoidalCategoryWithDuals C''} (G : Hom D' D'') : Hom D D'' where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_star X := (congrArg G.obj (F.map_star X)).trans (G.map_star _)
  map_dagger f := (congrArg (G.map ·) (F.map_dagger f)).trans (G.map_dagger _)
  obj_one := (congrArg G.obj F.obj_one).trans G.obj_one
  obj_tensor X Y := (congrArg G.obj (F.obj_tensor X Y)).trans (G.obj_tensor _ _)
  map_tensor f g := by simp [F.map_tensor, G.map_tensor, eqToHom_map]
  map_unit X := by simp [F.map_unit, G.map_unit, eqToHom_map]
  map_counit X := by simp [F.map_counit, G.map_counit, eqToHom_map]

/-- A map of strict monoidal categories with duals is a monoidal functor. -/
@[instance_reducible]
def monoidal : F.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso F.obj_one.symm
      μIso X Y := eqToIso (F.obj_tensor X Y).symm
      μIso_hom_natural_left f X' := by
        have h := F.map_tensor f (𝟙 X')
        rw [tensorHom_id, Functor.map_id, tensorHom_id] at h
        simp [h]
      μIso_hom_natural_right X' f := by
        have h := F.map_tensor (𝟙 X') f
        rw [id_tensorHom, Functor.map_id, id_tensorHom] at h
        simp [h]
      associativity X Y Z := by
        simp [IsStrictMonoidal.associator_eq, eqToHom_map, eqToHom_whiskerRight,
          whiskerLeft_eqToHom]
      left_unitality X := by
        simp [IsStrictMonoidal.unitor_unit_tensor_eq, eqToHom_map, eqToHom_whiskerRight]
      right_unitality X := by
        simp [IsStrictMonoidal.unitor_tensor_unit_eq, eqToHom_map, whiskerLeft_eqToHom] }

/-- The comparison isomorphisms are identifications of equal objects, so they are unitary. -/
theorem isUnitaryMonoidal :
    letI := D'.daggerCategory
    letI := F.monoidal
    F.toFunctor.IsUnitaryMonoidal :=
  letI := D'.daggerCategory
  letI := F.monoidal
  ⟨.eqToHom F.obj_one.symm, fun X Y => .eqToHom (F.obj_tensor X Y).symm⟩

/-- The comparison of the dual of an object with the dual of its image is the identification of
equal objects. -/
theorem mapLeftDualIso_hom (X : C) :
    letI := D.leftRigidCategory
    letI := D'.leftRigidCategory
    letI := F.monoidal
    (F.toFunctor.mapLeftDualIso X).hom = eqToHom (F.map_star X) := by
  let _ := D.leftRigidCategory
  let _ := D'.leftRigidCategory
  let _ := F.monoidal
  let _ := F.toFunctor.mapExactPairing (ᘁX : C) X
  have h : AreMates (X₁ := F.obj (ᘁX : C)) (Y₁ := F.obj X) (X₂ := (ᘁ(F.obj X) : C'))
      (Y₂ := F.obj X) (eqToHom (F.map_star X)) (𝟙 _) := by
    have h := congrArg D'.dagger (F.map_unit X)
    rw [D'.dagger_comp, D'.dagger_comp, D'.dagger_eqToHom, D'.dagger_eqToHom, ← F.map_dagger] at h
    change F.obj X ◁ eqToHom (F.map_star X) ≫ D'.dagger (D'.unit (F.obj X)) =
      𝟙 (F.obj X) ▷ F.obj (D.star X) ≫ eqToHom (F.obj_tensor X (D.star X)).symm ≫
        F.map (D.dagger (D.unit X)) ≫ eqToHom F.obj_one
    rw [h]
    simp [whiskerLeft_eqToHom]
  exact (areMates_leftDualIso_hom (F.toFunctor.mapExactPairing (ᘁX : C) X)
    HasLeftDual.exact).ext h rfl

/-- A map of strict monoidal categories with duals is a pivotal functor. -/
theorem isPivotal :
    letI := D.leftRigidCategory
    letI := D'.leftRigidCategory
    letI := D.pivotalCategory
    letI := D'.pivotalCategory
    letI := F.monoidal
    F.toFunctor.IsPivotal := by
  let _ := D.daggerCategory
  let _ := D'.daggerCategory
  let _ := D.leftRigidCategory
  let _ := D'.leftRigidCategory
  let _ := D.pivotalCategory
  let _ := D'.pivotalCategory
  let _ := F.monoidal
  have := D.isDaggerPivotal
  have := D'.isDaggerPivotal
  have := F.isUnitaryMonoidal
  refine (F.toFunctor.isPivotal_iff_isUnitary F.map_dagger).2 fun X => ?_
  rw [F.mapLeftDualIso_hom]
  exact .eqToHom (F.map_star X)

end Hom

namespace BraidedHom

variable {C C' : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C]
  [BraidedCategory C] [Category.{u} C'] [MonoidalCategory C'] [IsStrictMonoidal C']
  [BraidedCategory C'] {D : MonoidalCategoryWithDuals C} {D' : MonoidalCategoryWithDuals C'}

/-- The identity of a strict braided monoidal category with duals. -/
protected def id (D : MonoidalCategoryWithDuals C) : BraidedHom D D where
  toMonoidalHom := .id D
  map_braiding _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The composite of two maps of strict braided monoidal categories with duals. -/
def comp (F : BraidedHom D D') {C'' : Type u} [Category.{u} C''] [MonoidalCategory C'']
    [IsStrictMonoidal C''] [BraidedCategory C''] {D'' : MonoidalCategoryWithDuals C''}
    (G : BraidedHom D' D'') : BraidedHom D D'' where
  toMonoidalHom := F.toMonoidalHom.comp G.toMonoidalHom
  map_braiding X Y := by simp [Hom.comp, F.map_braiding, G.map_braiding, eqToHom_map]

/-- The functor is braided. -/
theorem μ_map_braiding (F : BraidedHom D D') (X Y : C) :
    letI := F.monoidal
    μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X := by
  change eqToHom (F.obj_tensor X Y).symm ≫ _ = _ ≫ eqToHom (F.obj_tensor Y X).symm
  simp [F.map_braiding]

end BraidedHom

end CategoryTheory.MonoidalCategoryWithDuals
