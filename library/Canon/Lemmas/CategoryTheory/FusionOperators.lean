import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes

/-!
# The fusion operators of a bimonad

The left fusion operator `T(X ⊗ TY) ⟶ TX ⊗ TY` is a morphism from a free module to a tensor product
of free modules, and the only one that extends `η_X ⊗ TY`; the right one extends `TX ⊗ η_Y`. On a
category with duals on one side all of them are invertible exactly when the bimonad has an antipode
on this side.

## Main results

* `CategoryTheory.Monad.eq_leftFusion_iff`, `CategoryTheory.Monad.eq_rightFusion_iff`
* `CategoryTheory.Monad.forall_isIso_leftFusion_iff`,
  `CategoryTheory.Monad.forall_isIso_rightFusion_iff`
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

open Functor.OplaxMonoidal (δ δ_natural_left_assoc δ_natural_right_assoc)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Monad C)
  [T.toFunctor.OplaxMonoidal]

/-- **The left fusion operator is the only module map that extends `η_X ⊗ TY`.** -/
theorem eq_leftFusion_iff [T.IsBimonad] {X Y : C} (f : T.obj (X ⊗ T.obj Y) ⟶ T.obj X ⊗ T.obj Y) :
    f = T.leftFusion X Y ↔
      T.μ.app (X ⊗ T.obj Y) ≫ f = T.map f ≫ δ T.toFunctor _ _ ≫ (T.μ.app X ⊗ₘ T.μ.app Y) ∧
        T.η.app (X ⊗ T.obj Y) ≫ f = T.η.app X ▷ T.obj Y := by
  constructor
  · rintro rfl
    constructor
    · rw [leftFusion, IsBimonad.mul_δ_assoc, T.map_comp, Category.assoc,
        ← δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, T.assoc]
    · rw [leftFusion, IsBimonad.unit_δ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, T.left_unit]
      exact tensorHom_id _ _
  · rintro ⟨hμ, hη⟩
    have h := eq_whisker (T.right_unit (X ⊗ T.obj Y)) f
    rw [Category.id_comp, Category.assoc, hμ, ← T.map_comp_assoc, hη, ← δ_natural_left_assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, T.right_unit, Category.id_comp,
      id_tensorHom] at h
    exact h.symm

/-- **The right fusion operator is the only module map that extends `TX ⊗ η_Y`.** -/
theorem eq_rightFusion_iff [T.IsBimonad] {X Y : C} (f : T.obj (T.obj X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y) :
    f = T.rightFusion X Y ↔
      T.μ.app (T.obj X ⊗ Y) ≫ f = T.map f ≫ δ T.toFunctor _ _ ≫ (T.μ.app X ⊗ₘ T.μ.app Y) ∧
        T.η.app (T.obj X ⊗ Y) ≫ f = T.obj X ◁ T.η.app Y := by
  constructor
  · rintro rfl
    constructor
    · rw [rightFusion, IsBimonad.mul_δ_assoc, T.map_comp, Category.assoc,
        ← δ_natural_left_assoc, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, T.assoc]
      rfl
    · rw [rightFusion, IsBimonad.unit_δ_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.comp_id, T.left_unit]
      exact id_tensorHom _ _
  · rintro ⟨hμ, hη⟩
    have h := eq_whisker (T.right_unit (T.obj X ⊗ Y)) f
    rw [Category.id_comp, Category.assoc, hμ, ← T.map_comp_assoc, hη, ← δ_natural_right_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, T.right_unit, Category.id_comp,
      tensorHom_id] at h
    exact h.symm

/-- On a category with left duals the left fusion operators are invertible exactly when there is a
left antipode. -/
theorem forall_isIso_leftFusion_iff [RightRigidCategory C] :
    (∀ X Y : C, IsIso (T.leftFusion X Y)) ↔ Nonempty T.LeftAntipode :=
  ⟨T.nonempty_leftAntipode, fun ⟨s⟩ => s.isIso_leftFusion⟩

/-- On a category with right duals the right fusion operators are invertible exactly when there is
a right antipode. -/
theorem forall_isIso_rightFusion_iff [LeftRigidCategory C] :
    (∀ X Y : C, IsIso (T.rightFusion X Y)) ↔ Nonempty T.RightAntipode :=
  ⟨T.nonempty_rightAntipode, fun ⟨s⟩ => s.isIso_rightFusion⟩

end CategoryTheory.Monad
