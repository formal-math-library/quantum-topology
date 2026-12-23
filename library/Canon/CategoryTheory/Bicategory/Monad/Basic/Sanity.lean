import Canon.CategoryTheory.Bicategory.Monad.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monad.Basic

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Bicategory.Monad.Sanity

/-- Agreement: every monad `T` on a category `C` is a monad acting on `C` in the bicategory `Cat`,
with underlying 1-morphism `T`, unit `η` and multiplication `μ`. -/
theorem exists_bicategoryMonad_of_monad (C : Cat.{v₁, u₁}) (T : CategoryTheory.Monad C) :
    ∃ M : Bicategory.Monad (B := Cat.{v₁, u₁}) (a := C) (Cat.Hom.ofFunctor (T : C ⥤ C)),
      HEq (MonObj.one (self := M)).toNatTrans T.η ∧
      HEq (MonObj.mul (self := M)).toNatTrans T.μ := by
  let X : C ⟶ C := Cat.Hom.ofFunctor (T : C ⥤ C)
  let M : MonObj X :=
    { one := Cat.Hom₂.ofNatTrans T.η
      mul := Cat.Hom₂.ofNatTrans T.μ
      one_mul := by
        ext c
        simp only [tensorUnit_def, tensorObj_def, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
          Functor.comp_obj, Functor.id_obj, whiskerRight_def, Cat.Hom.toNatTrans_comp,
          Cat.whiskerRight_toNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
          leftUnitor_def, Cat.leftUnitor_hom_toNatTrans, Functor.leftUnitor_hom_app]
        exact T.right_unit c
      mul_one := by
        ext c
        simp only [tensorUnit_def, tensorObj_def, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
          Functor.comp_obj, Functor.id_obj, whiskerLeft_def, Cat.Hom.toNatTrans_comp,
          Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, Functor.whiskerLeft_app,
          rightUnitor_def, Cat.rightUnitor_hom_toNatTrans, Functor.rightUnitor_hom_app]
        exact T.left_unit c
      mul_assoc := by
        ext c
        simp only [tensorObj_def, Cat.Hom.comp_toFunctor, Functor.comp_obj, whiskerRight_def,
          Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, NatTrans.comp_app,
          Functor.whiskerRight_app, associator_def, whiskerLeft_def,
          Cat.associator_hom_toNatTrans, Cat.whiskerLeft_toNatTrans, Functor.associator_hom_app,
          Functor.whiskerLeft_app, Category.id_comp]
        exact T.assoc c }
  exact ⟨M, HEq.rfl, HEq.rfl⟩

/-- Agreement (converse): a monad acting on a category `C` in `Cat` is a monad on `C` with the same
underlying functor, unit and multiplication. -/
theorem exists_monad_of_bicategoryMonad (C : Cat.{v₁, u₁}) (t : C ⟶ C) [Bicategory.Monad t] :
    ∃ T : CategoryTheory.Monad C, (T : C ⥤ C) = t.toFunctor ∧
      HEq T.η (MonObj.one (X := t)).toNatTrans ∧
      HEq T.μ (MonObj.mul (X := t)).toNatTrans := by
  have h1 := MonObj.one_mul t
  have h2 := MonObj.mul_one t
  have h3 := MonObj.mul_assoc t
  refine ⟨{ toFunctor := t.toFunctor
            η := (MonObj.one (X := t)).toNatTrans
            μ := (MonObj.mul (X := t)).toNatTrans
            assoc := fun X => ?_
            left_unit := fun X => ?_
            right_unit := fun X => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  · simpa only [Functor.comp_obj, tensorObj_def, Cat.Hom.comp_toFunctor, whiskerRight_def,
      Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, NatTrans.comp_app,
      Functor.whiskerRight_app, associator_def, whiskerLeft_def, Cat.associator_hom_toNatTrans,
      Cat.whiskerLeft_toNatTrans, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Category.id_comp] using congrArg (fun s => s.toNatTrans.app X) h3
  · simpa only [Functor.id_obj, tensorUnit_def, tensorObj_def, Cat.Hom.comp_toFunctor,
      Cat.Hom.id_toFunctor, Functor.comp_obj, whiskerLeft_def, Cat.Hom.toNatTrans_comp,
      Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, Functor.whiskerLeft_app, rightUnitor_def,
      Cat.rightUnitor_hom_toNatTrans, Functor.rightUnitor_hom_app] using
      congrArg (fun s => s.toNatTrans.app X) h2
  · simpa only [Functor.id_obj, tensorUnit_def, tensorObj_def, Cat.Hom.comp_toFunctor,
      Cat.Hom.id_toFunctor, Functor.comp_obj, whiskerRight_def, Cat.Hom.toNatTrans_comp,
      Cat.whiskerRight_toNatTrans, NatTrans.comp_app, Functor.whiskerRight_app, leftUnitor_def,
      Cat.leftUnitor_hom_toNatTrans, Functor.leftUnitor_hom_app] using
      congrArg (fun s => s.toNatTrans.app X) h1

/-- Degenerate case: the identity 1-morphism `𝟙 a` is a monad acting on `a`, with unit the
identity 2-cell and multiplication the unitor `𝟙 a ≫ 𝟙 a ≅ 𝟙 a`. -/
theorem exists_monad_id {B : Type u} [Bicategory.{w, v} B] (a : B) :
    ∃ M : Bicategory.Monad (𝟙 a),
      MonObj.one (self := M) = 𝟙 (𝟙 a) ∧
        MonObj.mul (self := M) = (Bicategory.leftUnitor (𝟙 a)).hom :=
  ⟨(MonObj.instTensorUnit : MonObj (𝟙_ (a ⟶ a))), rfl, rfl⟩

end CategoryTheory.Bicategory.Monad.Sanity
