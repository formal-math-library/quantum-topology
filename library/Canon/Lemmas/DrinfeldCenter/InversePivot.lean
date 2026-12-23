import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.Lemmas.DrinfeldCenter.Pivotal
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.TensorCat.TwistPivotal

/-!
# The inverse pivot on the Drinfeld centre

Let `C` be a pivotal category with pivot `a`, and let `u`, `u'` be the Drinfeld morphisms of the
centre for its braiding and for the reverse one.  For an object `Z` of the centre the inverse
pivot of the underlying object, read as a morphism from the double dual back to `Z` and moved
along the two Drinfeld morphisms, is an isomorphism `u' ∘ a⁻¹ ∘ u` from `Z` to its double dual.
This family is again natural and compatible with the tensor product: it is the pivotal
structure of the inverse twist for the reverse braiding.
-/

noncomputable section

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The inverse pivot, moved along the Drinfeld morphisms of the braiding and of its reverse, is
natural and compatible with the tensor product. -/
theorem inversePivot_naturality_and_tensor :
    (∀ {X Y : DrinfeldCenter C} (f : X ⟶ Y), f ≫ (drinfeldMorphism Y ≫
        homMk (PivotalCategoryB.pivotalIso ((forget C).obj Y)).inv (pivotalIso_inv_comm Y)) ≫
          @drinfeldMorphism _ _ _ (reverseBraiding _) _ Y =
      ((drinfeldMorphism X ≫
        homMk (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv (pivotalIso_inv_comm X)) ≫
          @drinfeldMorphism _ _ _ (reverseBraiding _) _ X) ≫ rightAdjointMate (rightAdjointMate f)) ∧
    ∀ X Y : DrinfeldCenter C,
      ((drinfeldMorphism (X ⊗ Y) ≫
        homMk (PivotalCategoryB.pivotalIso ((forget C).obj (X ⊗ Y))).inv
          (pivotalIso_inv_comm (X ⊗ Y))) ≫
          @drinfeldMorphism _ _ _ (reverseBraiding _) _ (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
        ((drinfeldMorphism X ≫
          homMk (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv (pivotalIso_inv_comm X)) ≫
            @drinfeldMorphism _ _ _ (reverseBraiding _) _ X) ⊗ₘ
        ((drinfeldMorphism Y ≫
          homMk (PivotalCategoryB.pivotalIso ((forget C).obj Y)).inv (pivotalIso_inv_comm Y)) ≫
            @drinfeldMorphism _ _ _ (reverseBraiding _) _ Y) :=
  let lifted : PivotalCategoryB (DrinfeldCenter C) :=
    { pivotalIso := fun Z =>
        { hom := homMk (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom (pivotalIso_hom_comm Z)
          inv := homMk (PivotalCategoryB.pivotalIso ((forget C).obj Z)).inv (pivotalIso_inv_comm Z)
          hom_inv_id := hom_ext (PivotalCategoryB.pivotalIso ((forget C).obj Z)).hom_inv_id
          inv_hom_id := hom_ext (PivotalCategoryB.pivotalIso ((forget C).obj Z)).inv_hom_id }
      pivotalIso_naturality := fun g => hom_ext (by
        rw [Functor.map_comp, Functor.map_comp, forget_map_rightAdjointMate,
          forget_map_rightAdjointMate]
        exact PivotalCategoryB.pivotalIso_naturality ((forget C).map g))
      pivotalIso_tensor := fun X Y => hom_ext (by
        rw [Functor.map_comp, forget_map_doubleDualTensorHom, forget_map_tensorHom]
        exact PivotalCategoryB.pivotalIso_tensor ((forget C).obj X) ((forget C).obj Y)) }
  let moved := @twistPivotal _ _ _ (reverseBraiding (DrinfeldCenter C)) _
    (@pivotalTwist (DrinfeldCenter C) _ _ _ _ lifted.pivotalIso lifted.pivotalIso_naturality).symm
    (@isTwist_pivotalTwist (DrinfeldCenter C) _ _ _ _ lifted).symm_reverseBraiding
  ⟨fun f => moved.pivotalIso_naturality f, fun X Y => moved.pivotalIso_tensor X Y⟩

end TensorCat.DrinfeldCenter
