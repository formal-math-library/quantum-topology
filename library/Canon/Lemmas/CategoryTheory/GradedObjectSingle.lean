import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Evaluation of graded objects and objects concentrated in one degree

Over a category with a zero object, the graded object concentrated in one degree is both left and
right adjoint to evaluation at that degree.

## Main results

* `CategoryTheory.GradedObject.nonempty_single_adj_eval`
* `CategoryTheory.GradedObject.nonempty_eval_adj_single`
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.GradedObject

variable {J : Type w} {C : Type u} [Category.{v} C] [HasInitial C] [DecidableEq J]

/-- The object concentrated in a degree is left adjoint to evaluation at that degree. -/
theorem nonempty_single_adj_eval (j : J) : Nonempty (single (C := C) j ⊣ eval j) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun V Y =>
        { toFun := fun f => (singleObjApplyIso j V).inv ≫ f j
          invFun := fun g i => if h : i = j then
              (singleObjApplyIsoOfEq j V i h).hom ≫ g ≫ eqToHom (congrArg Y h).symm
            else (isInitialSingleObjApply j V i h).to _
          left_inv := fun f => funext fun i => by
            by_cases h : i = j
            · subst h
              beta_reduce
              rw [dif_pos rfl]
              exact (congrArg ((singleObjApplyIso i V).hom ≫ ·) (Category.comp_id _)).trans
                (Iso.hom_inv_id_assoc _ _)
            · exact (isInitialSingleObjApply j V i h).hom_ext _ _
          right_inv := fun g => by
            beta_reduce
            rw [dif_pos rfl]
            exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _) }
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro V V' Y f g
    funext i
    by_cases h : i = j
    · subst h
      show dite _ _ _ = (single i).map f i ≫ dite _ _ _
      rw [dif_pos rfl, dif_pos rfl]
      exact (congrArg ((singleObjApplyIso i V).hom ≫ ·) (Category.assoc f g _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (g ≫ _))
          (single_map_singleObjApplyIso_hom i f).symm).trans (Category.assoc _ _ _)))
    · exact (isInitialSingleObjApply j V i h).hom_ext _ _
  · intro V Y Y' f g
    exact (Category.assoc _ _ _).symm

/-- Over a category with a zero object, the object concentrated in a degree is right adjoint to
evaluation at that degree. -/
theorem nonempty_eval_adj_single [HasZeroObject C] [HasZeroMorphisms C] (j : J) :
    Nonempty (eval j ⊣ single (C := C) j) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun Y V =>
        { toFun := fun g i => if h : i = j then
              eqToHom (congrArg Y h) ≫ g ≫ (singleObjApplyIsoOfEq j V i h).inv
            else 0
          invFun := fun f => f j ≫ (singleObjApplyIso j V).hom
          left_inv := fun g => by
            beta_reduce
            rw [dif_pos rfl]
            exact (congrArg (· ≫ (singleObjApplyIso j V).hom) (Category.id_comp _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (g ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id g)))
          right_inv := fun f => funext fun i => by
            by_cases h : i = j
            · subst h
              beta_reduce
              rw [dif_pos rfl]
              exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans
                ((congrArg (f i ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))
            · exact (isInitialSingleObjApply j V i h).isZero.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro Y Y' V f g
    exact Category.assoc _ _ _
  · intro Y V V' g f
    funext i
    by_cases h : i = j
    · subst h
      show dite _ _ _ = dite _ _ _ ≫ (single i).map f i
      rw [dif_pos rfl, dif_pos rfl]
      exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (singleObjApplyIso_inv_single_map i f).symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (single i).map f i) (Category.id_comp _).symm))))
    · exact (isInitialSingleObjApply j V' i h).isZero.eq_of_tgt _ _

end CategoryTheory.GradedObject
