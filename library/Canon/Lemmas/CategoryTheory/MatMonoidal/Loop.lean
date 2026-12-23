/-
The value of a closed loop in the additive envelope.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist

/-!
# Closed loops in the additive envelope

The loop of a family, made of its coevaluation, an automorphism of the identity, the braiding and
its evaluation, is the sum of the loops of the members: dimensions add over direct sums.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- **The loop of a family is the sum of the loops of its members.** -/
theorem loop_apply (θ : 𝟭 C ≅ 𝟭 C) (M : Mat_ C) :
    (η_ M (Mᘁ) ≫ tensorHom ((twist θ).hom.app M) (𝟙 (Mᘁ : Mat_ C)) ≫ (braiding M (dual M)).hom ≫
        ε_ M (Mᘁ) : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) PUnit.unit PUnit.unit =
      ∑ i : M.ι, η_ (M.X i) (M.X i)ᘁ ≫ θ.hom.app (M.X i) ▷ ((M.X i)ᘁ : C) ≫
        (β_ (M.X i) ((M.X i)ᘁ : C)).hom ≫ ε_ (M.X i) (M.X i)ᘁ := by
  rw [coevaluation_eq_sum, Preadditive.sum_comp, finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mono_comp_apply]
  refine congrArg (η_ (M.X i) (M.X i)ᘁ ≫ ·) ?_
  rw [twist_hom_app, show 𝟙 (Mᘁ : Mat_ C) = 𝟙 (dual M) from rfl, id_eq_mono, tensorHom_mono,
    braiding_hom_def, ← Category.assoc, mono_comp_mono, mono_comp_apply]
  refine (congrArg (_ ≫ ·) (evaluation_apply_self M i)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)

end CategoryTheory.Mat_
