/-
The braiding on the additive envelope of a braided monoidal preadditive category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding on the additive envelope

Let `C` be a braided monoidal preadditive category. The additive envelope `Mat_ C`, with the
tensor product of families, is braided: the braiding of the families `(X i)` and `(Y j)` is the
monomial morphism of the exchange of the two indices and of the braidings `X i ⊗ Y j ≅ Y j ⊗ X i`
of `C`.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of two families. -/
noncomputable def braiding (M N : Mat_ C) : tensorObj M N ≅ tensorObj N M :=
  monoIso (M := tensorObj M N) (N := tensorObj N M) (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
    (fun p => (β_ (M.X p.1) (N.X p.2)).hom) (fun p => (β_ (M.X p.2) (N.X p.1)).inv)
    (fun p => ⟨rfl, by simp⟩) (fun p => ⟨rfl, by simp⟩)

theorem braiding_hom_def (M N : Mat_ C) :
    (braiding M N).hom = mono (M := tensorObj M N) (N := tensorObj N M) (fun p => (p.2, p.1))
      fun p => (β_ (M.X p.1) (N.X p.2)).hom := rfl

theorem braiding_inv_def (M N : Mat_ C) :
    (braiding M N).inv = mono (M := tensorObj N M) (N := tensorObj M N) (fun p => (p.2, p.1))
      fun p => (β_ (M.X p.2) (N.X p.1)).inv := rfl

/-- The braiding of families is natural. -/
theorem braiding_naturality_aux {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f g ≫ (braiding M' N').hom = (braiding M N).hom ≫ tensorHom g f := by
  refine hom_ext_of_surjective (N := tensorObj N' M')
    (fun q : M'.ι × N'.ι => ((q.2, q.1) : N'.ι × M'.ι)) (fun q => ⟨(q.2, q.1), rfl⟩)
    fun p q => ?_
  refine (comp_mono_apply (M := tensorObj M' N') (N := tensorObj N' M') _ _
    (Equiv.prodComm M'.ι N'.ι).injective _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply (M := tensorObj M N) (N := tensorObj N M) _ _ _ p _).symm
  exact BraidedCategory.braiding_naturality _ _

variable [MonoidalPreadditive C]

noncomputable instance : BraidedCategory (Mat_ C) where
  braiding := braiding
  braiding_naturality_right M _ _ f := braiding_naturality_aux (𝟙 M) f
  braiding_naturality_left f N := braiding_naturality_aux f (𝟙 N)
  hexagon_forward M N K := by
    simp only [associator_hom_def, braiding_hom_def, whiskerRight_def, whiskerLeft_def, id_eq_mono,
      tensorHom_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    exact BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse M N K := by
    simp only [associator_inv_def, braiding_hom_def, whiskerRight_def, whiskerLeft_def, id_eq_mono,
      tensorHom_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    exact BraidedCategory.hexagon_reverse _ _ _

theorem braiding_def (M N : Mat_ C) : β_ M N = braiding M N := rfl

end CategoryTheory.Mat_
