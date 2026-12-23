/-
The additive envelope of a symmetric monoidal preadditive category is symmetric.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided

/-!
# The symmetry of the additive envelope

Let `C` be a symmetric monoidal preadditive category. The additive envelope `Mat_ C`, with the
tensor product of families and the braiding of `Canon.Lemmas.CategoryTheory.MatMonoidal.Braided`,
is symmetric: the braiding of two families followed by the braiding back is the monomial morphism
of the squares of the braidings of `C`, which are identities.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C]

/-- The additive envelope of a symmetric monoidal preadditive category is symmetric, for the
braiding of `Canon.Lemmas.CategoryTheory.MatMonoidal.Braided`. -/
@[instance_reducible]
noncomputable def symmetricCategory : SymmetricCategory (Mat_ C) where
  symmetry M N := by
    show (braiding M N).hom ≫ (braiding N M).hom = 𝟙 (tensorObj M N)
    simp only [braiding_hom_def, id_eq_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id]
    exact SymmetricCategory.symmetry _ _

end CategoryTheory.Mat_
