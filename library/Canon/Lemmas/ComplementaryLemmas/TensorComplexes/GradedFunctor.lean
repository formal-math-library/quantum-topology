import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.GradedBraiding
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Monoidal functors on graded objects

A lax monoidal functor `F` is lax monoidal on graded objects: `F X ⊗ F Y ⟶ F (X ⊗ Y)` is given on
the summands by the structure maps of `F`.
-/

open CategoryTheory Limits MonoidalCategory GradedObject GradedObject.Monoidal
open Functor.LaxMonoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {I : Type*} [AddMonoid I]
  [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject I D, GradedObject.HasTensor X Y]

/-- A functor applied to a graded object, degree by degree. -/
abbrev onGraded (F : C ⥤ D) (X : GradedObject I C) : GradedObject I D := fun i => F.obj (X i)

variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The structure map `F X ⊗ F Y ⟶ F (X ⊗ Y)` for graded objects. -/
def gradedMu (X Y : GradedObject I C) :
    GradedObject.Monoidal.tensorObj (onGraded F X) (onGraded F Y) ⟶
      onGraded F (GradedObject.Monoidal.tensorObj X Y) :=
  fun n => tensorObjDesc fun p q h => μ F (X p) (Y q) ≫ F.map (ιTensorObj X Y p q n h)

/-- The structure map of graded objects on a summand. -/
@[reassoc (attr := simp)]
lemma ι_gradedMu (X Y : GradedObject I C) (p q n : I) (h : p + q = n) :
    ιTensorObj (onGraded F X) (onGraded F Y) p q n h ≫ gradedMu F X Y n =
      μ F (X p) (Y q) ≫ F.map (ιTensorObj X Y p q n h) :=
  ι_tensorObjDesc _ _ _ _

/-- The structure maps of graded objects are natural in the first object. -/
lemma gradedMu_natural_left {X Y : GradedObject I C} (f : X ⟶ Y) (Z : GradedObject I C) (n : I) :
    GradedObject.Monoidal.whiskerRight (fun i => F.map (f i) : onGraded F X ⟶ onGraded F Y)
        (onGraded F Z) n ≫ gradedMu F Y Z n =
      gradedMu F X Z n ≫ F.map (GradedObject.Monoidal.whiskerRight f Z n) := by
  apply tensorObj_ext
  intro p q h
  rw [ι_tensorHom_assoc, ι_gradedMu_assoc, ι_gradedMu, ← Functor.map_comp, ι_tensorHom]
  simp

/-- The structure maps of graded objects are natural in the second object. -/
lemma gradedMu_natural_right (X : GradedObject I C) {Y Z : GradedObject I C} (f : Y ⟶ Z) (n : I) :
    GradedObject.Monoidal.whiskerLeft (onGraded F X)
        (fun i => F.map (f i) : onGraded F Y ⟶ onGraded F Z) n ≫ gradedMu F X Z n =
      gradedMu F X Y n ≫ F.map (GradedObject.Monoidal.whiskerLeft X f n) := by
  apply tensorObj_ext
  intro p q h
  rw [ι_tensorHom_assoc, ι_gradedMu_assoc, ι_gradedMu, ← Functor.map_comp, ι_tensorHom]
  simp

section Associativity

variable [∀ X Y Z : GradedObject I C, HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject I C, HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject I D, HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject I D, HasGoodTensorTensor₂₃ X Y Z]

/-- The structure maps of graded objects are associative. -/
lemma gradedMu_associativity (X Y Z : GradedObject I C) (n : I) :
    GradedObject.Monoidal.whiskerRight (gradedMu F X Y) (onGraded F Z) n ≫
        gradedMu F (GradedObject.Monoidal.tensorObj X Y) Z n ≫
          F.map ((GradedObject.Monoidal.associator X Y Z).hom n) =
      (GradedObject.Monoidal.associator (onGraded F X) (onGraded F Y) (onGraded F Z)).hom n ≫
        GradedObject.Monoidal.whiskerLeft (onGraded F X) (gradedMu F Y Z) n ≫
          gradedMu F X (GradedObject.Monoidal.tensorObj Y Z) n := by
  ext i₁ i₂ i₃ h
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq _ _ _ i₁ i₂ i₃ n h _ rfl,
    ιTensorObj₃'_eq _ _ _ i₁ i₂ i₃ n h _ rfl, Category.assoc, Category.assoc,
    ι_tensorHom_assoc, ι_tensorHom_assoc]
  simp only [categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, ι_gradedMu_assoc, ι_gradedMu,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.map_comp]
  rw [← ιTensorObj₃'_eq_assoc X Y Z i₁ i₂ i₃ n h _ rfl, ιTensorObj₃'_associator_hom,
    ← ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl, Functor.map_comp, associativity_assoc]

end Associativity

/-- An additive braided functor respects the Koszul braidings. -/
lemma gradedMu_braiding {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D]
    [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
    [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y] (F : C ⥤ D) [F.LaxBraided] [F.Additive]
    (X Y : GradedObject ℤ C) (n : ℤ) :
    gradedMu F X Y n ≫ F.map ((gradedBraiding X Y).hom n) =
      (gradedBraiding (onGraded F X) (onGraded F Y)).hom n ≫ gradedMu F Y X n := by
  apply tensorObj_ext
  intro p q h
  rw [ι_gradedMu_assoc, ι_gradedBraiding_hom_assoc, ← Functor.map_comp, ι_gradedBraiding_hom,
    Functor.map_units_smul, Linear.comp_units_smul, Linear.units_smul_comp, Functor.map_comp,
    Category.assoc, ι_gradedMu, Functor.LaxBraided.braided_assoc]

end ComplementaryLemmas.TensorComplexes
