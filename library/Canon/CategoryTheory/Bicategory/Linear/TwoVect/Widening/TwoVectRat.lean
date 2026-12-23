import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace TwoVectOverRat

open CategoryTheory Limits MonoidalCategory Bicategory

/-- The object `Vect_ℚ` of `2Vect_ℚ` over the field `ℚ` carries a 1-cell `V ↦ ℚ² ⊗ V`, and `ℚ`
is not algebraically closed: `X² = -1` has no rational root. This example therefore lies outside
the source's standing assumption of an algebraically closed base field.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7, pdf p. 10; §1.6 Conventions, pdf p. 6.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
theorem twoVect_rat_tensorLeft_not_isAlgClosed :
    (∃ F : (⟨({ carrier := ModuleCat.{0} ℚ, isCauchyComplete := {} } :
          CauchyCompleteLinCat.{0, 0, 1} ℚ)⟩ : TwoVect.{0, 0, 1} ℚ) ⟶
        ⟨{ carrier := ModuleCat.{0} ℚ, isCauchyComplete := {} }⟩,
      F.1.hom.toFunctor = tensorLeft (ModuleCat.of ℚ (Fin 2 → ℚ))) ∧
      ¬ IsAlgClosed ℚ := by
  refine ⟨⟨⟨InducedBicategory.mkHom (tensorLeft (ModuleCat.of ℚ (Fin 2 → ℚ))).toCatHom,
    ⟨inferInstanceAs (tensorLeft (ModuleCat.of ℚ (Fin 2 → ℚ))).Additive,
      inferInstanceAs ((tensorLeft (ModuleCat.of ℚ (Fin 2 → ℚ))).Linear ℚ)⟩⟩, rfl⟩, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) (n := 2) two_pos
  nlinarith [sq_nonneg z]

/-- An instance of the printed case: over the algebraically closed field `ℂ`, the object `Vect_ℂ`
of `2Vect_ℂ` carries the 1-cell `V ↦ ℂ² ⊗ V`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7, pdf p. 10; §1.6 Conventions, pdf p. 6.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
theorem twoVect_complex_tensorLeft_isAlgClosed :
    (∃ F : (⟨({ carrier := ModuleCat.{0} ℂ, isCauchyComplete := {} } :
          CauchyCompleteLinCat.{0, 0, 1} ℂ)⟩ : TwoVect.{0, 0, 1} ℂ) ⟶
        ⟨{ carrier := ModuleCat.{0} ℂ, isCauchyComplete := {} }⟩,
      F.1.hom.toFunctor = tensorLeft (ModuleCat.of ℂ (Fin 2 → ℂ))) ∧
      IsAlgClosed ℂ :=
  ⟨⟨⟨InducedBicategory.mkHom (tensorLeft (ModuleCat.of ℂ (Fin 2 → ℂ))).toCatHom,
    ⟨inferInstanceAs (tensorLeft (ModuleCat.of ℂ (Fin 2 → ℂ))).Additive,
      inferInstanceAs ((tensorLeft (ModuleCat.of ℂ (Fin 2 → ℂ))).Linear ℂ)⟩⟩, rfl⟩,
    Complex.isAlgClosed⟩

end TwoVectOverRat
