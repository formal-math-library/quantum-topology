import Canon.CategoryTheory.Preadditive.GroupCompletion
import Canon.CategoryTheory.Preadditive.GroupCompletion.Sanity

namespace HT.Witnesses.CategoryTheory.Preadditive.GroupCompletion

open _root_.CategoryTheory

/-- The inclusion of the invertible elements `ℤ × 0 → ℤ × ℕ` of the abelian monoid `ℤ × ℕ` is a
unit morphism in `AddCommMonCat` (Schwede, Global homotopy theory, Example 2.5.6). -/
theorem isUnitMorphism_addUnitsCoeHom_intProdNat :
    IsUnitMorphism (addUnitsCoeHom (ℤ × ℕ)) :=
  isUnitMorphism_addUnitsCoeHom (ℤ × ℕ)

end HT.Witnesses.CategoryTheory.Preadditive.GroupCompletion
