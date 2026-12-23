import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Indecomposable objects of an additive category

An object is indecomposable when it is not zero and is not a direct sum of two non-zero objects.
Direct sums are given by inclusions and projections, so no chosen biproducts are needed.
-/

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `X` is a direct sum of `Y` and `Z`: there are inclusions `vY : Y ⟶ X`, `vZ : Z ⟶ X` and
projections `pY : X ⟶ Y`, `pZ : X ⟶ Z` with `pY ≫ vY + pZ ≫ vZ = 𝟙 X`, `vY ≫ pY = 𝟙 Y`,
`vZ ≫ pZ = 𝟙 Z`, `vZ ≫ pY = 0` and `vY ≫ pZ = 0`. -/
def IsBinaryDirectSum (X Y Z : C) : Prop :=
  ∃ (vY : Y ⟶ X) (vZ : Z ⟶ X) (pY : X ⟶ Y) (pZ : X ⟶ Z),
    pY ≫ vY + pZ ≫ vZ = 𝟙 X ∧ vY ≫ pY = 𝟙 Y ∧ vZ ≫ pZ = 𝟙 Z ∧ vZ ≫ pY = 0 ∧ vY ≫ pZ = 0

/-- An object `X` of a preadditive category is indecomposable when it is not zero, that is
`𝟙 X ≠ 0`, and there are no two non-zero objects `Y`, `Z` of which `X` is a direct sum
(`IsBinaryDirectSum`). The source's additive category also has a zero object and all binary direct
sums; neither is used here, and `Sanity.lean` shows that with biproducts this is Mathlib's
`CategoryTheory.Indecomposable`.
See more: muger-subfactors-categories-i p.6
See more: egno-tensor-categories p.22 -/
def IsIndecomposableObject (X : C) : Prop :=
  𝟙 X ≠ 0 ∧ ¬ ∃ Y Z : C, 𝟙 Y ≠ 0 ∧ 𝟙 Z ≠ 0 ∧ IsBinaryDirectSum X Y Z

end CategoryTheory
