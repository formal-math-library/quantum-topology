import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The reverse of a braided monoidal category

The same monoidal category with the braiding `c̄_{X,Y} = (c_{Y,X})⁻¹`.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- The reverse `C^rev` of a braided monoidal category `C`: the braided structure on the same
monoidal category whose braiding `X ⊗ Y ≅ Y ⊗ X` is the inverse of the braiding
`Y ⊗ X ≅ X ⊗ Y` of `C`. The hexagon identities follow from those of `C`.
See more: egno-tensor-categories p.212
See more: egno-tensor-categories p.213
See more: brochier-jordan-snyder-dualizability p.27 -/
abbrev reverseBraidedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : BraidedCategory C where
  braiding X Y := (β_ Y X).symm
  braiding_naturality_right X {_ _} f := by simp
  braiding_naturality_left {_ _} f Z := by simp

end CategoryTheory
