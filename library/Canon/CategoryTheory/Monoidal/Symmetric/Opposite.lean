import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

namespace CategoryTheory

open MonoidalCategory Opposite

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The opposite `Cᵒᵖ` of a symmetric monoidal category is symmetric. The braided part is
Mathlib's braided structure of the opposite category, `β_{X,Y} = (β_{unop Y, unop X})ᵒᵖ`; this
instance adds the symmetry law and no data. An instance filling a gap of Mathlib; no source
sentence is quoted. -/
instance SymmetricCategory.opposite : SymmetricCategory Cᵒᵖ where
  toBraidedCategory := inferInstance
  symmetry X Y := Quiver.Hom.unop_inj (by simp)

end CategoryTheory
