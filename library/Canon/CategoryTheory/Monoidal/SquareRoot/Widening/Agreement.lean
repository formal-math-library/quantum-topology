import Canon.CategoryTheory.Monoidal.SquareRoot
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe v u

namespace CategoryTheory

namespace MonoidalCategory

namespace SquareRoot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Module `Canon.CategoryTheory.Monoidal.SquareRoot`: the root of `SquareRoot.unit` is the unit
object `𝟙_ C`, in any monoidal category `C`.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_root : (unit : SquareRoot (𝟙_ C)).root = 𝟙_ C := rfl

/-- Module `Canon.CategoryTheory.Monoidal.SquareRoot`: the isomorphism
`𝟙_ C ⊗ 𝟙_ C ≅ 𝟙_ C` of `SquareRoot.unit` is the left unitor `λ_ (𝟙_ C)`, in any monoidal
category `C`.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_iso : (unit : SquareRoot (𝟙_ C)).iso = λ_ (𝟙_ C) := rfl

/-- Module `Canon.CategoryTheory.Monoidal.SquareRoot`: the isomorphism of `SquareRoot.unit` is
also the right unitor `ρ_ (𝟙_ C)`, since `λ_ (𝟙_ C) = ρ_ (𝟙_ C)` (Mathlib's `unitors_equal`):
the unitor involves no choice of side.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_iso_eq_rightUnitor : (unit : SquareRoot (𝟙_ C)).iso = ρ_ (𝟙_ C) :=
  Iso.ext unitors_equal

/-- Module `Canon.CategoryTheory.Monoidal.SquareRoot`: `SquareRoot.unit` is the square root of
`𝟙_ C` whose root is `𝟙_ C` and whose isomorphism is the left unitor `λ_ (𝟙_ C)`, in any monoidal
category `C`.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_eq_mk_leftUnitor :
    (unit : SquareRoot (𝟙_ C)) = { root := 𝟙_ C, iso := λ_ (𝟙_ C) } := rfl

/-- Module `Canon.CategoryTheory.Monoidal.SquareRoot`: `SquareRoot.unit` is the square root of
`𝟙_ C` whose root is `𝟙_ C` and whose isomorphism is the right unitor `ρ_ (𝟙_ C)`, in any
monoidal category `C`.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_eq_mk_rightUnitor :
    (unit : SquareRoot (𝟙_ C)) = { root := 𝟙_ C, iso := ρ_ (𝟙_ C) } := by
  rw [unit_eq_mk_leftUnitor, Iso.ext (unitors_equal (C := C))]

end SquareRoot

end MonoidalCategory

end CategoryTheory
