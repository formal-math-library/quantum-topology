import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The multiplication opposite of a monoidal category

A monoidal category `C` has a second monoidal structure with the two factors of every tensor
product exchanged. The category with this structure is the multiplication opposite of `C`.

## Main definition

* `CategoryTheory.MonoidalCategory.mulOpposite C`: the multiplication opposite structure on `C`.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The multiplication opposite `C^mop` of a monoidal category `C`, given as a second monoidal
structure on the category `C` itself. The tensor product of `x` and `y` is `y ⊗ x`, for objects
and for morphisms, and the unit object is the unit object of `C`. The associator, which goes from
`z ⊗ (y ⊗ x)` to `(z ⊗ y) ⊗ x`, is the inverse of the associator of `C` at `z`, `y`, `x`. The left
unitor `x ⊗ 𝟙_ C ≅ x` is the right unitor of `C`, and the right unitor `𝟙_ C ⊗ x ≅ x` is the left
unitor of `C`.

See more: brochier-jordan-snyder-dualizability p.25
Convention: the structure lives on `C` itself and is not an instance, so that a category and its
multiplication opposite can be used side by side; Mathlib's `MonoidalOpposite` puts the same
structure on a copy of `C`. Any monoidal category is allowed, where the source asks for a
presentable one with a cocontinuous tensor product. -/
abbrev mulOpposite : MonoidalCategory C where
  tensorObj x y := y ⊗ x
  whiskerLeft x _ _ f := f ▷ x
  whiskerRight f x := x ◁ f
  tensorHom f g := g ⊗ₘ f
  tensorUnit := 𝟙_ C
  associator x y z := (α_ z y x).symm
  leftUnitor x := ρ_ x
  rightUnitor x := λ_ x
  tensorHom_def f g := tensorHom_def' g f
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := tensorHom_comp_tensorHom f₂ f₁ g₂ g₁
  associator_naturality f₁ f₂ f₃ := by simp
  leftUnitor_naturality f := by simp
  rightUnitor_naturality f := by simp
  pentagon w x y z := by simp
  triangle x y := by simp

end CategoryTheory.MonoidalCategory
