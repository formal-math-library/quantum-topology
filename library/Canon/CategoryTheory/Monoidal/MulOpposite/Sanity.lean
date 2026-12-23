import Canon.CategoryTheory.Monoidal.MulOpposite
import Canon.PrTensor.MultiplicationOpposite
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests for the multiplication opposite of a monoidal category

The tensor product, the unit, the associator and the unitors of the opposite structure; the two
one-sided tensor functors are exchanged; the opposite of the opposite is the given structure;
Mathlib's `MonoidalOpposite` carries the same structure; the multiplication opposite of a tensor
category in the presentable setting, `PrTensor.TensCat.mulOpposite`, has this structure; and, for
the monoidal category of a free monoid, the opposite tensor product is the product in the other
order and differs from the given one.
-/

namespace CategoryTheory.MonoidalCategory.mulOpposite

universe v u

section Structure

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The opposite tensor product of objects is the tensor product in the other order. -/
theorem tensorObj_eq (x y : C) : (mulOpposite C).tensorObj x y = y ⊗ x :=
  rfl

/-- The opposite tensor product of morphisms is the tensor product in the other order. -/
theorem tensorHom_eq {x₁ y₁ x₂ y₂ : C} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    (mulOpposite C).tensorHom f g = g ⊗ₘ f :=
  rfl

/-- The unit object is unchanged. -/
theorem tensorUnit_eq : (mulOpposite C).tensorUnit = 𝟙_ C :=
  rfl

/-- The opposite associator at `x`, `y`, `z` is the inverse of the associator at `z`, `y`, `x`:
a morphism from `z ⊗ (y ⊗ x)` to `(z ⊗ y) ⊗ x`. -/
theorem associator_hom_eq (x y z : C) :
    ((mulOpposite C).associator x y z).hom = (α_ z y x).inv :=
  rfl

/-- The opposite left unitor is the right unitor, and the opposite right unitor is the left
unitor. -/
theorem unitors_eq (x : C) :
    (mulOpposite C).leftUnitor x = ρ_ x ∧ (mulOpposite C).rightUnitor x = λ_ x :=
  ⟨rfl, rfl⟩

/-- Tensoring on the left in the opposite structure is tensoring on the right in the given one,
and conversely. In particular the opposite tensor product preserves colimits in each variable as
soon as the given one does. -/
theorem tensorLeft_eq (x : C) :
    @tensorLeft C _ (mulOpposite C) x = tensorRight x ∧
      @tensorRight C _ (mulOpposite C) x = tensorLeft x :=
  ⟨rfl, rfl⟩

/-- The multiplication opposite of the multiplication opposite is the given structure. -/
theorem mulOpposite_mulOpposite :
    @mulOpposite C _ (mulOpposite C) = (inferInstance : MonoidalCategory C) :=
  rfl

/-- In a braided monoidal category the braiding identifies the opposite tensor product with the
given one. -/
theorem braiding_iso [BraidedCategory C] (x y : C) :
    Nonempty ((mulOpposite C).tensorObj x y ≅ x ⊗ y) :=
  ⟨β_ y x⟩

end Structure

section Mathlib

open MonoidalOpposite

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Mathlib's monoidal opposite `Cᴹᵒᵖ` has this tensor product: the bijection `mop` from `C` to
`Cᴹᵒᵖ` takes the opposite tensor product on `C` to the tensor product of `Cᴹᵒᵖ`. -/
theorem mop_tensorObj (x y : C) :
    mop ((mulOpposite C).tensorObj x y) = mop x ⊗ mop y :=
  rfl

/-- Mathlib's monoidal opposite has this unit, this associator and these unitors. -/
theorem mop_structure (x y z : C) :
    mop (mulOpposite C).tensorUnit = 𝟙_ Cᴹᵒᵖ ∧
      Iso.mop ((mulOpposite C).associator x y z) = α_ (mop x) (mop y) (mop z) ∧
      Iso.mop ((mulOpposite C).leftUnitor x) = λ_ (mop x) ∧
      Iso.mop ((mulOpposite C).rightUnitor x) = ρ_ (mop x) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Mathlib

section Presentable

/-- Link with the multiplication opposite of a tensor category in the presentable setting,
`PrTensor.TensCat.mulOpposite`: its monoidal structure is the opposite structure, in the sense of
this file, of the monoidal structure of the tensor category. -/
theorem tensCat_mulOpposite_monoidal {k : Type u} [Field k] (C : PrTensor.TensCat k) :
    C.mulOpposite.monoidal = mulOpposite C.carrier :=
  rfl

end Presentable

section FreeMonoid

/-- The two words `true false` and `false true` of the free monoid on two letters are
different. -/
theorem word_ne :
    (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ≠
      FreeMonoid.of false * FreeMonoid.of true := by
  intro h
  have h' := congrArg FreeMonoid.toList h
  simp at h'

/-- In the monoidal category of a monoid `M`, whose objects are the elements of `M` and whose
tensor product is the product of `M`, the opposite tensor product is the product in the other
order. -/
theorem discrete_tensorObj (M : Type) [Monoid M] (a b : M) :
    (mulOpposite (Discrete M)).tensorObj ⟨a⟩ ⟨b⟩ = ⟨b * a⟩ :=
  rfl

/-- For the free monoid on two letters, the opposite tensor product of the two letters is not
their tensor product: the opposite structure is a different one. -/
theorem discrete_freeMonoid_ne :
    (mulOpposite (Discrete (FreeMonoid Bool))).tensorObj ⟨FreeMonoid.of true⟩
        ⟨FreeMonoid.of false⟩ ≠
      (⟨FreeMonoid.of true⟩ : Discrete (FreeMonoid Bool)) ⊗ ⟨FreeMonoid.of false⟩ := by
  intro h
  exact word_ne (congrArg Discrete.as h).symm

end FreeMonoid

end CategoryTheory.MonoidalCategory.mulOpposite
