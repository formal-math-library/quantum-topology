/-
The constant functor at a commutative monoid, as a lax symmetric monoidal functor to sets.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Group.Defs

/-!
# The constant functor at a commutative monoid

For a monoidal category `C` and a commutative monoid `M`, the constant functor from `C` to sets
with value the underlying set of `M` is lax monoidal for the cartesian product of sets: its unit
map picks the unit of `M` and its product maps are the multiplication of `M`.  When `C` is
braided it is lax braided.  Its structure maps are invertible only when `M` has one element.

## Main definitions

* `CategoryTheory.Functor.constCommMonoidLaxMonoidal C M`: the lax monoidal structure.
* `CategoryTheory.Functor.constCommMonoidLaxBraided C M`: the lax braided structure.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u) [CommMonoid M]

/-- The constant functor at the underlying set of the commutative monoid `M` is lax monoidal:
the unit map picks the unit of `M`, the product maps are the multiplication of `M`. -/
@[instance_reducible]
def constCommMonoidLaxMonoidal : ((Functor.const C).obj M).LaxMonoidal where
  ε := TypeCat.ofHom fun _ => (1 : M)
  μ _ _ := TypeCat.ofHom fun p : M × M => p.1 * p.2
  μ_natural_left f X' := by
    ext ⟨a, b⟩
    rfl
  μ_natural_right X' f := by
    ext ⟨a, b⟩
    rfl
  associativity X Y Z := by
    ext ⟨⟨a, b⟩, c⟩
    exact mul_assoc (G := M) a b c
  left_unitality X := by
    ext ⟨p, a⟩
    exact (one_mul (M := M) a).symm
  right_unitality X := by
    ext ⟨a, p⟩
    exact (mul_one (M := M) a).symm

/-- The unit map of `constCommMonoidLaxMonoidal` picks the unit of `M`. -/
theorem constCommMonoidLaxMonoidal_ε (p : PUnit) :
    letI := constCommMonoidLaxMonoidal C M
    LaxMonoidal.ε ((Functor.const C).obj M) p = (1 : M) := rfl

/-- The product maps of `constCommMonoidLaxMonoidal` are the multiplication of `M`. -/
theorem constCommMonoidLaxMonoidal_μ (X Y : C) (a b : M) :
    letI := constCommMonoidLaxMonoidal C M
    LaxMonoidal.μ ((Functor.const C).obj M) X Y (a, b) = a * b := rfl

/-- The constant functor at the underlying set of the commutative monoid `M` is lax braided:
the multiplication of `M` is commutative. -/
@[instance_reducible]
def constCommMonoidLaxBraided [BraidedCategory C] : ((Functor.const C).obj M).LaxBraided where
  toLaxMonoidal := constCommMonoidLaxMonoidal C M
  braided X Y := by
    ext ⟨a, b⟩
    exact mul_comm (G := M) a b

end CategoryTheory.Functor
