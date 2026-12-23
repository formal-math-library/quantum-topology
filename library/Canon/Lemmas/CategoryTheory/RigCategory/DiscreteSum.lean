import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Fintype.Basic

/-!
# A second monoidal structure on a discrete category

An associative operation `add` on a type `M` with a two-sided unit `zero` gives the discrete
category on `M` a monoidal structure whose product of objects is `add`; when `add` is
commutative this structure is symmetric.  The structure is given as a plain term, so that it can
stand beside the monoidal structure that a monoid `M` gives its discrete category.

The file also holds a small model for tests: the monoid `LeftZero` on three elements in which
two elements are left zeros, with the maximum as a second operation.
-/

universe u

open CategoryTheory

namespace CategoryTheory

namespace DiscreteSum

variable {M : Type u} (add : M → M → M) (zero : M)

/-- The monoid with operation `add` and unit `zero`. -/
@[reducible]
def monoid (h₁ : ∀ a b c, add (add a b) c = add a (add b c)) (h₂ : ∀ a, add zero a = a)
    (h₃ : ∀ a, add a zero = a) : Monoid M where
  mul := add
  one := zero
  mul_assoc := h₁
  one_mul := h₂
  mul_one := h₃

/-- The monoidal structure on the discrete category of `M` whose product is `add` and whose
unit is `zero`. -/
@[instance_reducible]
def addMonoidal (h₁ : ∀ a b c, add (add a b) c = add a (add b c)) (h₂ : ∀ a, add zero a = a)
    (h₃ : ∀ a, add a zero = a) : MonoidalCategory (Discrete M) :=
  @Discrete.monoidal M (monoid add zero h₁ h₂ h₃)

/-- The product of the objects `a` and `b` in the monoidal structure `addMonoidal` is the object
`add a b`. -/
theorem addMonoidal_tensorObj (h₁ : ∀ a b c, add (add a b) c = add a (add b c))
    (h₂ : ∀ a, add zero a = a) (h₃ : ∀ a, add a zero = a) (a b : M) :
    (addMonoidal add zero h₁ h₂ h₃).tensorObj ⟨a⟩ ⟨b⟩ = ⟨add a b⟩ :=
  rfl

/-- The unit object of the monoidal structure `addMonoidal` is the object `zero`. -/
theorem addMonoidal_tensorUnit (h₁ : ∀ a b c, add (add a b) c = add a (add b c))
    (h₂ : ∀ a, add zero a = a) (h₃ : ∀ a, add a zero = a) :
    (addMonoidal add zero h₁ h₂ h₃).tensorUnit = ⟨zero⟩ :=
  rfl

/-- The symmetry of the monoidal structure of a commutative operation `add`. -/
@[instance_reducible]
def addSymm (h₁ : ∀ a b c, add (add a b) c = add a (add b c)) (h₂ : ∀ a, add zero a = a)
    (h₃ : ∀ a, add a zero = a) (h₄ : ∀ a b, add a b = add b a) :
    @SymmetricCategory (Discrete M) _ (addMonoidal add zero h₁ h₂ h₃) :=
  @SymmetricCategory.mk (Discrete M) _ (addMonoidal add zero h₁ h₂ h₃)
    (@BraidedCategory.mk (Discrete M) _ (addMonoidal add zero h₁ h₂ h₃)
      (fun a b => Discrete.eqToIso (h₄ a.as b.as))
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _)
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _))
    (by intros; exact Subsingleton.elim _ _)

end DiscreteSum

/-- Three elements `0`, `1`, `2`, carrying the monoid structure with unit `1` in which `0` and
`2` are left zeros. -/
def LeftZero : Type := Fin 3

namespace LeftZero

/-- Equality in `LeftZero` is decidable. -/
instance : DecidableEq LeftZero := inferInstanceAs (DecidableEq (Fin 3))

/-- The type `LeftZero` is finite, with three elements. -/
instance : Fintype LeftZero := inferInstanceAs (Fintype (Fin 3))

/-- The element with a given index. -/
def of (i : Fin 3) : LeftZero := i

/-- The product: `x * y = y` when `x` is the unit `1`, and `x * y = x` otherwise. -/
instance : Monoid LeftZero where
  mul x y := if x = of 1 then y else x
  one := of 1
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- The larger of two elements. -/
def sup (x y : LeftZero) : LeftZero := of (max (α := Fin 3) x y)

/-- The operation `sup` on `LeftZero` is associative. -/
theorem sup_assoc : ∀ a b c : LeftZero, sup (sup a b) c = sup a (sup b c) := by decide

/-- The operation `sup` on `LeftZero` is commutative. -/
theorem sup_comm : ∀ a b : LeftZero, sup a b = sup b a := by decide

/-- The element `of 0` is a left unit of `sup`. -/
theorem zero_sup : ∀ a : LeftZero, sup (of 0) a = a := by decide

/-- The element `of 0` is a right unit of `sup`. -/
theorem sup_zero : ∀ a : LeftZero, sup a (of 0) = a := by decide

/-- The multiplication of `LeftZero` distributes over `sup` from the left. -/
theorem mul_sup : ∀ a b c : LeftZero, a * sup b c = sup (a * b) (a * c) := by decide

/-- The multiplication of `LeftZero` distributes over `sup` from the right. -/
theorem sup_mul : ∀ a b c : LeftZero, sup a b * c = sup (a * c) (b * c) := by decide

/-- The element `of 0` is a left zero of the multiplication of `LeftZero`. -/
theorem zero_mul : ∀ a : LeftZero, of 0 * a = of 0 := by decide

/-- The element `of 0` is not a right zero of the multiplication of `LeftZero`: multiplied by `of 2`
on the left it gives `of 2`, not `of 0`. -/
theorem two_mul_zero : of 2 * of 0 ≠ of 0 := by decide

end LeftZero

end CategoryTheory
