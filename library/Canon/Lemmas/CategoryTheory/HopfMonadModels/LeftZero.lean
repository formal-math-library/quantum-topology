/-
A closure operator on a three-element ordered monoid.
-/
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice

/-!
# A closure operator on a three-element ordered monoid

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

section OneSided

/-- The three-element monoid with unit `1` in which `0` and `2` absorb on the left
(`x * y = x` for `x ≠ 1`), ordered as `0 ≤ 1 ≤ 2`. -/
structure LeftZero where
  /-- The element. -/
  val : Fin 3
deriving DecidableEq

namespace LeftZero

instance : Preorder LeftZero where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ h h' := le_trans h h'

/-- The product of `LeftZero`. -/
def prod (x y : LeftZero) : LeftZero :=
  if x.val = 1 then y else x

/-- The product of the three-element monoid is associative. -/
theorem prod_assoc : ∀ x y z : LeftZero, prod (prod x y) z = prod x (prod y z) := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide

/-- The point one is a right unit. -/
theorem prod_one : ∀ x : LeftZero, prod x ⟨1⟩ = x := by
  rintro ⟨a⟩; revert a; decide

/-- The product is monotone. -/
theorem prod_mono : ∀ x x' y y' : LeftZero, x.val ≤ x'.val → y.val ≤ y'.val →
    (prod x y).val ≤ (prod x' y').val := by
  rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩; revert a b c d; decide

instance : MonoidalCategory LeftZero where
  tensorObj := prod
  whiskerLeft x _ _ f := homOfLE (prod_mono _ _ _ _ (le_refl x.val) (leOfHom f))
  whiskerRight f y := homOfLE (prod_mono _ _ _ _ (leOfHom f) (le_refl y.val))
  tensorHom f g := homOfLE (prod_mono _ _ _ _ (leOfHom f) (leOfHom g))
  tensorUnit := ⟨1⟩
  associator x y z := eqToIso (prod_assoc x y z)
  leftUnitor _ := eqToIso rfl
  rightUnitor x := eqToIso (prod_one x)

/-- The closure operator `x ↦ max x 1`, as a monad. -/
def closure : Monad LeftZero where
  toFunctor := Monotone.functor (f := fun x : LeftZero => (⟨max x.val 1⟩ : LeftZero))
    fun _ _ h => max_le_max h (le_refl (1 : Fin 3))
  η := { app := fun x => homOfLE (le_max_left x.val 1) }
  μ := { app := fun x => homOfLE (max_le (le_refl (max x.val 1)) (le_max_right x.val 1)) }

/-- The closure of a product is below the product of the closures. -/
theorem closure_prod : ∀ x y : LeftZero,
    max (prod x y).val 1 ≤ (prod ⟨max x.val 1⟩ ⟨max y.val 1⟩).val := by
  rintro ⟨a⟩ ⟨b⟩; revert a b; decide

/-- The closure operator is opmonoidal. -/
instance closureOplax : closure.toFunctor.OplaxMonoidal where
  η := homOfLE (max_le (le_refl (1 : Fin 3)) le_rfl)
  δ x y := homOfLE (closure_prod x y)
  δ_natural_left _ _ := Subsingleton.elim _ _
  δ_natural_right _ _ := Subsingleton.elim _ _
  oplax_associativity _ _ _ := Subsingleton.elim _ _
  oplax_left_unitality _ := Subsingleton.elim _ _
  oplax_right_unitality _ := Subsingleton.elim _ _

end LeftZero

end OneSided

end CategoryTheory.Monad.HopfMonadSanity
