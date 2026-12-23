import Canon.Algebra.CommutativeMonoid
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Set.Lattice
import Mathlib.Logic.Equiv.Defs

/-!
# Tests for `CommutativeMonoid`

The structure is compared with Mathlib's `CommMonoid` in both directions, the right unit law and
the uniqueness of the unit are derived, and three operations that each break exactly one of the
three identities are shown to carry no such structure.
-/

namespace CommutativeMonoid

universe u

/-- The distinguished element is also a right unit. -/
theorem mul_one (M : CommutativeMonoid) (x : M.carrier) : M.mul x M.one = x :=
  (M.mul_comm x M.one).trans (M.one_mul x)

/-- A left unit is the distinguished element. -/
theorem one_unique (M : CommutativeMonoid) (e : M.carrier) (he : ∀ x, M.mul e x = x) :
    e = M.one :=
  (mul_one M e).symm.trans (he M.one)

/-- Mathlib's commutative monoid structure on the underlying set, with the same product and
unit. -/
abbrev toCommMonoid (M : CommutativeMonoid) : CommMonoid M.carrier where
  mul := M.mul
  one := M.one
  mul_assoc x y z := (M.mul_assoc x y z).symm
  one_mul := M.one_mul
  mul_one := mul_one M
  mul_comm := M.mul_comm

/-- A commutative monoid of Mathlib, with its product and unit, is a commutative monoid. -/
def ofCommMonoid (A : Type u) [CommMonoid A] : CommutativeMonoid where
  carrier := A
  mul x y := x * y
  one := 1
  one_mul := _root_.one_mul
  mul_comm := _root_.mul_comm
  mul_assoc x y z := (_root_.mul_assoc x y z).symm

/-- Going to Mathlib's class and back returns the same structure. -/
theorem ofCommMonoid_toCommMonoid (M : CommutativeMonoid) :
    @ofCommMonoid M.carrier (toCommMonoid M) = M :=
  rfl

/-- Coming from Mathlib's class and going back returns the same instance: the two descriptions
of a commutative monoid structure on a set correspond bijectively. -/
theorem toCommMonoid_ofCommMonoid (A : Type u) [inst : CommMonoid A] :
    toCommMonoid (ofCommMonoid A) = inst :=
  CommMonoid.ext rfl

/-- The natural numbers under addition, with unit `0`. -/
def natAdd : CommutativeMonoid where
  carrier := ℕ
  mul x y := x + y
  one := 0
  one_mul := Nat.zero_add
  mul_comm := Nat.add_comm
  mul_assoc x y z := (Nat.add_assoc x y z).symm

/-- In the additive monoid of natural numbers the product of `2` and `3` is `5`. -/
theorem natAdd_mul_two_three : natAdd.mul (2 : ℕ) (3 : ℕ) = (5 : ℕ) :=
  rfl

/-- The natural numbers under the greatest common divisor, with unit `0`. -/
def natGcd : CommutativeMonoid where
  carrier := ℕ
  mul := Nat.gcd
  one := 0
  one_mul := Nat.gcd_zero_left
  mul_comm := Nat.gcd_comm
  mul_assoc x y z := (Nat.gcd_assoc x y z).symm

/-- In the monoid of natural numbers under `gcd` the product of `4` and `6` is `2`. -/
theorem natGcd_mul_four_six : natGcd.mul (4 : ℕ) (6 : ℕ) = (2 : ℕ) :=
  rfl

/-- The subsets of a set under union, with unit the empty subset. -/
def setUnion (α : Type u) : CommutativeMonoid where
  carrier := Set α
  mul s t := s ∪ t
  one := ∅
  one_mul := Set.empty_union
  mul_comm := Set.union_comm
  mul_assoc s t r := (Set.union_assoc s t r).symm

/-- In the monoid of subsets under union every element is idempotent. -/
theorem setUnion_mul_self (α : Type u) (s : Set α) : (setUnion α).mul s s = s :=
  Set.union_self s

/-- Concatenation of lists is associative with unit the empty list, but not commutative: no
commutative monoid is isomorphic to the lists of booleans under concatenation. -/
theorem not_list_append (M : CommutativeMonoid) (e : M.carrier ≃ List Bool)
    (h : ∀ x y, e (M.mul x y) = e x ++ e y) : False := by
  have h1 := h (e.symm [true]) (e.symm [false])
  have h2 := h (e.symm [false]) (e.symm [true])
  rw [M.mul_comm, h2] at h1
  simp at h1

/-- The operation `(x, y) ↦ x + y + 1` on natural numbers (addition of positive integers) is
commutative and associative but has no unit: no commutative monoid is isomorphic to it. -/
theorem not_nat_add_succ (M : CommutativeMonoid) (e : M.carrier ≃ ℕ)
    (h : ∀ x y, e (M.mul x y) = e x + e y + 1) : False := by
  have h1 := h M.one M.one
  rw [M.one_mul] at h1
  omega

/-- The distance `(x, y) ↦ |x - y|` on natural numbers is commutative with unit `0` but not
associative: no commutative monoid is isomorphic to it. -/
theorem not_nat_dist (M : CommutativeMonoid) (e : M.carrier ≃ ℕ)
    (h : ∀ x y, e (M.mul x y) = Nat.dist (e x) (e y)) : False := by
  have h1 := h (e.symm 1) (M.mul (e.symm 2) (e.symm 3))
  have h2 := h (M.mul (e.symm 1) (e.symm 2)) (e.symm 3)
  rw [M.mul_assoc, h2, h, h] at h1
  simp [Nat.dist] at h1

end CommutativeMonoid
