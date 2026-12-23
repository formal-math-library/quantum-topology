/-
A small bicategory with preadditive categories of 1-morphisms in which whiskering is not additive.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# A bicategory in which whiskering takes powers

`PowerBicat` has one object, the natural numbers as 1-morphisms, composed by addition, the integers
as 2-morphisms from each 1-morphism to itself, composed by multiplication, and only zero between
different 1-morphisms.  Whiskering by the 1-morphism `m` takes the `2 ^ m`-th power, so it keeps
identities, composites and zero, but no sums.  The bicategory serves as a test case.
-/

namespace CategoryTheory.Bicategory

/-- The type with one element, the object of the bicategory `PowerBicat`. -/
structure PowerBicat : Type where

namespace PowerBicat

/-- The 1-morphisms of `PowerBicat`: natural numbers. -/
structure Mor : Type where
  /-- The natural number. -/
  n : ℕ

/-- The 2-morphisms of `PowerBicat`: integers, and zero between different 1-morphisms. -/
def cells (f g : Mor) : AddSubgroup ℤ where
  carrier := {x | f ≠ g → x = 0}
  zero_mem' _ := rfl
  add_mem' h h' hne := by rw [h hne, h' hne, add_zero]
  neg_mem' h hne := by rw [h hne, neg_zero]

/-- The category of 1-morphisms of `PowerBicat`. -/
instance : Category Mor where
  Hom f g := cells f g
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x * y, fun hne => by
    by_cases e : f = g
    · rw [y.2 (e ▸ hne), mul_zero]
    · rw [x.2 e, zero_mul]⟩
  id_comp x := Subtype.ext (one_mul _)
  comp_id x := Subtype.ext (mul_one _)
  assoc x y z := Subtype.ext (mul_assoc _ _ _)

/-- The integer of a 2-morphism. -/
def val {f g : Mor} (x : f ⟶ g) : ℤ :=
  x.1

theorem ext {f g : Mor} {x y : f ⟶ g} (h : val x = val y) : x = y :=
  Subtype.ext h

theorem val_eq_zero {f g : Mor} (x : f ⟶ g) (h : f ≠ g) : val x = 0 :=
  x.2 h

/-- The 1-morphisms compose by addition. -/
def add (f g : Mor) : Mor :=
  ⟨f.n + g.n⟩

/-- Whiskering on the left by `f` takes the `2 ^ f`-th power. -/
def left (f : Mor) {g h : Mor} (x : g ⟶ h) : add f g ⟶ add f h :=
  ⟨val x ^ 2 ^ f.n, fun hne => by
    rw [val_eq_zero x fun e => hne (e ▸ rfl), zero_pow (pow_ne_zero _ two_ne_zero)]⟩

/-- Whiskering on the right by `h` takes the `2 ^ h`-th power. -/
def right {f g : Mor} (x : f ⟶ g) (h : Mor) : add f h ⟶ add g h :=
  ⟨val x ^ 2 ^ h.n, fun hne => by
    rw [val_eq_zero x fun e => hne (e ▸ rfl), zero_pow (pow_ne_zero _ two_ne_zero)]⟩

/-- The element `1` as an isomorphism between equal 1-morphisms. -/
def oneIso {f g : Mor} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Subtype.ext (mul_one _)
  inv_hom_id := Subtype.ext (mul_one _)

/-- The bicategory `PowerBicat`. -/
instance : Bicategory PowerBicat where
  Hom _ _ := Mor
  id _ := ⟨0⟩
  homCategory _ _ := inferInstanceAs (Category Mor)
  comp := add
  whiskerLeft f _ _ η := left f η
  whiskerRight η h := right η h
  associator f g h := oneIso (congrArg Mor.mk (add_assoc f.n g.n h.n))
  leftUnitor f := oneIso (congrArg Mor.mk (zero_add f.n))
  rightUnitor f := oneIso (congrArg Mor.mk (add_zero f.n))
  whiskerLeft_id _ _ := ext (one_pow _)
  whiskerLeft_comp _ _ _ _ _ _ := ext (mul_pow _ _ _)
  id_whiskerLeft η := ext <| by
    show val η ^ 2 ^ 0 = 1 * (val η * 1)
    simp
  comp_whiskerLeft f g _ _ η := ext <| by
    show val η ^ 2 ^ (f.n + g.n) = 1 * ((val η ^ 2 ^ g.n) ^ 2 ^ f.n * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add, add_comm]
  id_whiskerRight _ _ := ext (one_pow _)
  comp_whiskerRight _ _ _ := ext (mul_pow _ _ _)
  whiskerRight_id η := ext <| by
    show val η ^ 2 ^ 0 = 1 * (val η * 1)
    simp
  whiskerRight_comp η g h := ext <| by
    show val η ^ 2 ^ (g.n + h.n) = 1 * ((val η ^ 2 ^ g.n) ^ 2 ^ h.n * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add]
  whisker_assoc f _ _ η h := ext <| by
    show (val η ^ 2 ^ f.n) ^ 2 ^ h.n = 1 * ((val η ^ 2 ^ h.n) ^ 2 ^ f.n * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_mul, mul_comm]
  whisker_exchange {_ _ _ f g h i} η θ := ext <| by
    show val θ ^ 2 ^ f.n * val η ^ 2 ^ i.n = val η ^ 2 ^ h.n * val θ ^ 2 ^ g.n
    by_cases e : f = g
    · by_cases e' : h = i
      · subst e e'
        exact mul_comm _ _
      · simp [val_eq_zero θ e']
    · simp [val_eq_zero η e]
  pentagon f _ _ i := ext <| by
    show (1 : ℤ) ^ 2 ^ i.n * (1 * 1 ^ 2 ^ f.n) = 1 * 1
    simp
  triangle f g := ext <| by
    show (1 : ℤ) * 1 ^ 2 ^ f.n = 1 ^ 2 ^ g.n
    simp

/-- The categories of 1-morphisms of `PowerBicat` are preadditive. -/
instance (a b : PowerBicat) : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (cells f g))
  add_comp _ _ _ _ _ _ := ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := ext (mul_add _ _ _)

/-- The object of `PowerBicat`. -/
def star : PowerBicat :=
  ⟨⟩

/-- The natural number `m` as a 1-morphism. -/
def mor (m : ℕ) : star ⟶ star :=
  Mor.mk m

/-- The integer `x` as a 2-morphism of the 1-morphism `m`. -/
def cell (m : ℕ) (x : ℤ) : mor m ⟶ mor m :=
  ⟨x, fun h => absurd rfl h⟩

end PowerBicat

end CategoryTheory.Bicategory
