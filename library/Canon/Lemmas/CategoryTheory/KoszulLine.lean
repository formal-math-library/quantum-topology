/-
The symmetric monoidal groupoid of super lines, with the Koszul sign rule.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units

/-!
# Super lines with the Koszul sign rule

A super line is a line which is even or odd.  Up to isomorphism it is determined by its parity,
an element of `ℤ/2`, and its automorphisms are the units of the ground ring; here the ground ring
is `ℤ`, whose units are the two signs.  The tensor product adds parities and multiplies signs.
The symmetry follows the Koszul sign rule: exchanging two odd lines is the sign `-1`, and every
other exchange is the sign `1`.  So the symmetry is involutory, and it is not the identity.

`KoszulLine` is the groupoid of these lines and their isomorphisms, a small symmetric monoidal
category in which the symmetry of an object with itself is not always the identity.

## Main definitions

* `KoszulLine`: the super lines, with their symmetric monoidal structure.
* `KoszulLine.koszul a b`: the sign of the exchange of lines of parities `a` and `b`.

## Main statements

* `KoszulLine.braiding_hom_sign`: the symmetry of two lines is their Koszul sign, so the symmetry
  of an odd line with itself is the sign `-1`.
-/

open CategoryTheory MonoidalCategory

/-- A super line, given by its parity: `0` for an even line and `1` for an odd line. -/
structure KoszulLine where
  /-- The parity of the line. -/
  parity : ZMod 2

namespace KoszulLine

/-- A morphism of super lines: the two lines have the same parity, and the morphism is a sign. -/
@[ext]
structure Hom (a b : KoszulLine) where
  /-- The two lines are equal. -/
  eq : a = b
  /-- The sign. -/
  sign : ℤˣ

/-- The Koszul sign: `-1` for two odd parities and `1` otherwise. -/
def koszul (a b : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 then -1 else 1

/-- The Koszul sign of two odd parities is `-1`. -/
theorem koszul_one_one : koszul 1 1 = -1 := by decide

/-- The Koszul sign of a parity with itself is `-1` for the odd parity and `1` for the even one. -/
theorem koszul_self (a : ZMod 2) : koszul a a = if a = 1 then -1 else 1 := by
  revert a; decide

/-- A Koszul sign squares to `1`. -/
theorem koszul_mul_self (a b : ZMod 2) : koszul a b * koszul a b = 1 := by
  revert a b; decide

/-- The Koszul signs of a pair of parities in its two orders multiply to `1`. -/
theorem koszul_mul_swap (a b : ZMod 2) : koszul a b * koszul b a = 1 := by
  revert a b; decide

/-- The Koszul sign is multiplicative in its second argument. -/
theorem koszul_add_right (a b c : ZMod 2) : koszul a (b + c) = koszul a b * koszul a c := by
  revert a b c; decide

/-- The Koszul sign is multiplicative in its first argument. -/
theorem koszul_add_left (a b c : ZMod 2) : koszul (a + b) c = koszul a c * koszul b c := by
  revert a b c; decide

instance category : Category KoszulLine where
  Hom := Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.sign * g.sign⟩
  id_comp f := Hom.ext (one_mul f.sign)
  comp_id f := Hom.ext (mul_one f.sign)
  assoc f g h := Hom.ext (mul_assoc f.sign g.sign h.sign)

/-- The identity of a super line is the sign `1`. -/
@[simp]
theorem id_sign (a : KoszulLine) : (𝟙 a : a ⟶ a).sign = 1 :=
  rfl

/-- The composite of two morphisms of super lines is the product of their signs. -/
@[simp]
theorem comp_sign {a b c : KoszulLine} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).sign = f.sign * g.sign :=
  rfl

/-- Two morphisms of super lines with the same sign are equal. -/
theorem hom_ext {a b : KoszulLine} {f g : a ⟶ b} (h : f.sign = g.sign) : f = g :=
  Hom.ext h

/-- The isomorphism of two equal super lines with a given sign. -/
@[simps]
def isoMk {a b : KoszulLine} (h : a = b) (u : ℤˣ) : a ≅ b where
  hom := ⟨h, u⟩
  inv := ⟨h.symm, u⁻¹⟩
  hom_inv_id := hom_ext (mul_inv_cancel u)
  inv_hom_id := hom_ext (inv_mul_cancel u)

instance monoidalCategory : MonoidalCategory KoszulLine where
  tensorObj a b := ⟨a.parity + b.parity⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := ⟨by rw [f.eq, g.eq], f.sign * g.sign⟩
  whiskerLeft a _ _ f := ⟨by rw [f.eq], f.sign⟩
  whiskerRight f b := ⟨by rw [f.eq], f.sign⟩
  associator a b c := isoMk (congrArg mk (add_assoc _ _ _)) 1
  leftUnitor a := isoMk (congrArg mk (zero_add _)) 1
  rightUnitor a := isoMk (congrArg mk (add_zero _)) 1
  tensorHom_def f g := hom_ext rfl
  id_tensorHom_id a b := hom_ext (mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id a b := hom_ext rfl
  id_whiskerRight a b := hom_ext rfl
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    change f₁.sign * f₂.sign * f₃.sign * 1 = 1 * (f₁.sign * (f₂.sign * f₃.sign))
    rw [mul_one, one_mul, mul_assoc])
  leftUnitor_naturality f := hom_ext (by
    change f.sign * 1 = 1 * f.sign
    rw [mul_one, one_mul])
  rightUnitor_naturality f := hom_ext (by
    change f.sign * 1 = 1 * f.sign
    rw [mul_one, one_mul])
  pentagon a b c d := hom_ext rfl
  triangle a b := hom_ext rfl

instance symmetricCategory : SymmetricCategory KoszulLine where
  braiding a b :=
    { hom := ⟨congrArg mk (add_comm _ _), koszul a.parity b.parity⟩
      inv := ⟨congrArg mk (add_comm _ _), koszul a.parity b.parity⟩
      hom_inv_id := hom_ext (koszul_mul_self _ _)
      inv_hom_id := hom_ext (koszul_mul_self _ _) }
  braiding_naturality_right a _ _ f := hom_ext (by
    obtain ⟨rfl, u⟩ := f
    exact mul_comm _ _)
  braiding_naturality_left f a := hom_ext (by
    obtain ⟨rfl, u⟩ := f
    exact mul_comm _ _)
  hexagon_forward a b c := hom_ext (by
    change 1 * (koszul a.parity (b.parity + c.parity) * 1) =
      koszul a.parity b.parity * (1 * koszul a.parity c.parity)
    rw [one_mul, mul_one, one_mul, koszul_add_right])
  hexagon_reverse a b c := hom_ext (by
    change (1 : ℤˣ)⁻¹ * (koszul (a.parity + b.parity) c.parity * (1 : ℤˣ)⁻¹) =
      koszul b.parity c.parity * ((1 : ℤˣ)⁻¹ * koszul a.parity c.parity)
    rw [inv_one, one_mul, mul_one, one_mul, koszul_add_left, mul_comm])
  symmetry a b := hom_ext (koszul_mul_swap _ _)

/-- The braiding of two super lines is the Koszul sign of their parities. -/
@[simp]
theorem braiding_hom_sign (a b : KoszulLine) : (β_ a b).hom.sign = koszul a.parity b.parity :=
  rfl

end KoszulLine
