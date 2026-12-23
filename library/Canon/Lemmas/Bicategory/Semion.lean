/-
The semion category: a braided monoidal category with a twist whose associator is not trivial.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Defs

/-!
# The semion category

The category `Semion` has two objects, of degree `0` and `1` in `ℤ/2`, and a morphism `x ⟶ y` is
an element of `ℤ/4`, which exists only when `x = y`; composition is addition.  Read `a : ℤ/4` as
the scalar `i ^ a`.  The tensor product adds degrees and values, and

* the associator of the object `s` of degree `1` with itself three times is `2` (the scalar
  `-1`), and the other associators are `0`;
* the braiding of `s` with itself is `1` (the scalar `i`), and the other braidings are `0`;
* the twist of `s` is `1` (the scalar `i`), and the twist of the unit is `0`.

This is a braided monoidal category (`Semion.instBraidedCategory`), the twist is a natural
automorphism of the identity functor (`Semion.twist`) which satisfies the balance equation
(`Semion.twist_tensor`), and the double braiding of `s` with itself is `2`, not the identity
(`Semion.val_braiding_sq`).  The associator cannot be made trivial: a braiding for the tensor
product with zero associator has a value `c` at `(s, s)` with `2c = 0`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- An object of the semion category: a degree in `ℤ/2`. -/
structure Semion : Type where
  /-- The degree of the object. -/
  deg : ZMod 2

namespace Semion

/-- A morphism of the semion category is a value in `ℤ/4` between objects of the same
degree. -/
@[ext]
structure Hom (x y : Semion) : Type where
  /-- The value of the morphism. -/
  val : ZMod 4
  /-- Morphisms exist only between objects of the same degree. -/
  deg_eq : x.deg = y.deg

/-- The semion category: identities have the value `0` and composition adds values. -/
instance : Category.{0} Semion where
  Hom := Hom
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.val + g.val, f.deg_eq.trans g.deg_eq⟩
  id_comp _ := Hom.ext (zero_add _)
  comp_id _ := Hom.ext (add_zero _)
  assoc _ _ _ := Hom.ext (add_assoc _ _ _)

/-- Two morphisms of the semion category are equal when their values are. -/
theorem hom_ext_iff {x y : Semion} {f g : x ⟶ y} : f = g ↔ f.val = g.val :=
  Hom.ext_iff

/-- The identity has value `0`. -/
@[simp]
theorem val_id (x : Semion) : Hom.val (𝟙 x) = 0 := rfl

/-- Composition adds values. -/
@[simp]
theorem val_comp {x y z : Semion} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.val (f ≫ g) = f.val + g.val := rfl

/-- The isomorphism with a given value between two objects of the same degree. -/
@[simps]
def isoOfVal {x y : Semion} (h : x.deg = y.deg) (a : ZMod 4) : x ≅ y where
  hom := ⟨a, h⟩
  inv := ⟨-a, h.symm⟩
  hom_inv_id := Hom.ext (add_neg_cancel a)
  inv_hom_id := Hom.ext (neg_add_cancel a)

/-- The object of degree `1`, the semion. -/
def s : Semion := ⟨1⟩

/-- The value of the associator: `2` on three objects of degree `1`, and `0` otherwise. -/
def assocVal (x y z : ZMod 2) : ZMod 4 :=
  if x = 1 ∧ y = 1 ∧ z = 1 then 2 else 0

/-- The value of the braiding: `1` on two objects of degree `1`, and `0` otherwise. -/
def braidVal (x y : ZMod 2) : ZMod 4 :=
  if x = 1 ∧ y = 1 then 1 else 0

/-- The value of the twist: `1` on the object of degree `1`, and `0` on the unit. -/
def twistVal (x : ZMod 2) : ZMod 4 :=
  if x = 1 then 1 else 0

/-- The tensor product of the semion category: it adds degrees and values, the unit has degree `0`,
the associator has the value `assocVal`, and the unitors have the value `0`. -/
instance : MonoidalCategoryStruct Semion where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x _ _ f := ⟨f.val, congrArg (x.deg + ·) f.deg_eq⟩
  whiskerRight f y := ⟨f.val, congrArg (· + y.deg) f.deg_eq⟩
  tensorHom f g := ⟨f.val + g.val, congrArg₂ (· + ·) f.deg_eq g.deg_eq⟩
  tensorUnit := ⟨0⟩
  associator x y z := isoOfVal (add_assoc x.deg y.deg z.deg) (assocVal x.deg y.deg z.deg)
  leftUnitor x := isoOfVal (zero_add x.deg) 0
  rightUnitor x := isoOfVal (add_zero x.deg) 0

/-- The tensor product adds degrees. -/
@[simp]
theorem deg_tensorObj (x y : Semion) : (x ⊗ y).deg = x.deg + y.deg := rfl

/-- The unit has degree `0`. -/
@[simp]
theorem deg_tensorUnit : (𝟙_ Semion).deg = 0 := rfl

/-- Whiskering on the left keeps the value. -/
@[simp]
theorem val_whiskerLeft (x : Semion) {y z : Semion} (f : y ⟶ z) : (x ◁ f).val = f.val := rfl

/-- Whiskering on the right keeps the value. -/
@[simp]
theorem val_whiskerRight {x y : Semion} (f : x ⟶ y) (z : Semion) : (f ▷ z).val = f.val := rfl

/-- The tensor product of morphisms adds values. -/
@[simp]
theorem val_tensorHom {x x' y y' : Semion} (f : x ⟶ x') (g : y ⟶ y') :
    (f ⊗ₘ g).val = f.val + g.val := rfl

/-- The value of the associator. -/
@[simp]
theorem val_associator_hom (x y z : Semion) :
    (α_ x y z).hom.val = assocVal x.deg y.deg z.deg := rfl

/-- The value of the inverse of the associator. -/
@[simp]
theorem val_associator_inv (x y z : Semion) :
    (α_ x y z).inv.val = -assocVal x.deg y.deg z.deg := rfl

/-- The left unitor has value `0`. -/
@[simp]
theorem val_leftUnitor_hom (x : Semion) : (λ_ x).hom.val = 0 := rfl

/-- The inverse of the left unitor has value `0`. -/
@[simp]
theorem val_leftUnitor_inv (x : Semion) : (λ_ x).inv.val = 0 := neg_zero

/-- The right unitor has value `0`. -/
@[simp]
theorem val_rightUnitor_hom (x : Semion) : (ρ_ x).hom.val = 0 := rfl

/-- The inverse of the right unitor has value `0`. -/
@[simp]
theorem val_rightUnitor_inv (x : Semion) : (ρ_ x).inv.val = 0 := neg_zero

/-- The semion category is a monoidal category. -/
instance : MonoidalCategory Semion where
  tensorHom_def _ _ := Hom.ext rfl
  id_tensorHom_id _ _ := Hom.ext (add_zero _)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext (add_add_add_comm f₁.val f₂.val g₁.val g₂.val)
  whiskerLeft_id _ _ := Hom.ext rfl
  id_whiskerRight _ _ := Hom.ext rfl
  associator_naturality {x₁ x₂ x₃ y₁ y₂ y₃} f₁ f₂ f₃ := by
    obtain ⟨x₁⟩ := x₁
    obtain ⟨x₂⟩ := x₂
    obtain ⟨x₃⟩ := x₃
    obtain ⟨y₁⟩ := y₁
    obtain ⟨y₂⟩ := y₂
    obtain ⟨y₃⟩ := y₃
    obtain ⟨a, h₁⟩ := f₁
    obtain ⟨b, h₂⟩ := f₂
    obtain ⟨c, h₃⟩ := f₃
    obtain rfl : x₁ = y₁ := h₁
    obtain rfl : x₂ = y₂ := h₂
    obtain rfl : x₃ = y₃ := h₃
    refine Hom.ext ?_
    change a + b + c + assocVal x₁ x₂ x₃ = assocVal x₁ x₂ x₃ + (a + (b + c))
    rw [add_comm, add_assoc a b c]
  leftUnitor_naturality f := Hom.ext ((add_zero _).trans (zero_add _).symm)
  rightUnitor_naturality f := Hom.ext ((add_zero _).trans (zero_add _).symm)
  pentagon w x y z := by
    refine Hom.ext ?_
    have key : ∀ w x y z : ZMod 2,
        assocVal w x y + (assocVal w (x + y) z + assocVal x y z) =
          assocVal (w + x) y z + assocVal w x (y + z) := by
      decide
    exact key w.deg x.deg y.deg z.deg
  triangle x y := by
    refine Hom.ext ?_
    have key : ∀ x y : ZMod 2, assocVal x 0 y + 0 = 0 := by decide
    exact key x.deg y.deg

/-- The associator of the semion with itself is `2`: it is not the identity of values. -/
theorem val_associator_s : (α_ s s s).hom.val = 2 := rfl

/-- The semion category is a braided monoidal category: the braiding has the value `braidVal`. -/
instance : BraidedCategory Semion where
  braiding x y := isoOfVal (add_comm x.deg y.deg) (braidVal x.deg y.deg)
  braiding_naturality_right x {y z} f := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨z⟩ := z
    obtain ⟨a, h⟩ := f
    obtain rfl : y = z := h
    exact Hom.ext (add_comm _ _)
  braiding_naturality_left {x y} f z := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨z⟩ := z
    obtain ⟨a, h⟩ := f
    obtain rfl : x = y := h
    exact Hom.ext (add_comm _ _)
  hexagon_forward x y z := by
    refine Hom.ext ?_
    have key : ∀ x y z : ZMod 2,
        assocVal x y z + (braidVal x (y + z) + assocVal y z x) =
          braidVal x y + (assocVal y x z + braidVal x z) := by
      decide
    exact key x.deg y.deg z.deg
  hexagon_reverse x y z := by
    refine Hom.ext ?_
    have key : ∀ x y z : ZMod 2,
        -assocVal x y z + (braidVal (x + y) z + -assocVal z x y) =
          braidVal y z + (-assocVal x z y + braidVal x z) := by
      decide
    exact key x.deg y.deg z.deg

/-- The value of the braiding. -/
@[simp]
theorem val_braiding_hom (x y : Semion) : (β_ x y).hom.val = braidVal x.deg y.deg := rfl

/-- The braiding of the semion with itself is `1`. -/
theorem val_braiding_s : (β_ s s).hom.val = 1 := rfl

/-- The double braiding of the semion with itself is `2`, not the identity. -/
theorem val_braiding_sq : ((β_ s s).hom ≫ (β_ s s).hom).val = 2 := rfl

/-- The twist of the semion category: the natural automorphism of the identity functor with
value `1` on the semion and `0` on the unit. -/
def twist : 𝟭 Semion ≅ 𝟭 Semion :=
  NatIso.ofComponents (fun x => isoOfVal rfl (twistVal x.deg)) (by
    rintro ⟨x⟩ ⟨x'⟩ ⟨a, hx⟩
    obtain rfl : x = x' := hx
    exact Hom.ext (add_comm _ _))

/-- The value of the twist. -/
@[simp]
theorem val_twist_hom_app (x : Semion) : (twist.hom.app x).val = twistVal x.deg := rfl

/-- The twist of the semion is `1`, not the identity. -/
theorem val_twist_s : (twist.hom.app s).val = 1 := rfl

/-- The balance equation: the twist of a tensor product is the tensor product of the twists
followed by the double braiding. -/
theorem twist_tensor (x y : Semion) :
    twist.hom.app (x ⊗ y) =
      (twist.hom.app x ⊗ₘ twist.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom := by
  refine Hom.ext ?_
  have key : ∀ x y : ZMod 2,
      twistVal (x + y) = twistVal x + twistVal y + (braidVal x y + braidVal y x) := by
    decide
  exact key x.deg y.deg

/-- The twist of the unit object is the identity. -/
theorem twist_unit : twist.hom.app (𝟙_ Semion) = 𝟙 (𝟙_ Semion) :=
  Hom.ext rfl

/-- The braiding of the semion category needs its associator: a function `c` which is additive
in its second variable, as the first hexagon equation demands of a braiding for a zero
associator, has `2 c(1, 1) = 0`, and the braiding of the semion has `2 · 1 ≠ 0`. -/
theorem two_mul_eq_zero_of_additive (c : ZMod 2 → ZMod 2 → ZMod 4)
    (h : ∀ x y z : ZMod 2, c x (y + z) = c x y + c x z) : 2 * c 1 1 = 0 := by
  have h0 : c 1 0 = 0 := by
    have := h 1 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have h1 := h 1 1 1
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, h0] at h1
  rw [two_mul]
  exact h1.symm

end Semion

end CategoryTheory
