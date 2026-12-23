import Canon.CategoryTheory.Bicategory.Monoidal.Gray
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum.Basic

/-!
# The Gray monoid of a bicharacter

Let `A` be an additive commutative monoid, `K` a commutative monoid and `c` a function of two
elements of `A` with values in the units of `K` which turns sums in each argument into products
(a bicharacter).  There is a 2-category with one object, whose 1-morphisms are the elements of
`A`, composed by addition, and whose 2-morphisms between two equal elements are the elements of
`K`, composed by multiplication in both directions; there are no 2-morphisms between different
elements.  It is a Gray monoid with the only possible tensor product of objects and the identity
tensor functors, whose interchange isomorphism of `a` and `b` is `c a b`.

## Main definitions

* `BicharacterGray.Obj c`, `BicharacterGray.Hom`, `BicharacterGray.Hom₂`: the object, the
  1-morphisms and the 2-morphisms.
* `BicharacterGray.gray c hl hr`: the Gray monoid.
* `BicharacterGray.twoPow`: the bicharacter `(m, n) ↦ 2 ^ (m * n)` of the integers with values
  in the rational numbers.
* `BicharacterGray.sign`: the bicharacter `(m, n) ↦ (-1) ^ (m * n)` of the integers with values
  in the integers.
-/

open CategoryTheory Bicategory

namespace BicharacterGray

variable {A K : Type} [CommMonoid K] {c : A → A → Kˣ}

/-- The only object of the 2-category of the function `c`. -/
structure Obj (c : A → A → Kˣ) : Type where

/-- A 1-morphism of the 2-category of the function `c`: an element of `A`. -/
@[ext]
structure Hom (x y : Obj c) : Type where
  /-- The element of `A`. -/
  val : A

/-- A 2-morphism between two 1-morphisms with the same element of `A`: an element of `K`. -/
@[ext]
structure Hom₂ {x y : Obj c} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K
  eq : f.val = g.val

/-- The category of the 1-morphisms between two objects: identities are `1` and composition is
multiplication in `K`. -/
instance (x y : Obj c) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1, rfl⟩
  comp η θ := ⟨η.val * θ.val, η.eq.trans θ.eq⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

/-- The identity 2-morphism has the element `1` of `K`. -/
@[simp]
theorem id_val {x y : Obj c} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_val {x y : Obj c} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

/-- Two 2-morphisms between the same 1-morphisms with the same element of `K` are equal. -/
theorem hom₂_ext {x y : Obj c} {f g : Hom x y} {η θ : f ⟶ g} (h : η.val = θ.val) : η = θ :=
  Hom₂.ext h

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1` of `K`. -/
@[simp]
theorem eqToHom_val {x y : Obj c} {f g : Hom x y} (h : f = g) : (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The invertible 2-morphism of a unit of `K` between two 1-morphisms with the same element. -/
def isoOfUnit {x y : Obj c} {f g : Hom x y} (k : Kˣ) (h : f.val = g.val) : f ≅ g where
  hom := ⟨k, h⟩
  inv := ⟨(k⁻¹ : Kˣ), h.symm⟩
  hom_inv_id := Hom₂.ext (by simp)
  inv_hom_id := Hom₂.ext (by simp)

variable [AddCommMonoid A]

/-- The composite of two 1-morphisms: the sum. -/
def Hom.comp {x y z : Obj c} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val + g.val⟩

/-- The identity 1-morphism: zero. -/
def Hom.id (x : Obj c) : Hom x x :=
  ⟨0⟩

/-- Whiskering on the left keeps the element of `K`. -/
def whiskerL {x y z : Obj c} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  ⟨η.val, congrArg (f.val + ·) η.eq⟩

/-- Whiskering on the right keeps the element of `K`. -/
def whiskerR {x y z : Obj c} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) : f.comp h ⟶ g.comp h :=
  ⟨η.val, congrArg (· + h.val) η.eq⟩

/-- Whiskering on the left keeps the element of `K`. -/
@[simp]
theorem whiskerL_val {x y z : Obj c} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

/-- Whiskering on the right keeps the element of `K`. -/
@[simp]
theorem whiskerR_val {x y z : Obj c} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

/-- Composition of 1-morphisms is associative. -/
theorem Hom.assoc {w x y z : Obj c} (f : Hom w x) (g : Hom x y) (h : Hom y z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext (add_assoc _ _ _)

/-- The identity 1-morphism is a left unit for composition. -/
theorem Hom.id_comp {x y : Obj c} (f : Hom x y) : (Hom.id x).comp f = f :=
  Hom.ext (zero_add _)

/-- The identity 1-morphism is a right unit for composition. -/
theorem Hom.comp_id {x y : Obj c} (f : Hom x y) : f.comp (Hom.id y) = f :=
  Hom.ext (add_zero _)

/-- The bicategory of the function `c`: 1-morphisms compose by addition in `A`, 2-morphisms by
multiplication in `K`, and the associator and the unitors are identities. -/
instance : Bicategory (Obj c) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := eqToIso (Hom.assoc f g h)
  leftUnitor f := eqToIso (Hom.id_comp f)
  rightUnitor f := eqToIso (Hom.comp_id f)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  comp_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact Hom₂.ext (by simp)
  whiskerRight_comp := by intros; exact Hom₂.ext (by simp)
  whisker_assoc := by intros; exact Hom₂.ext (by simp)
  whisker_exchange := by intros; exact Hom₂.ext (mul_comm _ _)
  pentagon := by intros; exact Hom₂.ext (by simp)
  triangle := by intros; exact Hom₂.ext (by simp)

/-- The bicategory of the function `c` is strict. -/
instance : Bicategory.Strict (Obj c) where
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 1-morphism of an element of `A`. -/
def hom (c : A → A → Kˣ) (a : A) : (⟨⟩ : Obj c) ⟶ ⟨⟩ :=
  Hom.mk a

/-- The element of `A` of a 1-morphism. -/
def Hom.elt {x y : Obj c} (f : x ⟶ y) : A :=
  Hom.val f

/-- The element of `K` of a 2-morphism. -/
def Hom₂.elt {x y : Obj c} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- Two 2-morphisms between the same 1-morphisms with the same element of `K` are equal. -/
theorem elt_injective {x y : Obj c} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Hom₂.elt η = Hom₂.elt θ) :
    η = θ :=
  Hom₂.ext h

/-- The element of the 1-morphism `hom c a` is `a`. -/
@[simp]
theorem hom_elt (a : A) : Hom.elt (hom c a) = a :=
  rfl

/-- The element of a composite of 1-morphisms is the sum of their elements. -/
@[simp]
theorem comp_elt₁ {x y z : Obj c} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.elt (f ≫ g) = Hom.elt f + Hom.elt g :=
  rfl

/-- The element of an identity 1-morphism is `0`. -/
@[simp]
theorem id_elt₁ (x : Obj c) : Hom.elt (𝟙 x) = 0 :=
  rfl

/-- The element of an identity 2-morphism is `1`. -/
@[simp]
theorem id_elt {x y : Obj c} (f : x ⟶ y) : Hom₂.elt (𝟙 f) = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_elt {x y : Obj c} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.elt (η ≫ θ) = Hom₂.elt η * Hom₂.elt θ :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1`. -/
@[simp]
theorem eqToHom_elt {x y : Obj c} {f g : x ⟶ y} (h : f = g) : Hom₂.elt (eqToHom h) = 1 :=
  eqToHom_val h

/-- Whiskering on the left by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerLeft_elt {x y z : Obj c} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    Hom₂.elt (f ◁ η) = Hom₂.elt η :=
  rfl

/-- Whiskering on the right by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerRight_elt {x y z : Obj c} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    Hom₂.elt (η ▷ h) = Hom₂.elt η :=
  rfl

/-- The associator has the element `1`. -/
@[simp]
theorem associator_hom_elt {w x y z : Obj c} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).hom = 1 :=
  eqToHom_val (Hom.assoc f g h)

/-- The inverse of the associator has the element `1`. -/
@[simp]
theorem associator_inv_elt {w x y z : Obj c} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).inv = 1 :=
  eqToHom_val (Hom.assoc f g h).symm

/-- The forward 2-morphism of `isoOfUnit k h` has the element `k`. -/
@[simp]
theorem isoOfUnit_hom_elt {x y : Obj c} {f g : x ⟶ y} (k : Kˣ) (h : Hom.val f = Hom.val g) :
    Hom₂.elt (isoOfUnit k h).hom = k :=
  rfl

/-- The inverse 2-morphism of `isoOfUnit k h` has the element `k⁻¹`. -/
@[simp]
theorem isoOfUnit_inv_elt {x y : Obj c} {f g : x ⟶ y} (k : Kˣ) (h : Hom.val f = Hom.val g) :
    Hom₂.elt (isoOfUnit k h).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- There is a 2-morphism between two 1-morphisms only if they have the same element. -/
theorem elt_eq_of_hom₂ {x y : Obj c} {f g : x ⟶ y} (η : f ⟶ g) : Hom.elt f = Hom.elt g :=
  Hom₂.eq η

/-- The Gray monoid of a bicharacter `c`: the interchange isomorphism of `a` and `b` is
`c a b`. -/
def gray (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') : GrayMonoid (Obj c) where
  tensorObj _ _ := ⟨⟩
  tensorUnit := ⟨⟩
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  leftTensor _ {x y} := 𝟭 (x ⟶ y)
  rightTensor _ {x y} := 𝟭 (x ⟶ y)
  leftTensor_id := by intros; rfl
  leftTensor_comp := by intros; rfl
  rightTensor_id := by intros; rfl
  rightTensor_comp := by intros; rfl
  leftTensor_whiskerLeft := by intros; exact elt_injective (by simp)
  leftTensor_whiskerRight := by intros; exact elt_injective (by simp)
  rightTensor_whiskerLeft := by intros; exact elt_injective (by simp)
  rightTensor_whiskerRight := by intros; exact elt_injective (by simp)
  leftTensor_unit := by intros; exact HEq.rfl
  rightTensor_unit := by intros; exact HEq.rfl
  leftTensor_tensor := by intros; exact HEq.rfl
  rightTensor_tensor := by intros; exact HEq.rfl
  leftTensor_rightTensor := by intros; exact HEq.rfl
  interchange f g := isoOfUnit (c (Hom.elt f) (Hom.elt g)) (add_comm _ _)
  interchange_naturality_left {_ _ _ _ f f'} η g := elt_injective (by
    change Hom₂.elt η * (c (Hom.elt f') (Hom.elt g) : K) =
      (c (Hom.elt f) (Hom.elt g) : K) * Hom₂.elt η
    rw [elt_eq_of_hom₂ η, mul_comm])
  interchange_naturality_right {_ _ _ _} f {g g'} θ := elt_injective (by
    change Hom₂.elt θ * (c (Hom.elt f) (Hom.elt g') : K) =
      (c (Hom.elt f) (Hom.elt g) : K) * Hom₂.elt θ
    rw [elt_eq_of_hom₂ θ, mul_comm])
  interchange_comp_left f f' g := elt_injective (by
    simp only [hl, comp_elt₁, comp_elt, eqToHom_elt, associator_hom_elt, associator_inv_elt,
      whiskerLeft_elt, whiskerRight_elt, one_mul, mul_one]
    exact (Units.val_mul _ _).trans (mul_comm _ _))
  interchange_comp_right f g g' := elt_injective (by
    simp only [hr, comp_elt₁, comp_elt, eqToHom_elt, associator_hom_elt, associator_inv_elt,
      whiskerLeft_elt, whiskerRight_elt, one_mul, mul_one]
    exact Units.val_mul _ _)
  leftTensor_interchange := by intros; exact HEq.rfl
  rightTensor_interchange := by intros; exact HEq.rfl
  interchange_middle := by intros; exact HEq.rfl

/-- The interchange isomorphism of the Gray monoid at `f` and `g` has the element `c (Hom.elt f)
(Hom.elt g)`. -/
@[simp]
theorem gray_interchange_hom_elt (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') {x x' y y' : Obj c} (f : x ⟶ x')
    (g : y ⟶ y') :
    Hom₂.elt ((gray c hl hr).interchange f g).hom = c (Hom.elt f) (Hom.elt g) :=
  rfl

/-- The inverse of the interchange isomorphism of the Gray monoid at `f` and `g` has the element `(c
(Hom.elt f) (Hom.elt g))⁻¹`. -/
@[simp]
theorem gray_interchange_inv_elt (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') {x x' y y' : Obj c} (f : x ⟶ x')
    (g : y ⟶ y') :
    Hom₂.elt ((gray c hl hr).interchange f g).inv = ((c (Hom.elt f) (Hom.elt g))⁻¹ : Kˣ) :=
  rfl

/-- The bicharacter `(m, n) ↦ 2 ^ (m * n)` of the integers with values in the nonzero rational
numbers. -/
def twoPow (m n : ℤ) : ℚˣ :=
  Units.mk0 (2 : ℚ) (by norm_num) ^ (m * n)

/-- The function `twoPow` turns sums in its first argument into products. -/
theorem twoPow_add_left (a a' b : ℤ) : twoPow (a + a') b = twoPow a b * twoPow a' b := by
  simp [twoPow, add_mul, zpow_add]

/-- The function `twoPow` turns sums in its second argument into products. -/
theorem twoPow_add_right (a b b' : ℤ) : twoPow a (b + b') = twoPow a b * twoPow a b' := by
  simp [twoPow, mul_add, zpow_add]

/-- The value of `twoPow` at `(1, 1)` is the rational number `2`. -/
@[simp]
theorem twoPow_one_one : ((twoPow 1 1 : ℚˣ) : ℚ) = 2 := by
  simp [twoPow]

/-- The bicharacter `(m, n) ↦ (-1) ^ (m * n)` of the integers with values in the units of the
integers. -/
def sign (m n : ℤ) : ℤˣ :=
  (-1 : ℤˣ) ^ (m * n)

/-- The function `sign` turns sums in its first argument into products. -/
theorem sign_add_left (a a' b : ℤ) : sign (a + a') b = sign a b * sign a' b := by
  simp [sign, add_mul, zpow_add]

/-- The function `sign` turns sums in its second argument into products. -/
theorem sign_add_right (a b b' : ℤ) : sign a (b + b') = sign a b * sign a b' := by
  simp [sign, mul_add, zpow_add]

/-- The values of `sign` at `(a, b)` and at `(b, a)` multiply to `1`. -/
theorem sign_mul_sign_comm (a b : ℤ) : sign a b * sign b a = 1 := by
  rw [sign, sign, mul_comm b a, ← mul_zpow]
  simp

/-- The value of `sign` at `(1, 1)` is `-1`. -/
@[simp]
theorem sign_one_one : sign 1 1 = -1 := by
  simp [sign]

end BicharacterGray
