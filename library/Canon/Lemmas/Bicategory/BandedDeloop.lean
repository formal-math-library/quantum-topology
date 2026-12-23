import Canon.CategoryTheory.Bicategory.Monoidal.Gray
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum.Basic

/-!
# The banded delooping of a commutative monoid

Let `p` be an additive map from a commutative monoid `A` to a commutative monoid `G`, and let `K`
be a commutative monoid.  There is a strict 2-category with one object, whose 1-morphisms are the
elements of `A`, composed by addition, and whose 2-morphisms between two elements with the same
image under `p` (the same band) are the elements of `K`, composed by multiplication in both
directions; there are no 2-morphisms between elements of different bands.  For `p` the identity
only a 1-morphism has 2-morphisms to itself, and for `p = 0` any two 1-morphisms are isomorphic.

A function `c` of two elements of `A` with values in the units of `K` which turns sums in each
argument into products and depends only on the bands of its arguments makes this 2-category a
Gray monoid, with the identity tensor functors and the interchange isomorphism `c a b` of `a` and
`b`.

## Main definitions

* `BandedDeloop.Obj p K`, `BandedDeloop.Hom`, `BandedDeloop.Hom₂`: the object, the 1-morphisms
  and the 2-morphisms.
* `BandedDeloop.hom`, `BandedDeloop.cell`: the 1-morphism of an element of `A` and the
  2-morphism of an element of `K`.
* `BandedDeloop.gray c hl hr h₁ h₂`: the Gray monoid.
* `BandedDeloop.pow`: the bicharacter `(m, n) ↦ 2 ^ (m * n)` of the integers with values in the
  rational numbers.
* `BandedDeloop.powFst`: the bicharacter `((m, m'), (n, n')) ↦ 2 ^ (m * n)` of pairs of
  integers, which depends only on the first components.
-/

open CategoryTheory Bicategory

namespace BandedDeloop

variable {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K] {p : A →+ G}

/-- The only object of the banded delooping. -/
structure Obj (p : A →+ G) (K : Type) : Type where

/-- A 1-morphism of the banded delooping: an element of `A`. -/
@[ext]
structure Hom (x y : Obj p K) : Type where
  /-- The element of `A`. -/
  val : A

/-- A 2-morphism between two 1-morphisms in the same band: an element of `K`. -/
@[ext]
structure Hom₂ {x y : Obj p K} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K
  eq : p f.val = p g.val

/-- The category of the 1-morphisms between two objects: identities are `1` and composition is
multiplication in `K`. -/
instance (x y : Obj p K) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1, rfl⟩
  comp η θ := ⟨η.val * θ.val, η.eq.trans θ.eq⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

/-- The identity 2-morphism has the element `1` of `K`. -/
@[simp]
theorem id_val {x y : Obj p K} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_val {x y : Obj p K} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1` of `K`. -/
@[simp]
theorem eqToHom_val {x y : Obj p K} {f g : Hom x y} (h : f = g) : (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The composite of two 1-morphisms: the sum. -/
def Hom.comp {x y z : Obj p K} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val + g.val⟩

/-- The identity 1-morphism: zero. -/
def Hom.id (x : Obj p K) : Hom x x :=
  ⟨0⟩

/-- Whiskering on the left keeps the element of `K`. -/
def whiskerL {x y z : Obj p K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  ⟨η.val, by
    change p (f.val + g.val) = p (f.val + h.val)
    rw [map_add, map_add, η.eq]⟩

/-- Whiskering on the right keeps the element of `K`. -/
def whiskerR {x y z : Obj p K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) : f.comp h ⟶ g.comp h :=
  ⟨η.val, by
    change p (f.val + h.val) = p (g.val + h.val)
    rw [map_add, map_add, η.eq]⟩

/-- The element of a 2-morphism whiskered on the left. -/
@[simp]
theorem whiskerL_val {x y z : Obj p K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

/-- The element of a 2-morphism whiskered on the right. -/
@[simp]
theorem whiskerR_val {x y z : Obj p K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

omit [CommMonoid K] in
/-- Composition of 1-morphisms is associative. -/
theorem Hom.assoc {w x y z : Obj p K} (f : Hom w x) (g : Hom x y) (h : Hom y z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext (add_assoc _ _ _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a left unit for composition. -/
theorem Hom.id_comp {x y : Obj p K} (f : Hom x y) : (Hom.id x).comp f = f :=
  Hom.ext (zero_add _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a right unit for composition. -/
theorem Hom.comp_id {x y : Obj p K} (f : Hom x y) : f.comp (Hom.id y) = f :=
  Hom.ext (add_zero _)

/-- The banded delooping: 1-morphisms compose by addition in `A`, 2-morphisms by multiplication
in `K`, and the associator and the unitors are identities. -/
instance : Bicategory (Obj p K) where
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

/-- The banded delooping is a strict bicategory. -/
instance : Bicategory.Strict (Obj p K) where
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 1-morphism of an element of `A`. -/
def hom (p : A →+ G) (K : Type) [CommMonoid K] (a : A) : (⟨⟩ : Obj p K) ⟶ ⟨⟩ :=
  Hom.mk a

/-- The element of `A` of a 1-morphism. -/
def Hom.elt {x y : Obj p K} (f : x ⟶ y) : A :=
  Hom.val f

/-- The element of `K` of a 2-morphism. -/
def Hom₂.elt {x y : Obj p K} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- The 2-morphism of an element of `K` between two 1-morphisms in the same band. -/
def cell {x y : Obj p K} {f g : x ⟶ y} (k : K) (h : p (Hom.elt f) = p (Hom.elt g)) : f ⟶ g :=
  Hom₂.mk k h

/-- Two 1-morphisms with the same element of `A` are equal. -/
theorem hom_ext {x y : Obj p K} {f g : x ⟶ y} (h : Hom.elt f = Hom.elt g) : f = g :=
  Hom.ext h

/-- Two 2-morphisms between the same 1-morphisms with the same element of `K` are equal. -/
theorem elt_injective {x y : Obj p K} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Hom₂.elt η = Hom₂.elt θ) :
    η = θ :=
  Hom₂.ext h

/-- There is a 2-morphism between two 1-morphisms only if they lie in the same band. -/
theorem band_eq_of_hom₂ {x y : Obj p K} {f g : x ⟶ y} (η : f ⟶ g) :
    p (Hom.elt f) = p (Hom.elt g) :=
  Hom₂.eq η

/-- 1-morphisms which are equal, between possibly different names of the object, have the same
element of `A`. -/
theorem elt₁_eq_of_heq {x y x' y' : Obj p K} {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f f') :
    Hom.elt f = Hom.elt f' :=
  congrArg Hom.elt (eq_of_heq h)

/-- 2-morphisms which are equal, between 1-morphisms with the same elements, have the same
element of `K`. -/
theorem elt_eq_of_heq {x y x' y' : Obj p K} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : Hom.elt f = Hom.elt f') (hg : Hom.elt g = Hom.elt g') {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : HEq η θ) : Hom₂.elt η = Hom₂.elt θ := by
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  rw [eq_of_heq h]

/-- The element of the 1-morphism `hom p K a` is `a`. -/
@[simp]
theorem hom_elt (a : A) : Hom.elt (hom p K a) = a :=
  rfl

/-- The element of a composite of 1-morphisms is the sum of their elements. -/
@[simp]
theorem comp_elt₁ {x y z : Obj p K} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.elt (f ≫ g) = Hom.elt f + Hom.elt g :=
  rfl

/-- The element of an identity 1-morphism is `0`. -/
@[simp]
theorem id_elt₁ (x : Obj p K) : Hom.elt (𝟙 x) = 0 :=
  rfl

/-- The element of the 2-morphism `cell k h` is `k`. -/
@[simp]
theorem cell_elt {x y : Obj p K} {f g : x ⟶ y} (k : K) (h : p (Hom.elt f) = p (Hom.elt g)) :
    Hom₂.elt (cell k h : f ⟶ g) = k :=
  rfl

/-- The element of an identity 2-morphism is `1`. -/
@[simp]
theorem id_elt {x y : Obj p K} (f : x ⟶ y) : Hom₂.elt (𝟙 f) = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_elt {x y : Obj p K} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.elt (η ≫ θ) = Hom₂.elt η * Hom₂.elt θ :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1`. -/
@[simp]
theorem eqToHom_elt {x y : Obj p K} {f g : x ⟶ y} (h : f = g) : Hom₂.elt (eqToHom h) = 1 :=
  eqToHom_val h

/-- Whiskering on the left by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerLeft_elt {x y z : Obj p K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    Hom₂.elt (f ◁ η) = Hom₂.elt η :=
  rfl

/-- Whiskering on the right by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerRight_elt {x y z : Obj p K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    Hom₂.elt (η ▷ h) = Hom₂.elt η :=
  rfl

/-- The associator has the element `1`. -/
@[simp]
theorem associator_hom_elt {w x y z : Obj p K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).hom = 1 :=
  eqToHom_val (Hom.assoc f g h)

/-- The inverse of the associator has the element `1`. -/
@[simp]
theorem associator_inv_elt {w x y z : Obj p K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).inv = 1 :=
  eqToHom_val (Hom.assoc f g h).symm

/-- The left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_hom_elt {x y : Obj p K} (f : x ⟶ y) : Hom₂.elt (λ_ f).hom = 1 :=
  eqToHom_val (Hom.id_comp f)

/-- The inverse of the left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_inv_elt {x y : Obj p K} (f : x ⟶ y) : Hom₂.elt (λ_ f).inv = 1 :=
  eqToHom_val (Hom.id_comp f).symm

/-- The right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_hom_elt {x y : Obj p K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).hom = 1 :=
  eqToHom_val (Hom.comp_id f)

/-- The inverse of the right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_inv_elt {x y : Obj p K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).inv = 1 :=
  eqToHom_val (Hom.comp_id f).symm

/-- 2-morphisms with the same element of `K`, between 1-morphisms with the same elements of
`A`, are equal. -/
theorem heq_of_elt_eq {x y x' y' : Obj p K} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : Hom.elt f = Hom.elt f') (hg : Hom.elt g = Hom.elt g') {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : Hom₂.elt η = Hom₂.elt θ) : HEq η θ := by
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  exact heq_of_eq (elt_injective h)

/-- The elements of the two 2-morphisms of a 2-isomorphism multiply to `1`. -/
theorem hom_elt_mul_inv_elt {x y : Obj p K} {f g : x ⟶ y} (e : f ≅ g) :
    Hom₂.elt e.hom * Hom₂.elt e.inv = 1 :=
  congrArg Hom₂.elt e.hom_inv_id

/-- The invertible 2-morphism of a unit of `K` between two 1-morphisms in the same band. -/
def isoOfUnit {x y : Obj p K} {f g : x ⟶ y} (k : Kˣ) (h : p (Hom.elt f) = p (Hom.elt g)) :
    f ≅ g where
  hom := cell k h
  inv := cell (k⁻¹ : Kˣ) h.symm
  hom_inv_id := elt_injective (by simp)
  inv_hom_id := elt_injective (by simp)

/-- The forward 2-morphism of `isoOfUnit k h` has the element `k`. -/
@[simp]
theorem isoOfUnit_hom_elt {x y : Obj p K} {f g : x ⟶ y} (k : Kˣ)
    (h : p (Hom.elt f) = p (Hom.elt g)) : Hom₂.elt (isoOfUnit k h : f ≅ g).hom = k :=
  rfl

/-- The inverse 2-morphism of `isoOfUnit k h` has the element `k⁻¹`. -/
@[simp]
theorem isoOfUnit_inv_elt {x y : Obj p K} {f g : x ⟶ y} (k : Kˣ)
    (h : p (Hom.elt f) = p (Hom.elt g)) :
    Hom₂.elt (isoOfUnit k h : f ≅ g).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- The Gray monoid of a bicharacter `c` that depends only on the bands of its arguments: the
interchange isomorphism of `a` and `b` is `c a b`. -/
def gray (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') (h₁ : ∀ a a' b, p a = p a' → c a b = c a' b)
    (h₂ : ∀ a b b', p b = p b' → c a b = c a b') : GrayMonoid (Obj p K) where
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
  interchange f g := isoOfUnit (c (Hom.elt f) (Hom.elt g))
    (congrArg p (add_comm (Hom.elt f) (Hom.elt g)))
  interchange_naturality_left {_ _ _ _ f f'} η g := elt_injective (by
    change Hom₂.elt η * (c (Hom.elt f') (Hom.elt g) : K) =
      (c (Hom.elt f) (Hom.elt g) : K) * Hom₂.elt η
    rw [h₁ _ _ _ (band_eq_of_hom₂ η), mul_comm])
  interchange_naturality_right {_ _ _ _} f {g g'} θ := elt_injective (by
    change Hom₂.elt θ * (c (Hom.elt f) (Hom.elt g') : K) =
      (c (Hom.elt f) (Hom.elt g) : K) * Hom₂.elt θ
    rw [h₂ _ _ _ (band_eq_of_hom₂ θ), mul_comm])
  interchange_comp_left f f' g := elt_injective (by
    simp only [hl, comp_elt₁, comp_elt, eqToHom_elt, associator_hom_elt, associator_inv_elt,
      whiskerLeft_elt, whiskerRight_elt, isoOfUnit_hom_elt, one_mul, mul_one]
    exact (Units.val_mul _ _).trans (mul_comm _ _))
  interchange_comp_right f g g' := elt_injective (by
    simp only [hr, comp_elt₁, comp_elt, eqToHom_elt, associator_hom_elt, associator_inv_elt,
      whiskerLeft_elt, whiskerRight_elt, isoOfUnit_hom_elt, one_mul, mul_one]
    exact Units.val_mul _ _)
  leftTensor_interchange := by intros; exact HEq.rfl
  rightTensor_interchange := by intros; exact HEq.rfl
  interchange_middle := by intros; exact HEq.rfl

/-- The interchange isomorphism of the Gray monoid at `f` and `g` has the element
`c (Hom.elt f) (Hom.elt g)`. -/
@[simp]
theorem gray_interchange_hom_elt (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') (h₁ : ∀ a a' b, p a = p a' → c a b = c a' b)
    (h₂ : ∀ a b b', p b = p b' → c a b = c a b') {x x' y y' : Obj p K} (f : x ⟶ x')
    (g : y ⟶ y') :
    Hom₂.elt ((gray c hl hr h₁ h₂).interchange f g).hom = c (Hom.elt f) (Hom.elt g) :=
  rfl

/-- The inverse of the interchange isomorphism of the Gray monoid at `f` and `g` has the element
`(c (Hom.elt f) (Hom.elt g))⁻¹`. -/
@[simp]
theorem gray_interchange_inv_elt (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
    (hr : ∀ a b b', c a (b + b') = c a b * c a b') (h₁ : ∀ a a' b, p a = p a' → c a b = c a' b)
    (h₂ : ∀ a b b', p b = p b' → c a b = c a b') {x x' y y' : Obj p K} (f : x ⟶ x')
    (g : y ⟶ y') :
    Hom₂.elt ((gray c hl hr h₁ h₂).interchange f g).inv =
      ((c (Hom.elt f) (Hom.elt g))⁻¹ : Kˣ) :=
  rfl

/-- The bicharacter `(m, n) ↦ 2 ^ (m * n)` of the integers with values in the nonzero rational
numbers. -/
def pow (m n : ℤ) : ℚˣ :=
  Units.mk0 (2 : ℚ) (by norm_num) ^ (m * n)

/-- The function `pow` turns sums in its first argument into products. -/
theorem pow_add_left (a a' b : ℤ) : pow (a + a') b = pow a b * pow a' b := by
  simp [pow, add_mul, zpow_add]

/-- The function `pow` turns sums in its second argument into products. -/
theorem pow_add_right (a b b' : ℤ) : pow a (b + b') = pow a b * pow a b' := by
  simp [pow, mul_add, zpow_add]

/-- The value of `pow` at `(1, 1)` is the rational number `2`. -/
@[simp]
theorem pow_one_one : ((pow 1 1 : ℚˣ) : ℚ) = 2 := by
  simp [pow]

/-- The bicharacter `((m, m'), (n, n')) ↦ 2 ^ (m * n)` of pairs of integers. -/
def powFst (a b : ℤ × ℤ) : ℚˣ :=
  pow a.1 b.1

/-- The function `powFst` turns sums in its first argument into products. -/
theorem powFst_add_left (a a' b : ℤ × ℤ) : powFst (a + a') b = powFst a b * powFst a' b :=
  pow_add_left _ _ _

/-- The function `powFst` turns sums in its second argument into products. -/
theorem powFst_add_right (a b b' : ℤ × ℤ) : powFst a (b + b') = powFst a b * powFst a b' :=
  pow_add_right _ _ _

/-- The function `powFst` depends only on the first component of its first argument. -/
theorem powFst_congr_left (a a' b : ℤ × ℤ) (h : AddMonoidHom.fst ℤ ℤ a = AddMonoidHom.fst ℤ ℤ a') :
    powFst a b = powFst a' b := by
  change a.1 = a'.1 at h
  rw [powFst, powFst, h]

/-- The function `powFst` depends only on the first component of its second argument. -/
theorem powFst_congr_right (a b b' : ℤ × ℤ)
    (h : AddMonoidHom.fst ℤ ℤ b = AddMonoidHom.fst ℤ ℤ b') : powFst a b = powFst a b' := by
  change b.1 = b'.1 at h
  rw [powFst, powFst, h]

end BandedDeloop
