/-
Small bicategories used as test cases.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Three small bicategories with preadditive categories of 1-morphisms

* `RingBicat R`, for a commutative ring `R`: one object, one 1-morphism, and the elements of
  `R` as 2-morphisms; vertical and horizontal composition are both the multiplication of `R`.
* `PowBicat R p q`: one object, the natural numbers as 1-morphisms (composed by addition), and
  whiskering on the two sides by `n` given by the power maps with exponents `(p + 1) ^ n` and
  `(q + 1) ^ n`; whiskering is additive only for `p = 0`, respectively `q = 0`.
* `ArrowBicat R`: two objects, one 1-morphism between any two of them except from the second
  to the first, where there is none, and the elements of `R` as 2-morphisms.

They serve as test cases for notions on bicategories and depend on Mathlib only.
-/

namespace CategoryTheory.Bicategory

universe u

/-- The type with one element, the object of the one-object bicategory of a ring `R`. -/
structure RingBicat (R : Type u) : Type where

namespace RingBicat

variable {R : Type u}

/-- The type with one element, the 1-morphism of the one-object bicategory of a ring `R`. -/
structure Hom (a b : RingBicat R) : Type where

variable [CommRing R]

/-- The category with one object and the elements of `R` as morphisms, composition being the
multiplication of `R`. -/
instance homCategory (a b : RingBicat R) : Category.{u} (Hom a b) where
  Hom _ _ := R
  id _ := (1 : R)
  comp x y := (x * y : R)
  id_comp x := one_mul (x : R)
  comp_id x := mul_one (x : R)
  assoc x y z := mul_assoc (x : R) y z

/-- The one-object bicategory of a commutative ring `R`: whiskering does nothing, and the
associativity and unit constraints are identities. -/
instance bicategory : Bicategory.{u, 0} (RingBicat R) where
  Hom a b := Hom a b
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory a b := RingBicat.homCategory a b
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  comp_whiskerLeft _ _ _ _ η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whiskerRight_comp η _ _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_assoc _ _ _ η _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_exchange η θ := mul_comm (θ : R) η
  pentagon _ _ _ _ := congrArg (fun x : R => 1 * x) (mul_one (1 : R))
  triangle _ _ := mul_one (1 : R)

/-- The object of the one-object bicategory of `R`. -/
def star (R : Type u) : RingBicat R :=
  ⟨⟩

/-- The 1-morphism of the one-object bicategory of `R`. -/
def one (R : Type u) [CommRing R] : star R ⟶ star R :=
  ⟨⟩

/-- An element of `R` as a 2-morphism of the one-object bicategory of `R`. -/
def cell (r : R) : one R ⟶ one R :=
  r

/-- The 2-morphisms between two 1-morphisms of the one-object bicategory of `R` form the
additive group of `R`. -/
instance homGroup {a b : RingBicat R} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (inferInstance : AddCommGroup R)

/-- The categories of 1-morphisms of the one-object bicategory of `R` are preadditive. -/
instance homPreadditive (a b : RingBicat R) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ x y z := add_mul (x : R) y z
  comp_add _ _ _ x y z := mul_add (x : R) y z

end RingBicat

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe u

/-- The type with one element, the object of the bicategory `PowBicat R p q`. -/
structure PowBicat (R : Type u) (p q : ℕ) : Type where

namespace PowBicat

variable {R : Type u} {p q : ℕ}

/-- The 1-morphisms of `PowBicat R p q`: natural numbers. -/
structure Hom (a b : PowBicat R p q) : Type where
  /-- The natural number. -/
  n : ℕ

variable [CommRing R]

/-- The 2-morphisms from `m` to `n`: the elements of `R` that vanish unless `m = n`. -/
def cells (R : Type u) [CommRing R] (m n : ℕ) : AddSubgroup R where
  carrier := {r | m ≠ n → r = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun hx hy h => by rw [hx h, hy h, add_zero]
  neg_mem' := fun hx h => by rw [hx h, neg_zero]

/-- The category of 1-morphisms of `PowBicat R p q`. -/
instance homCategory (a b : PowBicat R p q) : Category.{u} (Hom a b) where
  Hom f g := cells R f.n g.n
  id f := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.1 * y.1, fun hne => by
    by_cases h1 : f.n = g.n
    · rw [y.2 (fun h2 => hne (h1.trans h2)), mul_zero]
    · rw [x.2 h1, zero_mul]⟩
  id_comp x := Subtype.ext (one_mul x.1)
  comp_id x := Subtype.ext (mul_one x.1)
  assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

/-- The element `1` as an isomorphism between two equal natural numbers. -/
def oneIso {a b : PowBicat R p q} (f g : Hom a b) (h : f.n = g.n) : f ≅ g where
  hom := ⟨1, fun hne => absurd h hne⟩
  inv := ⟨1, fun hne => absurd h.symm hne⟩
  hom_inv_id := Subtype.ext (one_mul 1)
  inv_hom_id := Subtype.ext (one_mul 1)

/-- The bicategory `PowBicat R p q`. -/
instance bicategory : Bicategory.{u, 0} (PowBicat R p q) where
  Hom a b := Hom a b
  id _ := ⟨0⟩
  comp f g := ⟨f.n + g.n⟩
  homCategory a b := PowBicat.homCategory a b
  whiskerLeft f g h η := ⟨η.1 ^ ((p + 1) ^ f.n), fun hne => by
    have h0 : η.1 = 0 := η.2 fun h1 => hne (congrArg (f.n + ·) h1)
    rw [h0, zero_pow (pow_ne_zero _ (Nat.succ_ne_zero p))]⟩
  whiskerRight {_ _ _ f g} η h := ⟨η.1 ^ ((q + 1) ^ h.n), fun hne => by
    have h0 : η.1 = 0 := η.2 fun h1 => hne (congrArg (· + h.n) h1)
    rw [h0, zero_pow (pow_ne_zero _ (Nat.succ_ne_zero q))]⟩
  associator f g h := oneIso _ _ (Nat.add_assoc f.n g.n h.n)
  leftUnitor f := oneIso _ _ (Nat.zero_add f.n)
  rightUnitor f := oneIso _ _ (Nat.add_zero f.n)
  whiskerLeft_id f g := Subtype.ext (one_pow _)
  whiskerLeft_comp f _ _ _ η θ := Subtype.ext (mul_pow η.1 θ.1 _)
  id_whiskerLeft η := Subtype.ext (by
    show η.1 ^ ((p + 1) ^ 0) = 1 * (η.1 * 1)
    rw [pow_zero, pow_one, one_mul, mul_one])
  comp_whiskerLeft f g _ _ η := Subtype.ext (by
    show η.1 ^ ((p + 1) ^ (f.n + g.n)) = 1 * ((η.1 ^ ((p + 1) ^ g.n)) ^ ((p + 1) ^ f.n) * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add, Nat.add_comm g.n f.n])
  id_whiskerRight f g := Subtype.ext (one_pow _)
  comp_whiskerRight η θ i := Subtype.ext (mul_pow η.1 θ.1 _)
  whiskerRight_id η := Subtype.ext (by
    show η.1 ^ ((q + 1) ^ 0) = 1 * (η.1 * 1)
    rw [pow_zero, pow_one, one_mul, mul_one])
  whiskerRight_comp η g h := Subtype.ext (by
    show η.1 ^ ((q + 1) ^ (g.n + h.n)) = 1 * ((η.1 ^ ((q + 1) ^ g.n)) ^ ((q + 1) ^ h.n) * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_add])
  whisker_assoc f _ _ η h := Subtype.ext (by
    show (η.1 ^ ((p + 1) ^ f.n)) ^ ((q + 1) ^ h.n) =
      1 * ((η.1 ^ ((q + 1) ^ h.n)) ^ ((p + 1) ^ f.n) * 1)
    rw [one_mul, mul_one, ← pow_mul, ← pow_mul, Nat.mul_comm])
  whisker_exchange {_ _ _ f g h i} η θ := Subtype.ext (by
    show θ.1 ^ ((p + 1) ^ f.n) * η.1 ^ ((q + 1) ^ i.n) =
      η.1 ^ ((q + 1) ^ h.n) * θ.1 ^ ((p + 1) ^ g.n)
    by_cases h1 : f.n = g.n
    · by_cases h2 : h.n = i.n
      · rw [show (p + 1) ^ f.n = (p + 1) ^ g.n from congrArg _ h1,
          show (q + 1) ^ h.n = (q + 1) ^ i.n from congrArg _ h2, mul_comm]
      · rw [θ.2 h2, zero_pow (pow_ne_zero _ (Nat.succ_ne_zero p)),
          zero_pow (pow_ne_zero _ (Nat.succ_ne_zero p)), zero_mul, mul_zero]
    · rw [η.2 h1, zero_pow (pow_ne_zero _ (Nat.succ_ne_zero q)),
        zero_pow (pow_ne_zero _ (Nat.succ_ne_zero q)), zero_mul, mul_zero])
  pentagon f g h i := Subtype.ext (by
    show (1 : R) ^ ((q + 1) ^ i.n) * (1 * (1 : R) ^ ((p + 1) ^ f.n)) = 1 * 1
    rw [one_pow, one_pow, mul_one, mul_one])
  triangle f g := Subtype.ext (by
    show (1 : R) * (1 : R) ^ ((p + 1) ^ f.n) = (1 : R) ^ ((q + 1) ^ g.n)
    rw [one_pow, one_pow, one_mul])

/-- The object of `PowBicat R p q`. -/
def star (R : Type u) (p q : ℕ) : PowBicat R p q :=
  ⟨⟩

/-- The natural number `n` as a 1-morphism of `PowBicat R p q`. -/
def num (R : Type u) [CommRing R] (p q n : ℕ) : star R p q ⟶ star R p q :=
  ⟨n⟩

/-- An element of `R` as a 2-endomorphism of the 1-morphism `n`. -/
def cell (p q n : ℕ) (r : R) : num R p q n ⟶ num R p q n :=
  ⟨r, fun h => absurd rfl h⟩

/-- The 2-morphisms between two 1-morphisms form an additive group. -/
instance homGroup {a b : PowBicat R p q} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  AddSubgroup.toAddCommGroup (cells R f.n g.n)

/-- The categories of 1-morphisms of `PowBicat R p q` are preadditive. -/
instance homPreadditive (a b : PowBicat R p q) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  comp_add _ _ _ x y z := Subtype.ext (mul_add x.1 y.1 z.1)

end PowBicat

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe u

/-- The two objects of the bicategory `ArrowBicat R`: the first one, for `false`, and the second
one, for `true`. -/
structure ArrowBicat (R : Type u) : Type where
  /-- Whether the object is the second one. -/
  isSecond : Bool

namespace ArrowBicat

variable {R : Type u}

/-- The 1-morphisms of `ArrowBicat R`: exactly one from `a` to `b`, except that there is none
from the second object to the first. -/
structure Hom (a b : ArrowBicat R) : Type where
  /-- A 1-morphism out of the second object ends at the second object. -/
  imp : a.isSecond = true → b.isSecond = true

variable [CommRing R]

/-- The category with the elements of `R` as morphisms between any two objects, composition
being the multiplication of `R`. -/
instance homCategory (a b : ArrowBicat R) : Category.{u} (Hom a b) where
  Hom _ _ := R
  id _ := (1 : R)
  comp x y := (x * y : R)
  id_comp x := one_mul (x : R)
  comp_id x := mul_one (x : R)
  assoc x y z := mul_assoc (x : R) y z

/-- The bicategory `ArrowBicat R` of a commutative ring `R`: two objects, a single 1-morphism
from `a` to `b` unless `a` is the second object and `b` the first, and the elements of `R` as
2-morphisms; whiskering does nothing, and the associativity and unit constraints are
identities. -/
instance bicategory : Bicategory.{u, 0} (ArrowBicat R) where
  Hom a b := Hom a b
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.imp (f.imp h)⟩
  homCategory a b := ArrowBicat.homCategory a b
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  comp_whiskerLeft _ _ _ _ η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whiskerRight_comp η _ _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_assoc _ _ _ η _ := ((one_mul (η * 1 : R)).trans (mul_one (η : R))).symm
  whisker_exchange η θ := mul_comm (θ : R) η
  pentagon _ _ _ _ := congrArg (fun x : R => 1 * x) (mul_one (1 : R))
  triangle _ _ := mul_one (1 : R)

/-- The first object of `ArrowBicat R`. -/
def src (R : Type u) : ArrowBicat R :=
  ⟨false⟩

/-- The second object of `ArrowBicat R`. -/
def tgt (R : Type u) : ArrowBicat R :=
  ⟨true⟩

/-- The 1-morphism of `ArrowBicat R` from the first object to the second. -/
def arrow (R : Type u) [CommRing R] : src R ⟶ tgt R :=
  ⟨fun _ => rfl⟩

/-- There is no 1-morphism of `ArrowBicat R` from the second object to the first. -/
instance isEmpty_tgt_src (R : Type u) [CommRing R] : IsEmpty (tgt R ⟶ src R) :=
  ⟨fun f => Bool.noConfusion (f.imp rfl)⟩

/-- An element of `R` as a 2-endomorphism of the 1-morphism from the first object to the
second. -/
def cell (r : R) : arrow R ⟶ arrow R :=
  r

/-- The 2-morphisms between two 1-morphisms of `ArrowBicat R` form the additive group of
`R`. -/
instance homGroup {a b : ArrowBicat R} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (inferInstance : AddCommGroup R)

/-- The categories of 1-morphisms of `ArrowBicat R` are preadditive. -/
instance homPreadditive (a b : ArrowBicat R) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ x y z := add_mul (x : R) y z
  comp_add _ _ _ x y z := mul_add (x : R) y z

end ArrowBicat

end CategoryTheory.Bicategory
