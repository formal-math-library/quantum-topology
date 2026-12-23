/-
The bicategory of an ordered monoid with coefficients in a commutative ring.
-/
import Canon.Bicategory.Preadditive
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The bicategory of an ordered monoid

`MonoidBicat R M`, for a commutative ring `R` and a monoid `M` with a preorder for which the
multiplication is monotone in each variable, has one object, the elements of `M` as
1-morphisms, composed by the multiplication of `M`, and as 2-morphisms from `x` to `y` the
elements of `R` when `x ≤ y` and only zero otherwise.  Vertical composition is the
multiplication of `R`, whiskering does nothing and all constraints are `1`.

It is the linearisation of the monoidal preorder `M`, and serves as a test case: an adjunction
between `x` and `y` in `MonoidBicat R M`, for a nontrivial ring `R`, amounts to the two
inequalities `1 ≤ x * y` and `y * x ≤ 1`.  In the monoid `Chain3` of the constant maps and the
identity of a two-element chain, the least element is a left adjoint of the greatest one and
not a right adjoint.
-/

namespace CategoryTheory.Bicategory

universe v u

/-- The type with one element, the object of the bicategory `MonoidBicat R M`. -/
structure MonoidBicat (R : Type u) (M : Type v) : Type where

namespace MonoidBicat

variable {R : Type u} {M : Type v}

/-- The 1-morphisms of `MonoidBicat R M`: the elements of `M`. -/
structure Hom (a b : MonoidBicat R M) : Type v where
  /-- The element of `M`. -/
  val : M

variable [CommRing R] [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The group of 2-morphisms from `x` to `y`: all of `R` when `x ≤ y`, and zero otherwise. -/
def cells (x y : M) : AddSubgroup R where
  carrier := {r | r = 0 ∨ x ≤ y}
  zero_mem' := Or.inl rfl
  add_mem' {r s} hr hs := by
    rcases hr with rfl | h
    · rcases hs with rfl | h
      · exact Or.inl (add_zero 0)
      · exact Or.inr h
    · exact Or.inr h
  neg_mem' {r} hr := hr.imp (fun h => by rw [h, neg_zero]) id

/-- The category of 1-morphisms of `MonoidBicat R M`: the morphisms from `x` to `y` are the
elements of `R` when `x ≤ y` and only zero otherwise, composed by multiplication. -/
instance homCategory (a b : MonoidBicat R M) : Category.{u} (Hom a b) where
  Hom x y := cells (R := R) x.val y.val
  id x := ⟨1, Or.inr le_rfl⟩
  comp {x y z} η θ := ⟨η.1 * θ.1, by
    rcases η.2 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    · rcases θ.2 with h' | h'
      · exact Or.inl (by rw [h', mul_zero])
      · exact Or.inr (h.trans h')⟩
  id_comp η := Subtype.ext (one_mul η.1)
  comp_id η := Subtype.ext (mul_one η.1)
  assoc η θ κ := Subtype.ext (mul_assoc η.1 θ.1 κ.1)

/-- The element `1` of `R`, as an isomorphism between two equal 1-morphisms. -/
def oneIso {a b : MonoidBicat R M} {x y : Hom a b} (h : x.val = y.val) : x ≅ y where
  hom := ⟨1, Or.inr h.le⟩
  inv := ⟨1, Or.inr h.ge⟩
  hom_inv_id := Subtype.ext (mul_one (1 : R))
  inv_hom_id := Subtype.ext (mul_one (1 : R))

/-- The bicategory `MonoidBicat R M`: the 1-morphisms are composed by the multiplication of
`M`, whiskering does nothing and the associativity and unit constraints are `1`. -/
instance bicategory : Bicategory.{u, v} (MonoidBicat R M) where
  Hom a b := Hom a b
  id _ := ⟨1⟩
  comp x y := ⟨x.val * y.val⟩
  homCategory a b := MonoidBicat.homCategory a b
  whiskerLeft x _ _ η := ⟨η.1, η.2.imp id fun h => mul_le_mul_right h x.val⟩
  whiskerRight η z := ⟨η.1, η.2.imp id fun h => mul_le_mul_left h z.val⟩
  associator x y z := oneIso (mul_assoc x.val y.val z.val)
  leftUnitor x := oneIso (one_mul x.val)
  rightUnitor x := oneIso (mul_one x.val)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  comp_whiskerLeft _ _ _ _ η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whiskerRight_comp η _ _ := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whisker_assoc _ _ _ η _ := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whisker_exchange η θ := Subtype.ext (mul_comm θ.1 η.1)
  pentagon _ _ _ _ := Subtype.ext (congrArg (fun x : R => 1 * x) (mul_one (1 : R)))
  triangle _ _ := Subtype.ext (mul_one (1 : R))

/-- The object of `MonoidBicat R M`. -/
def star (R : Type u) (M : Type v) : MonoidBicat R M :=
  ⟨⟩

/-- The element `x` of `M`, as a 1-morphism of `MonoidBicat R M`. -/
def mor (R : Type u) {M : Type v} [CommRing R] [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] (x : M) : star R M ⟶ star R M :=
  ⟨x⟩

/-- The 2-morphisms between two 1-morphisms of `MonoidBicat R M` form an additive group. -/
instance homGroup {a b : MonoidBicat R M} (x y : a ⟶ b) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup (cells (R := R) x.val y.val))

/-- The categories of 1-morphisms of `MonoidBicat R M` are preadditive. -/
instance homPreadditive (a b : MonoidBicat R M) : Preadditive (a ⟶ b) where
  homGroup x y := homGroup x y
  add_comp _ _ _ η η' θ := Subtype.ext (add_mul η.1 η'.1 θ.1)
  comp_add _ _ _ η θ θ' := Subtype.ext (mul_add η.1 θ.1 θ'.1)

/-- `MonoidBicat R M` is locally preadditive: whiskering does nothing. -/
instance locallyPreadditive : LocallyPreadditive (MonoidBicat R M) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- In `MonoidBicat R M` the inequalities `1 ≤ x * y` and `y * x ≤ 1` give an adjunction
between `x` and `y`, with `x` on the left, whose unit and counit are `1`. -/
def adjunction (R : Type u) {M : Type v} [CommRing R] [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] {x y : M} (h₁ : 1 ≤ x * y) (h₂ : y * x ≤ 1) :
    Adjunction (mor R x) (mor R y) where
  unit := ⟨1, Or.inr h₁⟩
  counit := ⟨1, Or.inr h₂⟩
  left_triangle := Subtype.ext (show (1 : R) * (1 * 1 * 1) = 1 * 1 by simp only [mul_one])
  right_triangle := Subtype.ext (show (1 : R) * (1 * 1 * 1) = 1 * 1 by simp only [mul_one])

/-- In `MonoidBicat R M`, for a nontrivial ring `R`, an adjunction between `x` and `y` with `x`
on the left forces `1 ≤ x * y`: the unit is not zero. -/
theorem le_of_adjunction [Nontrivial R] {x y : M} (adj : Adjunction (mor R x) (mor R y)) :
    1 ≤ x * y := by
  rcases adj.unit.2 with h | h
  · exfalso
    have h1 : (adj.unit.1 : R) * (1 * 1 * adj.counit.1) = 1 * 1 :=
      congrArg Subtype.val adj.left_triangle
    rw [h, zero_mul, mul_one] at h1
    exact zero_ne_one h1
  · exact h

end MonoidBicat

/-- The monoid of the three order-preserving maps of the chain `{0 < 1}` that are constant or
the identity: `lo` is the constant map `0`, `mid` the identity and `hi` the constant map `1`.
The product `x * y` is the map `x` followed by `y`, and the order is the pointwise one, for
which `lo < mid < hi`. -/
inductive Chain3 : Type
  /-- The constant map with value `0`. -/
  | lo
  /-- The identity map. -/
  | mid
  /-- The constant map with value `1`. -/
  | hi

namespace Chain3

/-- The position of an element in the chain `lo < mid < hi`. -/
def rank : Chain3 → ℕ
  | lo => 0
  | mid => 1
  | hi => 2

/-- The map `x` followed by `y`: it is `y` when `y` is constant, and `x` when `y` is the
identity. -/
def comp (x : Chain3) : Chain3 → Chain3
  | lo => lo
  | mid => x
  | hi => hi

/-- The monoid structure of `Chain3`: the product `x * y` is the map `x` followed by `y`, and the
unit is the identity map `mid`. -/
instance : Monoid Chain3 where
  mul := comp
  one := mid
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one _ := rfl

/-- The order of `Chain3`, that of the chain `lo < mid < hi`, pulled back along `Chain3.rank`. -/
instance : Preorder Chain3 :=
  Preorder.lift rank

/-- Multiplication on the left by an element of `Chain3` is monotone. -/
instance : MulLeftMono Chain3 :=
  ⟨fun x y z => by
    cases x <;> cases y <;> cases z <;>
      (change rank _ ≤ rank _ → rank _ ≤ rank _) <;> decide⟩

/-- Multiplication on the right by an element of `Chain3` is monotone. -/
instance : MulRightMono Chain3 :=
  ⟨fun x y z => by
    cases x <;> cases y <;> cases z <;>
      (change rank _ ≤ rank _ → rank _ ≤ rank _) <;> decide⟩

/-- The identity lies below the constant map `1`, which is `lo * hi`. -/
theorem one_le_lo_mul_hi : (1 : Chain3) ≤ lo * hi := by
  change rank mid ≤ rank hi
  decide

/-- The constant map `0`, which is `hi * lo`, lies below the identity. -/
theorem hi_mul_lo_le_one : hi * lo ≤ (1 : Chain3) := by
  change rank lo ≤ rank mid
  decide

/-- The identity does not lie below the constant map `0`, which is `hi * lo`. -/
theorem not_one_le_hi_mul_lo : ¬(1 : Chain3) ≤ hi * lo := by
  change ¬rank mid ≤ rank lo
  decide

end Chain3

end CategoryTheory.Bicategory
