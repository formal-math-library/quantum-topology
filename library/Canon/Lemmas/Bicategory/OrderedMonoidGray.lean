import Canon.CategoryTheory.Bicategory.Monoidal.Gray
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.GaloisConnection.Basic

/-!
# The Gray monoid of an ordered monoid

A monoid `M` with a preorder for which multiplication is monotone in both arguments is a strict
monoidal category: there is one morphism `a ⟶ b` when `a ≤ b`, and the tensor product is the
multiplication. Seen as a 2-category with identity 2-morphisms only, it is a Gray monoid.

The monotone maps of a preorder to itself, under composition and the pointwise order, form such a
monoid; there a unit and a counit for a pair of maps are the two inequalities of a Galois
connection.

## Main definitions

* `OrderedMonoidGray.gray M`: the Gray monoid on `LocallyDiscrete M`.
* `OrderedMonoidGray.double`, `OrderedMonoidGray.half`: the monotone maps `n ↦ 2 * n` and
  `n ↦ n / 2` of `ℕ`, a Galois connection.
-/

namespace OrderedMonoidGray

open CategoryTheory Bicategory

universe u

section

variable {M : Type u} [Preorder M]

/-- The 1-morphism `a ⟶ b` of the locally discrete 2-category of a preorder, for `a ≤ b`. -/
def cell {a b : LocallyDiscrete M} (h : a.as ≤ b.as) : a ⟶ b :=
  Discrete.mk (homOfLE h)

/-- A 1-morphism `a ⟶ b` of the locally discrete 2-category of a preorder gives `a ≤ b`. -/
theorem le_of_cell {a b : LocallyDiscrete M} (f : a ⟶ b) : a.as ≤ b.as :=
  leOfHom f.as

/-- Two parallel 1-morphisms of the locally discrete 2-category of a preorder are equal. -/
theorem cell_eq {a b : LocallyDiscrete M} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim _ _)

/-- Two functors from one hom-category of the locally discrete 2-category of a preorder to
hom-categories with equal ends are equal. -/
theorem heq_of_hom {x y x' y' x'' y'' : LocallyDiscrete M} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (G : (x ⟶ y) ⥤ (x'' ⟶ y'')) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun _ => cell_eq _ _)
    (fun _ _ _ => Subsingleton.elim _ _))

/-- Two 2-morphisms of the locally discrete 2-category of a preorder between 1-morphisms with
equal ends are equal. -/
theorem heq_of_twoCell {x y x' y' : LocallyDiscrete M} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (φ : f ⟶ g) (ψ : f' ⟶ g') : HEq φ ψ := by
  subst hx hy
  obtain rfl := cell_eq f f'
  obtain rfl := cell_eq g g'
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The functor between hom-categories given by a monotone map `t` of the objects. -/
def tensor {x y : LocallyDiscrete M} (t : M → M) (ht : Monotone t) :
    (x ⟶ y) ⥤ ((⟨t x.as⟩ : LocallyDiscrete M) ⟶ ⟨t y.as⟩) where
  obj f := cell (ht (le_of_cell f))
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

end

section

variable (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The Gray monoid of an ordered monoid `M`: the objects are the elements of `M`, there is one
1-morphism `a ⟶ b` when `a ≤ b`, the only 2-morphisms are identities, the tensor product is the
multiplication of `M` and the unit object is `1`. -/
def gray : GrayMonoid (LocallyDiscrete M) where
  tensorObj a b := ⟨a.as * b.as⟩
  tensorUnit := ⟨1⟩
  tensorObj_assoc _ _ _ := congrArg LocallyDiscrete.mk (mul_assoc _ _ _)
  tensorObj_unit_left _ := congrArg LocallyDiscrete.mk (one_mul _)
  tensorObj_unit_right _ := congrArg LocallyDiscrete.mk (mul_one _)
  leftTensor a _ _ := tensor (a.as * ·) (fun _ _ h => mul_le_mul_right h _)
  rightTensor b _ _ := tensor (· * b.as) (fun _ _ h => mul_le_mul_left h _)
  leftTensor_id _ _ := cell_eq _ _
  leftTensor_comp _ _ _ _ _ _ := cell_eq _ _
  rightTensor_id _ _ := cell_eq _ _
  rightTensor_comp _ _ _ _ _ _ := cell_eq _ _
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (one_mul _))
    (congrArg LocallyDiscrete.mk (one_mul _)) _ _
  rightTensor_unit _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_one _))
    (congrArg LocallyDiscrete.mk (mul_one _)) _ _
  leftTensor_tensor _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _
  rightTensor_tensor _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) _ _
  leftTensor_rightTensor _ _ _ _ := heq_of_hom (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _
  interchange _ _ := eqToIso (cell_eq _ _)
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm)
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _).symm) _ _
  rightTensor_interchange _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    _ _
  interchange_middle _ _ _ _ _ _ _ := heq_of_twoCell
    (congrArg LocallyDiscrete.mk (mul_assoc _ _ _)) (congrArg LocallyDiscrete.mk (mul_assoc _ _ _))
    _ _

end

section

variable {α : Type u} [Preorder α]

/-- Composition of monotone maps is monotone in the second map. -/
instance : MulLeftMono (α →o α) :=
  ⟨fun f _ _ h x => f.monotone (h x)⟩

/-- Composition of monotone maps is monotone in the first map. -/
instance : MulRightMono (α →o α) :=
  ⟨fun f _ _ h x => h (f x)⟩

end

/-- The monotone map `n ↦ 2 * n` of the natural numbers. -/
def double : ℕ →o ℕ :=
  ⟨fun n => 2 * n, fun _ _ h => Nat.mul_le_mul_left 2 h⟩

/-- The monotone map `n ↦ n / 2` of the natural numbers, rounded down. -/
def half : ℕ →o ℕ :=
  ⟨fun n => n / 2, fun _ _ h => Nat.div_le_div_right h⟩

/-- Doubling is the lower adjoint of halving: `2 * a ≤ b` exactly when `a ≤ b / 2`. -/
theorem galoisConnection_double_half : GaloisConnection double half := by
  intro a b
  change 2 * a ≤ b ↔ a ≤ b / 2
  omega

/-- Halving is not the lower adjoint of doubling: `1 / 2 ≤ 0` but not `1 ≤ 2 * 0`. -/
theorem not_galoisConnection_half_double : ¬ GaloisConnection half double := by
  intro h
  have := (h 1 0).1 (by decide)
  revert this
  decide

end OrderedMonoidGray
