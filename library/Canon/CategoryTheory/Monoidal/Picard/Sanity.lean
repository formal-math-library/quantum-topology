import Canon.CategoryTheory.Monoidal.Picard
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for invertible objects of a symmetric monoidal category

* First properties: the unit is invertible, invertibility passes along isomorphisms and to tensor
  products, an inverse is two-sided, unique up to isomorphism and itself invertible.
* The cartesian category of types: the invertible objects are the one-point types.
* The discrete category on a commutative monoid `M`, with tensor product the multiplication: the
  invertible objects are the units of `M`. Over the integers under addition every object is
  invertible and `1` is not its own inverse; over the natural numbers under addition only `0`
  is invertible.
-/

namespace CategoryTheory

namespace MonoidalCategory

universe v u

section Properties

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The unit object is invertible. -/
theorem isInvertible_unit : IsInvertible (𝟙_ C) :=
  ⟨𝟙_ C, ⟨λ_ (𝟙_ C)⟩⟩

/-- An object isomorphic to an invertible object is invertible. -/
theorem IsInvertible.of_iso {X X' : C} (hX : IsInvertible X) (e : X ≅ X') : IsInvertible X' := by
  obtain ⟨Y, ⟨i⟩⟩ := hX
  exact ⟨Y, ⟨(whiskerRightIso e.symm Y).trans i⟩⟩

/-- An inverse on the right is an inverse on the left. -/
theorem IsInvertible.exists_left_inverse {X : C} (hX : IsInvertible X) :
    ∃ Y : C, Nonempty (Y ⊗ X ≅ 𝟙_ C) ∧ Nonempty (X ⊗ Y ≅ 𝟙_ C) := by
  obtain ⟨Y, ⟨i⟩⟩ := hX
  exact ⟨Y, ⟨(β_ Y X).trans i⟩, ⟨i⟩⟩

/-- Any two inverses of an object are isomorphic. -/
theorem inverse_unique {X Y Y' : C} (i : X ⊗ Y ≅ 𝟙_ C) (i' : X ⊗ Y' ≅ 𝟙_ C) :
    Nonempty (Y ≅ Y') :=
  ⟨(λ_ Y).symm ≪≫ whiskerRightIso (i'.symm ≪≫ β_ X Y') Y ≪≫ α_ Y' X Y ≪≫
    whiskerLeftIso Y' i ≪≫ ρ_ Y'⟩

/-- An inverse of an invertible object is invertible. -/
theorem isInvertible_of_inverse {X Y : C} (i : X ⊗ Y ≅ 𝟙_ C) : IsInvertible Y :=
  ⟨X, ⟨(β_ Y X).trans i⟩⟩

/-- The tensor product of two invertible objects is invertible. -/
theorem IsInvertible.tensor {X X' : C} (hX : IsInvertible X) (hX' : IsInvertible X') :
    IsInvertible (X ⊗ X') := by
  obtain ⟨Y, ⟨i⟩⟩ := hX
  obtain ⟨Y', ⟨i'⟩⟩ := hX'
  refine ⟨Y' ⊗ Y, ⟨?_⟩⟩
  exact α_ X X' (Y' ⊗ Y) ≪≫ whiskerLeftIso X ((α_ X' Y' Y).symm ≪≫ whiskerRightIso i' Y ≪≫ λ_ Y)
    ≪≫ i

/-- If a tensor product is invertible then so is its first factor. -/
theorem isInvertible_of_tensor {X X' : C} (h : IsInvertible (X ⊗ X')) : IsInvertible X := by
  obtain ⟨Y, ⟨i⟩⟩ := h
  exact ⟨X' ⊗ Y, ⟨(α_ X X' Y).symm ≪≫ i⟩⟩

end Properties

section Types

/-- In the cartesian monoidal category of types the invertible objects are the types with exactly
one element. -/
theorem isInvertible_type_iff (X : Type u) : IsInvertible X ↔ Nonempty (Unique X) := by
  constructor
  · rintro ⟨Y, ⟨i⟩⟩
    have x : X × Y := i.inv PUnit.unit
    have h : ∀ p q : X × Y, p = q := fun p q => by
      have hp : i.inv (i.hom p) = p := by simp
      have hq : i.inv (i.hom q) = q := by simp
      have hpq : i.hom p = i.hom q := (PUnit.ext _ _ : (i.hom p : PUnit.{u + 1}) = i.hom q)
      rw [← hp, ← hq, hpq]
    exact ⟨⟨⟨x.1⟩, fun a => congrArg _root_.Prod.fst (h (a, x.2) x)⟩⟩
  · rintro ⟨hX⟩
    exact ⟨PUnit, ⟨Equiv.toIso ((Equiv.prodPUnit.{u, u} X).trans (Equiv.ofUnique X PUnit.{u + 1}))⟩⟩

/-- The one-point type is invertible. -/
theorem isInvertible_punit : IsInvertible (PUnit : Type u) :=
  (isInvertible_type_iff _).2 ⟨inferInstance⟩

/-- A two-point type is not invertible. -/
theorem not_isInvertible_bool : ¬IsInvertible (Bool : Type) := by
  rw [isInvertible_type_iff]
  rintro ⟨h⟩
  exact absurd ((h.uniq true).trans (h.uniq false).symm) (by decide)

/-- The empty type is not invertible. -/
theorem not_isInvertible_empty : ¬IsInvertible (Empty : Type) := by
  rw [isInvertible_type_iff]
  rintro ⟨h⟩
  exact h.default.elim

end Types

section Discrete

variable {M : Type u} [CommMonoid M]

/-- The discrete braided category on a commutative monoid is symmetric. -/
@[instance_reducible]
def discreteSymmetric : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

attribute [local instance] discreteSymmetric

/-- In the discrete monoidal category on a commutative monoid `M` the invertible objects are the
units of `M`. -/
theorem isInvertible_discrete_iff (X : Discrete M) : IsInvertible X ↔ IsUnit X.as := by
  constructor
  · rintro ⟨Y, ⟨i⟩⟩
    exact IsUnit.of_mul_eq_one Y.as (Discrete.eq_of_hom i.hom)
  · rintro ⟨u, hu⟩
    refine ⟨Discrete.mk ↑u⁻¹, ⟨Discrete.eqToIso ?_⟩⟩
    change X.as * ↑u⁻¹ = 1
    rw [← hu, Units.mul_inv]

end Discrete

section Values

attribute [local instance] discreteSymmetric

/-- In the discrete category on `(ℤ, +)` the object `1` is invertible. -/
theorem isInvertible_int_one :
    IsInvertible (Discrete.mk (Multiplicative.ofAdd (1 : ℤ))) :=
  (isInvertible_discrete_iff _).2 (Group.isUnit _)

/-- In the discrete category on `(ℤ, +)` the invertible object `1` is not isomorphic to the
unit. -/
theorem int_one_not_iso_unit :
    IsEmpty (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)) ≅ 𝟙_ (Discrete (Multiplicative ℤ))) := by
  refine ⟨fun i => ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) = 1 := Discrete.eq_of_hom i.hom
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- In the discrete category on `(ℕ, +)` only the object `0` is invertible. -/
theorem isInvertible_nat_iff (n : ℕ) :
    IsInvertible (Discrete.mk (Multiplicative.ofAdd n)) ↔ n = 0 := by
  rw [isInvertible_discrete_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h : Multiplicative.toAdd (u : Multiplicative ℕ) +
        Multiplicative.toAdd ((u⁻¹ : (Multiplicative ℕ)ˣ) : Multiplicative ℕ) = 0 :=
      congrArg Multiplicative.toAdd u.mul_inv
    have h' : Multiplicative.toAdd (u : Multiplicative ℕ) = n := congrArg Multiplicative.toAdd hu
    omega
  · rintro rfl
    exact isUnit_one

/-- In the discrete category on `(ℕ, +)` the object `2` is not invertible. -/
theorem not_isInvertible_nat_two :
    ¬IsInvertible (Discrete.mk (Multiplicative.ofAdd (2 : ℕ))) := by
  rw [isInvertible_nat_iff]
  decide

end Values

end MonoidalCategory

end CategoryTheory
