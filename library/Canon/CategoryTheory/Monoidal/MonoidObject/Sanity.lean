import Canon.CategoryTheory.Monoidal.MonoidObject
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for monoid objects

* The monoid objects of `C` are the monoid objects of Mathlib, and commutativity is Mathlib's:
  `equivMon`, `isCommutative_iff_isCommMonObj`.
* In the category of types with the cartesian product the monoid objects are the monoids:
  `ofMonoid`, `mul_assoc_and_one`.
* Operations that violate one of the three laws are not multiplications of monoid objects:
  `not_exists_mul_snd`, `not_exists_mul_fst`, `not_exists_mul_nonassoc`.
* The monoid object of a monoid `A` is commutative exactly when `A` is: `isCommutative_ofMonoid_iff`.
  The natural numbers under addition are commutative, the words on two letters are not.
* The unit object is a commutative monoid object.
-/

namespace CategoryTheory.MonoidObject

open MonoidalCategory

universe v u

section Mathlib

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The monoid objects of `C` correspond to the monoid objects of Mathlib, with the same object,
unit and multiplication. -/
def equivMon : MonoidObject C ≃ Mon C where
  toFun A :=
    { X := A.obj
      mon :=
        { one := A.unit
          mul := A.mul
          one_mul := A.unit_mul
          mul_one := A.mul_unit
          mul_assoc := A.mul_assoc } }
  invFun A :=
    { obj := A.X
      unit := MonObj.one
      mul := MonObj.mul
      unit_mul := MonObj.one_mul A.X
      mul_unit := MonObj.mul_one A.X
      mul_assoc := MonObj.mul_assoc A.X }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with Mathlib keeps the object, the unit and the multiplication. -/
theorem equivMon_apply (A : MonoidObject C) :
    (equivMon A).X = A.obj ∧ MonObj.one (X := (equivMon A).X) = A.unit ∧
      MonObj.mul (X := (equivMon A).X) = A.mul :=
  ⟨rfl, rfl, rfl⟩

/-- Commutativity is Mathlib's commutativity of the corresponding monoid object. -/
theorem isCommutative_iff_isCommMonObj [SymmetricCategory C] (A : MonoidObject C) :
    A.IsCommutative ↔ IsCommMonObj (equivMon A).X :=
  ⟨fun h => ⟨h⟩, fun h => h.mul_comm⟩

/-- The unit object is a monoid object: its unit is the identity and its multiplication is the
unitor `𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C`. -/
def unitObject (C : Type u) [Category.{v} C] [MonoidalCategory C] : MonoidObject C where
  obj := 𝟙_ C
  unit := 𝟙 (𝟙_ C)
  mul := (λ_ (𝟙_ C)).hom
  unit_mul := by simp
  mul_unit := by simp [unitors_equal]
  mul_assoc := by monoidal_coherence

/-- The unit object is a commutative monoid object. -/
theorem isCommutative_unitObject [SymmetricCategory C] : (unitObject C).IsCommutative := by
  change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
  rw [braiding_leftUnitor, unitors_equal]

/-- The multiplication of a commutative monoid object is also unchanged by the inverse of the
symmetry. -/
theorem IsCommutative.braiding_inv_mul [SymmetricCategory C] {A : MonoidObject C}
    (h : A.IsCommutative) : (β_ A.obj A.obj).inv ≫ A.mul = A.mul := by
  rw [Iso.inv_comp_eq]
  exact h.symm

end Mathlib

section Types

/-- A monoid `A` is a monoid object of the category of types with the cartesian product: the
unit is the map from the one-point type to `1` and the multiplication is `(a, b) ↦ a * b`. -/
def ofMonoid (A : Type u) [Monoid A] : MonoidObject (Type u) where
  obj := A
  unit := TypeCat.ofHom fun _ => 1
  mul := TypeCat.ofHom fun p => p.1 * p.2
  unit_mul := ConcreteCategory.hom_ext _ _ fun p => one_mul p.2
  mul_unit := ConcreteCategory.hom_ext _ _ fun p => mul_one p.1
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p => _root_.mul_assoc p.1.1 p.1.2 p.2

/-- The unit and the multiplication of the monoid object of a monoid. -/
theorem ofMonoid_apply (A : Type u) [Monoid A] (a b : A) :
    (ofMonoid A).mul (a, b) = a * b ∧ (ofMonoid A).unit PUnit.unit = (1 : A) :=
  ⟨rfl, rfl⟩

/-- A monoid object of the category of types is a monoid: its multiplication is associative and
the value of its unit is a unit on both sides. -/
theorem mul_assoc_and_one (A : MonoidObject (Type u)) (a b c : A.obj) :
    A.mul (A.mul (a, b), c) = A.mul (a, A.mul (b, c)) ∧ A.mul (A.unit PUnit.unit, a) = a ∧
      A.mul (a, A.unit PUnit.unit) = a :=
  ⟨types_congr_hom A.mul_assoc ((a, b), c), types_congr_hom A.unit_mul (PUnit.unit, a),
    types_congr_hom A.mul_unit (a, PUnit.unit)⟩

/-- On the type with two elements, the projection `(a, b) ↦ b` is not the multiplication of a
monoid object: it is associative and every element is a left unit, but there is no right unit. -/
theorem not_exists_mul_snd :
    ¬∃ A : MonoidObject Type, (⟨A.obj, A.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨Bool, TypeCat.ofHom fun p => p.2⟩ := by
  rintro ⟨A, h⟩
  have h' := mul_assoc_and_one A
  obtain ⟨X, e, m, h₁, h₂, h₃⟩ := A
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h4 : e PUnit.unit = true := (h' true true true).2.2
  have h5 : e PUnit.unit = false := (h' false false false).2.2
  exact absurd (h4.symm.trans h5) (by decide)

/-- On the type with two elements, the projection `(a, b) ↦ a` is not the multiplication of a
monoid object: it is associative and every element is a right unit, but there is no left unit. -/
theorem not_exists_mul_fst :
    ¬∃ A : MonoidObject Type, (⟨A.obj, A.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨Bool, TypeCat.ofHom fun p => p.1⟩ := by
  rintro ⟨A, h⟩
  have h' := mul_assoc_and_one A
  obtain ⟨X, e, m, h₁, h₂, h₃⟩ := A
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h4 : e PUnit.unit = true := (h' true true true).2.1
  have h5 : e PUnit.unit = false := (h' false false false).2.1
  exact absurd (h4.symm.trans h5) (by decide)

/-- On the integers, the operation `(a, b) ↦ a + b + a ^ 2 * b ^ 2`, for which `0` is a unit on
both sides, is not the multiplication of a monoid object: it is not associative. -/
theorem not_exists_mul_nonassoc :
    ¬∃ A : MonoidObject Type, (⟨A.obj, A.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨ℤ, TypeCat.ofHom fun p => p.1 + p.2 + p.1 ^ 2 * p.2 ^ 2⟩ := by
  rintro ⟨A, h⟩
  have h' := mul_assoc_and_one A
  obtain ⟨X, e, m, h₁, h₂, h₃⟩ := A
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h3 : ((1 : ℤ) + 1 + 1 ^ 2 * 1 ^ 2) + 2 + (1 + 1 + 1 ^ 2 * 1 ^ 2) ^ 2 * 2 ^ 2 =
      1 + (1 + 2 + 1 ^ 2 * 2 ^ 2) + 1 ^ 2 * (1 + 2 + 1 ^ 2 * 2 ^ 2) ^ 2 := (h' 1 1 2).1
  norm_num at h3

/-- The monoid object of a monoid `A` is commutative exactly when `A` is commutative. -/
theorem isCommutative_ofMonoid_iff (A : Type u) [Monoid A] :
    (ofMonoid A).IsCommutative ↔ ∀ a b : A, a * b = b * a :=
  ⟨fun h a b => (types_congr_hom h (a, b)).symm,
    fun h => ConcreteCategory.hom_ext _ _ fun p => h p.2 p.1⟩

/-- The natural numbers under addition form a commutative monoid object. -/
theorem isCommutative_ofMonoid_multiplicative_nat :
    (ofMonoid (Multiplicative ℕ)).IsCommutative :=
  (isCommutative_ofMonoid_iff _).2 mul_comm

/-- The monoid object of words on two letters: the free monoid, with the concatenation of words
as multiplication and the empty word as unit. -/
def wordMonoid : MonoidObject Type where
  obj := FreeMonoid Bool
  unit := TypeCat.ofHom fun _ => 1
  mul := TypeCat.ofHom fun p => p.1 * p.2
  unit_mul := ConcreteCategory.hom_ext _ _ fun p => one_mul p.2
  mul_unit := ConcreteCategory.hom_ext _ _ fun p => mul_one p.1
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p => _root_.mul_assoc p.1.1 p.1.2 p.2

/-- The monoid object of words is the monoid object of the free monoid on two letters. -/
theorem wordMonoid_eq : wordMonoid = ofMonoid (FreeMonoid Bool) :=
  rfl

/-- The monoid object of words is not commutative: the words `xy` and `yx` differ. -/
theorem not_isCommutative_wordMonoid : ¬wordMonoid.IsCommutative := by
  rw [wordMonoid_eq, isCommutative_ofMonoid_iff]
  intro h
  have h2 := congrArg FreeMonoid.toList (h (FreeMonoid.of true) (FreeMonoid.of false))
  simp at h2

end Types

end CategoryTheory.MonoidObject
