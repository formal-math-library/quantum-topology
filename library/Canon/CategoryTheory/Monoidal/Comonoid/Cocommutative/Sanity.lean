import Canon.CategoryTheory.Monoidal.Comonoid.Cocommutative
import Canon.CategoryTheory.Monoidal.Comonoid.Sanity
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.CommComon_
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests for cocommutative comonoids

* In the category of types every comonoid is cocommutative, its comultiplication being the
  diagonal map: `isCocommutative_of_type`.
* In the opposite of the category of types, the comonoid of a monoid `A` is cocommutative exactly
  when `A` is commutative: `isCocommutative_ofMonoid_iff`. The natural numbers under addition
  give a cocommutative comonoid, the free monoid on two letters gives one that is not:
  `not_isCocommutative_wordComonoid`.
* The unit object is a cocommutative comonoid, and the notion agrees with Mathlib's
  `IsCommComonObj`.
-/

namespace CategoryTheory.Comonoid

open MonoidalCategory Opposite

universe v u

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- Cocommutativity is Mathlib's commutativity of the corresponding comonoid object. -/
theorem isCocommutative_iff_isCommComonObj (M : Comonoid V) :
    M.IsCocommutative ↔ IsCommComonObj (equivComon M).X :=
  ⟨fun h => ⟨h⟩, fun h => h.comul_comm⟩

/-- The comultiplication of a cocommutative comonoid is also unchanged by the inverse of the
symmetry. -/
theorem IsCocommutative.comul_braiding_inv {M : Comonoid V} (h : M.IsCocommutative) :
    M.comul ≫ (β_ M.obj M.obj).inv = M.comul := by
  rw [Iso.comp_inv_eq]
  exact h.symm

/-- The unit object is a cocommutative comonoid. -/
theorem isCocommutative_unit : (unit V).IsCocommutative := by
  change (λ_ (𝟙_ V)).inv ≫ (β_ (𝟙_ V) (𝟙_ V)).hom = (λ_ (𝟙_ V)).inv
  rw [← cancel_mono (λ_ (𝟙_ V)).hom, Category.assoc, braiding_leftUnitor, unitors_equal]

end General

section Types

/-- In the category of types every comonoid is cocommutative. -/
theorem isCocommutative_of_type (M : Comonoid (Type u)) : M.IsCocommutative := by
  apply ConcreteCategory.hom_ext
  intro x
  change (β_ M.obj M.obj).hom (M.comul x) = M.comul x
  rw [comul_apply]
  rfl

end Types

section OppositeTypes

/-- The opposite of the category of types, with its symmetry. -/
@[instance_reducible]
def symmetricOpType : SymmetricCategory (Type u)ᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (by simp)

attribute [local instance] symmetricOpType

/-- In the opposite of the category of types, the comonoid of a monoid `A` is cocommutative
exactly when `A` is commutative. -/
theorem isCocommutative_ofMonoid_iff (A : Type u) [Monoid A] :
    (ofMonoid A).IsCocommutative ↔ ∀ a b : A, a * b = b * a := by
  constructor
  · intro h a b
    exact types_congr_hom (congrArg Quiver.Hom.unop h) (b, a)
  · intro h
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    exact h b a

/-- The natural numbers under addition form a cocommutative comonoid in the opposite of the
category of types. -/
theorem isCocommutative_ofMonoid_multiplicative_nat :
    (ofMonoid (Multiplicative ℕ)).IsCocommutative :=
  (isCocommutative_ofMonoid_iff _).2 mul_comm

/-- The free monoid on two letters as a comonoid in the opposite of the category of types: the
comultiplication is the concatenation of words and the counit is the empty word. -/
def wordComonoid : Comonoid Typeᵒᵖ where
  obj := op (FreeMonoid Bool)
  comul := Quiver.Hom.op (X := FreeMonoid Bool ⊗ FreeMonoid Bool) (Y := FreeMonoid Bool)
    (TypeCat.ofHom fun p => p.1 * p.2)
  counit := Quiver.Hom.op (X := 𝟙_ Type) (Y := FreeMonoid Bool) (TypeCat.ofHom fun _ => 1)
  coassoc := by
    apply Quiver.Hom.unop_inj
    ext ⟨a, b, c⟩
    exact mul_assoc a b c
  counit_left := by
    apply Quiver.Hom.unop_inj
    ext a
    exact one_mul a
  counit_right := by
    apply Quiver.Hom.unop_inj
    ext a
    exact mul_one a

/-- The comonoid of words is the comonoid of the free monoid on two letters. -/
theorem wordComonoid_eq : wordComonoid = ofMonoid (FreeMonoid Bool) :=
  rfl

/-- The comonoid of words is not cocommutative: the words `xy` and `yx` differ. -/
theorem not_isCocommutative_wordComonoid : ¬wordComonoid.IsCocommutative := by
  rw [wordComonoid_eq, isCocommutative_ofMonoid_iff]
  intro h
  have h2 := congrArg FreeMonoid.toList (h (FreeMonoid.of true) (FreeMonoid.of false))
  simp at h2

end OppositeTypes

end CategoryTheory.Comonoid
