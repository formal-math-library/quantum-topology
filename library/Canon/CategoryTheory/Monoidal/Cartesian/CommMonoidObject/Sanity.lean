import Canon.CategoryTheory.Monoidal.Cartesian.CommMonoidObject
import Canon.CategoryTheory.Monoidal.MonoidObject
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.End

/-!
# Tests for commutative monoid objects in a category with finite products

* `unit`, `mul` and the four laws in terms of the projections of the products: `mul_assoc`,
  `exchange_mul`, `unit_mul`, `mul_unit`. Conversely `ofLaws` builds a commutative monoid from an
  object, a unit and a multiplication that satisfy them.
* For any braiding of `C` they are Mathlib's commutative monoid objects: `eq_commMon`. They are
  the commutative ones among the monoid objects of the library: `equivMonoidObject`.
* The final object is a commutative monoid: `final`.
* In the category of sets they are the commutative monoids: `ofCommMonoid`, `mul_apply`,
  `typesEquivalence`. The natural numbers under addition are an example.
* Operations failing exactly one of the three laws are not multiplications of commutative
  monoids: composition of permutations of three points, the distance of natural numbers, and a
  constant operation on two points.
-/

namespace CategoryTheory.CommMonoidObject

open MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

section Laws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The unit of a commutative monoid: a morphism from the final object. -/
abbrev unit (M : CommMonoidObject C) : 𝟙_ C ⟶ M.X :=
  η[M.X]

/-- The multiplication of a commutative monoid: a morphism from the product of the object with
itself. -/
abbrev mul (M : CommMonoidObject C) : M.X ⊗ M.X ⟶ M.X :=
  μ[M.X]

/-- Associativity: multiplying the first two of three factors and then with the third is,
after the canonical isomorphism `(M × M) × M ≅ M × (M × M)`, multiplying the last two and then
with the first. -/
theorem mul_assoc (M : CommMonoidObject C) :
    (M.mul ⊗ₘ 𝟙 M.X) ≫ M.mul = (α_ M.X M.X M.X).hom ≫ (𝟙 M.X ⊗ₘ M.mul) ≫ M.mul := by
  simp

/-- The isomorphism used in the associativity law is the canonical one: it is the rebracketing
map given by the three projections. -/
theorem associator_hom_eq_lift (X Y Z : C) :
    (α_ X Y Z).hom =
      lift (fst (X ⊗ Y) Z ≫ fst X Y) (lift (fst (X ⊗ Y) Z ≫ snd X Y) (snd (X ⊗ Y) Z)) := by
  cat_disch

/-- Commutativity: the exchange of the two factors followed by the multiplication is the
multiplication. -/
theorem exchange_mul (M : CommMonoidObject C) :
    lift (snd M.X M.X) (fst M.X M.X) ≫ M.mul = M.mul :=
  M.comm.mul_comm

/-- The canonical isomorphism `M ≅ * × M`, whose components are the morphism to the final object
and the identity, is the inverse of the left unitor; similarly on the right. -/
theorem lift_toUnit_id (X : C) :
    lift (toUnit X) (𝟙 X) = (λ_ X).inv ∧ lift (𝟙 X) (toUnit X) = (ρ_ X).inv :=
  ⟨(Iso.comp_hom_eq_id _).1 (lift_leftUnitor_hom _ _),
    (Iso.comp_hom_eq_id _).1 (lift_rightUnitor_hom _ _)⟩

/-- Left unit law: the canonical isomorphism `M ≅ * × M`, followed by the unit on the first
factor and then the multiplication, is the identity. -/
theorem unit_mul (M : CommMonoidObject C) :
    lift (toUnit M.X) (𝟙 M.X) ≫ (M.unit ⊗ₘ 𝟙 M.X) ≫ M.mul = 𝟙 M.X := by
  rw [(lift_toUnit_id M.X).1, Iso.inv_comp_eq]
  simp

/-- Right unit law: the canonical isomorphism `M ≅ M × *`, followed by the unit on the second
factor and then the multiplication, is the identity. -/
theorem mul_unit (M : CommMonoidObject C) :
    lift (𝟙 M.X) (toUnit M.X) ≫ (𝟙 M.X ⊗ₘ M.unit) ≫ M.mul = 𝟙 M.X := by
  rw [(lift_toUnit_id M.X).2, Iso.inv_comp_eq]
  simp

/-- A unit and a multiplication that satisfy associativity and the two unit laws make an object a
monoid object. -/
abbrev monObjOfLaws (X : C) (e : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (assoc : (m ⊗ₘ 𝟙 X) ≫ m = (α_ X X X).hom ≫ (𝟙 X ⊗ₘ m) ≫ m)
    (unit_mul : lift (toUnit X) (𝟙 X) ≫ (e ⊗ₘ 𝟙 X) ≫ m = 𝟙 X)
    (mul_unit : lift (𝟙 X) (toUnit X) ≫ (𝟙 X ⊗ₘ e) ≫ m = 𝟙 X) : MonObj X where
  one := e
  mul := m
  one_mul := by
    rw [(lift_toUnit_id X).1, Iso.inv_comp_eq] at unit_mul
    simpa using unit_mul
  mul_one := by
    rw [(lift_toUnit_id X).2, Iso.inv_comp_eq] at mul_unit
    simpa using mul_unit
  mul_assoc := by simpa using assoc

/-- An object with a unit and a multiplication that satisfy the four laws is a commutative
monoid. -/
def ofLaws (X : C) (e : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (assoc : (m ⊗ₘ 𝟙 X) ≫ m = (α_ X X X).hom ≫ (𝟙 X ⊗ₘ m) ≫ m)
    (comm : lift (snd X X) (fst X X) ≫ m = m)
    (unit_mul : lift (toUnit X) (𝟙 X) ≫ (e ⊗ₘ 𝟙 X) ≫ m = 𝟙 X)
    (mul_unit : lift (𝟙 X) (toUnit X) ≫ (𝟙 X ⊗ₘ e) ≫ m = 𝟙 X) : CommMonoidObject C :=
  @CommMon.mk C _ _ _ X (monObjOfLaws X e m assoc unit_mul mul_unit)
    (@IsCommMonObj.mk C _ _ _ X (monObjOfLaws X e m assoc unit_mul mul_unit) comm)

/-- The commutative monoid built from an object, a unit and a multiplication has that object,
that unit and that multiplication. -/
theorem ofLaws_apply (X : C) (e : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (assoc : (m ⊗ₘ 𝟙 X) ≫ m = (α_ X X X).hom ≫ (𝟙 X ⊗ₘ m) ≫ m)
    (comm : lift (snd X X) (fst X X) ≫ m = m)
    (unit_mul : lift (toUnit X) (𝟙 X) ≫ (e ⊗ₘ 𝟙 X) ≫ m = 𝟙 X)
    (mul_unit : lift (𝟙 X) (toUnit X) ≫ (𝟙 X ⊗ₘ e) ≫ m = 𝟙 X) :
    (ofLaws X e m assoc comm unit_mul mul_unit).X = X ∧
      (ofLaws X e m assoc comm unit_mul mul_unit).unit = e ∧
      (ofLaws X e m assoc comm unit_mul mul_unit).mul = m :=
  ⟨rfl, rfl, rfl⟩

/-- Every commutative monoid is built from its object, its unit and its multiplication. -/
theorem ofLaws_self (M : CommMonoidObject C) :
    ofLaws M.X M.unit M.mul M.mul_assoc M.exchange_mul M.unit_mul M.mul_unit = M :=
  rfl

/-- The right unit law follows from the left unit law and commutativity. -/
theorem mul_unit_of_unit_mul (X : C) (e : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (comm : lift (snd X X) (fst X X) ≫ m = m)
    (unit_mul : lift (toUnit X) (𝟙 X) ≫ (e ⊗ₘ 𝟙 X) ≫ m = 𝟙 X) :
    lift (𝟙 X) (toUnit X) ≫ (𝟙 X ⊗ₘ e) ≫ m = 𝟙 X := by
  have h : lift (𝟙 X) (toUnit X) ≫ (𝟙 X ⊗ₘ e) =
      (lift (toUnit X) (𝟙 X) ≫ (e ⊗ₘ 𝟙 X)) ≫ lift (snd X X) (fst X X) := by
    cat_disch
  rw [← Category.assoc, h, Category.assoc, comm, Category.assoc, unit_mul]

/-- For any braiding of `C`, the commutative monoids are the commutative monoid objects of
Mathlib. -/
theorem eq_commMon [BraidedCategory C] : CommMonoidObject C = CommMon C := by
  have h : ‹BraidedCategory C› = .ofCartesianMonoidalCategory := Subsingleton.elim _ _
  subst h
  rfl

/-- The commutative monoids are the monoid objects of the library, for the monoidal structure
of the products, that are commutative for the symmetry of `C`. -/
def equivMonoidObject [SymmetricCategory C] :
    CommMonoidObject C ≃ { A : MonoidObject C // A.IsCommutative } where
  toFun M :=
    ⟨⟨M.X, M.unit, M.mul, MonObj.one_mul M.X, MonObj.mul_one M.X, MonObj.mul_assoc M.X⟩,
      (congrArg (· ≫ M.mul)
        (@lift_snd_fst C _ _ SymmetricCategory.toBraidedCategory _ _)).symm.trans M.exchange_mul⟩
  invFun A :=
    @CommMon.mk C _ _ _ A.1.obj
      { one := A.1.unit
        mul := A.1.mul
        one_mul := A.1.unit_mul
        mul_one := A.1.mul_unit
        mul_assoc := A.1.mul_assoc }
      (@IsCommMonObj.mk C _ _ _ A.1.obj
        { one := A.1.unit
          mul := A.1.mul
          one_mul := A.1.unit_mul
          mul_one := A.1.mul_unit
          mul_assoc := A.1.mul_assoc }
        ((congrArg (· ≫ A.1.mul)
          (@lift_snd_fst C _ _ SymmetricCategory.toBraidedCategory _ _)).trans A.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with the monoid objects keeps the object, the unit and the
multiplication. -/
theorem equivMonoidObject_apply [SymmetricCategory C] (M : CommMonoidObject C) :
    (equivMonoidObject M).1.obj = M.X ∧ (equivMonoidObject M).1.unit = M.unit ∧
      (equivMonoidObject M).1.mul = M.mul :=
  ⟨rfl, rfl, rfl⟩

/-- The final object is a commutative monoid: its unit is the identity and its multiplication is
the first projection. -/
def final (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] : CommMonoidObject C :=
  ofLaws (𝟙_ C) (𝟙 _) (fst _ _) (toUnit_unique _ _) (toUnit_unique _ _) (toUnit_unique _ _)
    (toUnit_unique _ _)

/-- The multiplication of the final commutative monoid is also the second projection. -/
theorem final_mul : (final C).mul = snd (𝟙_ C) (𝟙_ C) :=
  toUnit_unique _ _

end Laws

section Types

/-- A commutative monoid `A` is a commutative monoid of the category of sets: the unit is the
map from the one-point set to `1` and the multiplication is `(a, b) ↦ a * b`. -/
def ofCommMonoid (A : Type u) [CommMonoid A] : CommMonoidObject (Type u) :=
  ofLaws A (TypeCat.ofHom fun _ => 1) (TypeCat.ofHom fun p => p.1 * p.2)
    (ConcreteCategory.hom_ext _ _ fun p => _root_.mul_assoc p.1.1 p.1.2 p.2)
    (ConcreteCategory.hom_ext _ _ fun p => mul_comm p.2 p.1)
    (ConcreteCategory.hom_ext _ _ fun a => one_mul a)
    (ConcreteCategory.hom_ext _ _ fun a => mul_one a)

/-- The multiplication and the unit of the commutative monoid of sets of a commutative monoid. -/
theorem ofCommMonoid_apply (A : Type u) [CommMonoid A] (a b : A) :
    (ofCommMonoid A).mul (a, b) = a * b ∧ (ofCommMonoid A).unit PUnit.unit = (1 : A) :=
  ⟨rfl, rfl⟩

/-- A commutative monoid of the category of sets is a commutative monoid: on elements its
multiplication is associative and commutative, and the value of its unit is a unit. -/
theorem mul_apply (M : CommMonoidObject (Type u)) (a b c : M.X) :
    M.mul (M.mul (a, b), c) = M.mul (a, M.mul (b, c)) ∧ M.mul (a, b) = M.mul (b, a) ∧
      M.mul (M.unit PUnit.unit, a) = a ∧ M.mul (a, M.unit PUnit.unit) = a :=
  ⟨types_congr_hom M.mul_assoc ((a, b), c), (types_congr_hom M.exchange_mul (a, b)).symm,
    types_congr_hom M.unit_mul a, types_congr_hom M.mul_unit a⟩

/-- The commutative monoids of the category of sets form a category equivalent to the category
of commutative monoids. -/
noncomputable def typesEquivalence : CommMonoidObject (Type u) ≌ CommMonCat.{u} :=
  commMonTypeEquivalenceCommMon

/-- The equivalence sends the commutative monoid of sets of a commutative monoid `A` to `A`:
same set, same multiplication, same unit. -/
theorem typesEquivalence_functor_obj_ofCommMonoid (A : Type u) [CommMonoid A] (a b : A) :
    (typesEquivalence.functor.obj (ofCommMonoid A) : Type u) = A ∧
      (show typesEquivalence.functor.obj (ofCommMonoid A) from a) *
        (show typesEquivalence.functor.obj (ofCommMonoid A) from b) = (a * b : A) ∧
      (1 : typesEquivalence.functor.obj (ofCommMonoid A)) = (1 : A) :=
  ⟨rfl, rfl, rfl⟩

/-- The natural numbers with addition and zero: `2 + 3 = 5` and the unit is `0`. -/
theorem ofCommMonoid_multiplicative_nat :
    (ofCommMonoid (Multiplicative ℕ)).mul
          (Multiplicative.ofAdd (2 : ℕ), Multiplicative.ofAdd (3 : ℕ)) =
        Multiplicative.ofAdd (5 : ℕ) ∧
      (ofCommMonoid (Multiplicative ℕ)).unit PUnit.unit = Multiplicative.ofAdd (0 : ℕ) :=
  ⟨rfl, rfl⟩

/-- An operation `m` on a set `X` is the multiplication of a commutative monoid of sets exactly
when it is associative and commutative and has a unit. -/
theorem exists_mul_eq_iff (X : Type u) (m : X × X → X) :
    (∃ M : CommMonoidObject (Type u), (⟨M.X, M.mul⟩ : Σ X : Type u, X ⊗ X ⟶ X) =
        ⟨X, TypeCat.ofHom m⟩) ↔
      (∀ a b c, m (m (a, b), c) = m (a, m (b, c))) ∧ (∀ a b, m (a, b) = m (b, a)) ∧
        ∃ e, ∀ a, m (e, a) = a := by
  constructor
  · rintro ⟨M, h⟩
    have h' := mul_apply M
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    have hX : M.X = X := h₁
    subst hX
    have hm : M.mul = TypeCat.ofHom m := eq_of_heq h₂
    rw [hm] at h'
    exact ⟨fun a b c => (h' a b c).1, fun a b => (h' a b a).2.1,
      M.unit PUnit.unit, fun a => (h' a a a).2.2.1⟩
  · rintro ⟨h₁, h₂, e, h₃⟩
    exact ⟨ofLaws X (TypeCat.ofHom fun _ => e) (TypeCat.ofHom m)
      (ConcreteCategory.hom_ext _ _ fun p => h₁ p.1.1 p.1.2 p.2)
      (ConcreteCategory.hom_ext _ _ fun p => h₂ p.2 p.1)
      (ConcreteCategory.hom_ext _ _ fun a => h₃ a)
      (ConcreteCategory.hom_ext _ _ fun a => (h₂ a e).trans (h₃ a)), rfl⟩

/-- Composition of permutations of three points is associative and unital, but it is not the
multiplication of a commutative monoid of sets: it is not commutative. -/
theorem not_exists_mul_perm :
    ¬∃ M : CommMonoidObject Type, (⟨M.X, M.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨Equiv.Perm (Fin 3), TypeCat.ofHom fun p => p.1 * p.2⟩ := by
  rw [exists_mul_eq_iff]
  rintro ⟨-, h, -⟩
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) (h (Equiv.swap 0 1) (Equiv.swap 1 2)))
    (by decide)

/-- The distance `(a, b) ↦ |a - b|` of natural numbers is commutative and has the unit `0`, but
it is not the multiplication of a commutative monoid of sets: it is not associative. -/
theorem not_exists_mul_dist :
    ¬∃ M : CommMonoidObject Type, (⟨M.X, M.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨ℕ, TypeCat.ofHom fun p => (p.1 - p.2) + (p.2 - p.1)⟩ := by
  rw [exists_mul_eq_iff]
  rintro ⟨h, -, -⟩
  exact absurd (h 1 2 3) (by decide)

/-- The constant operation `(a, b) ↦ false` on two points is associative and commutative, but it
is not the multiplication of a commutative monoid of sets: it has no unit. -/
theorem not_exists_mul_const :
    ¬∃ M : CommMonoidObject Type, (⟨M.X, M.mul⟩ : Σ X : Type, X ⊗ X ⟶ X) =
      ⟨Bool, TypeCat.ofHom fun _ => false⟩ := by
  rw [exists_mul_eq_iff]
  rintro ⟨-, -, e, h⟩
  exact absurd (h true) (by decide)

end Types

end CategoryTheory.CommMonoidObject
