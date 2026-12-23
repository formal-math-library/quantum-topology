import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.TensorCat.DeltaCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The gr-category of a group with scalars in an abelian group

`DeltaCategory Γ A` has the elements of `Γ` as objects and a copy of `A` as the morphisms
between equal objects; its tensor product multiplies objects and scalars, with identity
constraints. For a group `Γ` it is a gr-category with `π₀ = Γ` and `π₁ = A`, which is not thin as
soon as `A` is not trivial. A bicharacter of a commutative `Γ` with values in `A` is a braiding
on it.
-/

universe u w

namespace TensorCat.DeltaCategory

open CategoryTheory

open MonoidalCategory

variable {Γ : Type u} {A : Type w} [CommGroup A]

/-- The scalar of an identity is `1`. -/
@[simp] theorem scalar_id (X : DeltaCategory Γ A) : scalar (𝟙 X) = 1 := rfl

/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem scalar_comp {X Y Z : DeltaCategory Γ A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

/-- The isomorphism with a given scalar between two objects of the same degree. -/
def isoOfEq {X Y : DeltaCategory Γ A} (h : X.as = Y.as) (a : A) : X ≅ Y where
  hom := homMk h a
  inv := homMk h.symm a⁻¹
  hom_inv_id := hom_ext (mul_inv_cancel a)
  inv_hom_id := hom_ext (inv_mul_cancel a)

/-- The scalar of `isoOfEq h a` is `a`. -/
@[simp] theorem scalar_isoOfEq_hom {X Y : DeltaCategory Γ A} (h : X.as = Y.as) (a : A) :
    scalar (isoOfEq h a).hom = a := rfl

/-- The scalar of the inverse of `isoOfEq h a` is `a⁻¹`. -/
@[simp] theorem scalar_isoOfEq_inv {X Y : DeltaCategory Γ A} (h : X.as = Y.as) (a : A) :
    scalar (isoOfEq h a).inv = a⁻¹ := rfl

/-- Every morphism of `DeltaCategory Γ A` is invertible. -/
instance isGroupoid : IsGroupoid (DeltaCategory Γ A) where
  all_isIso f := ⟨⟨homMk (as_eq_of_hom f).symm (scalar f)⁻¹, hom_ext (mul_inv_cancel _),
    hom_ext (inv_mul_cancel _)⟩⟩

/-- Two automorphisms of an object with different scalars: the category is not thin when `A` has
an element other than `1`. -/
theorem isoOfEq_hom_injective {X Y : DeltaCategory Γ A} (h : X.as = Y.as) :
    Function.Injective fun a : A => (isoOfEq h a).hom :=
  fun _ _ hab => congrArg scalar hab

section Monoid

variable [Monoid Γ]

/-- Whiskering on the left keeps the scalar. -/
@[simp] theorem scalar_whiskerLeft (X : DeltaCategory Γ A) {Y Z : DeltaCategory Γ A}
    (f : Y ⟶ Z) : scalar (X ◁ f) = scalar f := rfl

/-- Whiskering on the right keeps the scalar. -/
@[simp] theorem scalar_whiskerRight {X Y : DeltaCategory Γ A} (f : X ⟶ Y)
    (Z : DeltaCategory Γ A) : scalar (f ▷ Z) = scalar f := rfl

/-- The scalar of a tensor product of morphisms is the product of the scalars. -/
@[simp] theorem scalar_tensorHom {X₁ Y₁ X₂ Y₂ : DeltaCategory Γ A} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) : scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- The associator has scalar `1`. -/
@[simp] theorem scalar_associator_hom (X Y Z : DeltaCategory Γ A) :
    scalar (α_ X Y Z).hom = 1 := rfl

/-- The inverse associator has scalar `1`. -/
@[simp] theorem scalar_associator_inv (X Y Z : DeltaCategory Γ A) :
    scalar (α_ X Y Z).inv = 1 := rfl

/-- The left unitor has scalar `1`. -/
@[simp] theorem scalar_leftUnitor_hom (X : DeltaCategory Γ A) :
    scalar (λ_ X).hom = 1 := rfl

/-- The inverse left unitor has scalar `1`. -/
@[simp] theorem scalar_leftUnitor_inv (X : DeltaCategory Γ A) :
    scalar (λ_ X).inv = 1 := rfl

/-- The right unitor has scalar `1`. -/
@[simp] theorem scalar_rightUnitor_hom (X : DeltaCategory Γ A) :
    scalar (ρ_ X).hom = 1 := rfl

/-- The inverse right unitor has scalar `1`. -/
@[simp] theorem scalar_rightUnitor_inv (X : DeltaCategory Γ A) :
    scalar (ρ_ X).inv = 1 := rfl

/-- The degree of a tensor product is the product of the degrees. -/
@[simp] theorem as_tensorObj (X Y : DeltaCategory Γ A) : (X ⊗ Y).as = X.as * Y.as := rfl

/-- The unit object has degree `1`. -/
@[simp] theorem as_tensorUnit : (𝟙_ (DeltaCategory Γ A)).as = 1 := rfl

end Monoid

/-- For a group `Γ` the category `DeltaCategory Γ A` is a gr-category: the object of degree
`g⁻¹` is inverse to the object of degree `g`. -/
instance isCategoricalGroup [Group Γ] : IsCategoricalGroup (DeltaCategory Γ A) where
  isUnit_skeleton x := by
    induction x using _root_.Quotient.inductionOn with
    | h X =>
      refine ⟨⟨toSkeleton X, toSkeleton (of X.as⁻¹ : DeltaCategory Γ A), ?_, ?_⟩, rfl⟩
      · exact (Skeleton.toSkeleton_tensorObj X _).symm.trans
          (_root_.Quotient.sound (s := isIsomorphicSetoid _) ⟨isoOfEq (mul_inv_cancel X.as) 1⟩)
      · exact (Skeleton.toSkeleton_tensorObj _ X).symm.trans
          (_root_.Quotient.sound (s := isIsomorphicSetoid _) ⟨isoOfEq (inv_mul_cancel X.as) 1⟩)

/-- The braiding of `DeltaCategory Γ A` with the scalars of a bicharacter `b` of a
commutative monoid `Γ`: the isomorphism `X ⊗ Y ≅ Y ⊗ X` is the scalar `b X Y`. -/
@[instance_reducible]
def braidedOfBicharacter [CommMonoid Γ] (b : Γ → Γ → A)
    (hl : ∀ x y z, b (x * y) z = b x z * b y z) (hr : ∀ x y z, b x (y * z) = b x y * b x z) :
    BraidedCategory (DeltaCategory Γ A) where
  braiding X Y := isoOfEq (mul_comm X.as Y.as) (b X.as Y.as)
  braiding_naturality_right X {Y Z} f := hom_ext <| by
    change scalar f * b X.as Z.as = b X.as Y.as * scalar f
    rw [← as_eq_of_hom f, mul_comm]
  braiding_naturality_left {X Y} f Z := hom_ext <| by
    change scalar f * b Y.as Z.as = b X.as Z.as * scalar f
    rw [← as_eq_of_hom f, mul_comm]
  hexagon_forward X Y Z := hom_ext <| by
    change (1 : A) * (b X.as (Y.as * Z.as) * 1) = b X.as Y.as * (1 * b X.as Z.as)
    rw [hr, one_mul, mul_one, one_mul]
  hexagon_reverse X Y Z := hom_ext <| by
    change (1 : A) * (b (X.as * Y.as) Z.as * 1) = b Y.as Z.as * (1 * b X.as Z.as)
    rw [hl, one_mul, mul_one, one_mul, mul_comm]

/-- The braiding of `braidedOfBicharacter b` has the scalars of `b`. -/
theorem scalar_braiding_braidedOfBicharacter [CommMonoid Γ] (b : Γ → Γ → A)
    (hl : ∀ x y z, b (x * y) z = b x z * b y z) (hr : ∀ x y z, b x (y * z) = b x y * b x z)
    (X Y : DeltaCategory Γ A) :
    scalar (@BraidedCategory.braiding _ _ _ (braidedOfBicharacter b hl hr) X Y).hom =
      b X.as Y.as := rfl

/-- The pairing `(x, y) ↦ x y` of `ℤ/2` with itself, written multiplicatively: the sign rule of
super vector spaces, with value the generator exactly when both arguments are the generator. -/
def signPairing (x y : Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd y)

/-- The sign pairing is multiplicative in its first argument. -/
theorem signPairing_mul_left : ∀ x y z : Multiplicative (ZMod 2),
    signPairing (x * y) z = signPairing x z * signPairing y z := by
  decide

/-- The sign pairing is multiplicative in its second argument. -/
theorem signPairing_mul_right : ∀ x y z : Multiplicative (ZMod 2),
    signPairing x (y * z) = signPairing x y * signPairing x z := by
  decide

/-- The super lines: `ℤ/2`-graded lines with scalars `ℤ/2`, braided by the sign rule. Two odd
lines pass each other with the scalar `-1` (the generator), all other pairs with `1`. -/
@[instance_reducible]
def superBraided : BraidedCategory
    (DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  braidedOfBicharacter signPairing signPairing_mul_left signPairing_mul_right

end TensorCat.DeltaCategory
