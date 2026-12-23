/-
Tests for locally preadditive bicategories.
-/
import Canon.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.FormalSums
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.Hcomp
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for locally preadditive bicategories

* Examples: the one-object bicategory of the modules over a commutative ring with the tensor
  product; more generally the one-object bicategory of a monoidal category is locally
  preadditive exactly when the tensor product is additive in each variable. A two-object
  example: the bicategory `ArrowBicat R` of a commutative ring `R`, for instance the field with
  five elements, whose 2-morphisms are scalars that whiskering does not change.
* Non-example: the one-object bicategory of the abelian groups with the cartesian product as
  monoidal structure, in which whiskering the zero map by a non-zero group is not zero.
* Properties: the condition says that composition with a fixed 1-morphism on either side is an
  additive functor; whiskering preserves zero and finite sums; horizontal composition of
  2-morphisms is additive in each variable.
* The additive completion: for a locally preadditive bicategory the formal finite direct sums
  of 1-morphisms, with the matrices of 2-morphisms, form a bicategory
  (`FormalSums.bicategory`), which is again locally preadditive and in which any finite family
  of parallel 1-morphisms has a direct sum.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section SingleObj

attribute [local instance] singleObjHomPreadditive

/-- The one-object bicategory of the modules over a commutative ring, with composition the
tensor product, is locally preadditive. -/
theorem moduleCat_singleObj_locallyPreadditive (R : Type u) [CommRing R] :
    LocallyPreadditive (MonoidalSingleObj (ModuleCat.{u} R)) :=
  locallyPreadditive_singleObj _

/-- The one-object bicategory of a monoidal category with preadditive morphism groups is
locally preadditive exactly when the tensor product is additive in each variable. -/
theorem singleObj_locallyPreadditive_iff (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] : LocallyPreadditive (MonoidalSingleObj C) ↔ MonoidalPreadditive C :=
  ⟨fun _ => monoidalPreadditive_of_locallyPreadditive_singleObj C,
    fun _ => locallyPreadditive_singleObj C⟩

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

/-- The one-object bicategory of the abelian groups with the cartesian product as composition
is not locally preadditive. -/
theorem addCommGrp_cartesian_not_locallyPreadditive :
    ¬ LocallyPreadditive (MonoidalSingleObj AddCommGrpCat.{0}) :=
  not_locallyPreadditive_singleObj_of_cartesian _ (AddCommGrpCat.of ℤ) id_int_ne_zero

end SingleObj

section Properties

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- Local preadditivity says that composition with a fixed 1-morphism, before or after, is an
additive functor between the categories of 1-morphisms. -/
theorem locallyPreadditive_iff_comp_additive :
    LocallyPreadditive B ↔
      (∀ {a b : B} (f : a ⟶ b) (c : B), (precomp c f).Additive) ∧
        ∀ (a : B) {b c : B} (g : b ⟶ c), (postcomp a g).Additive :=
  locallyPreadditive_iff_additive

variable [LocallyPreadditive B] {a b c : B}

/-- Whiskering the zero 2-morphism on the left gives zero. -/
theorem whiskerLeft_zero_eq (f : a ⟶ b) (g h : b ⟶ c) : f ◁ (0 : g ⟶ h) = 0 :=
  whiskerLeft_zero f g h

/-- Whiskering the zero 2-morphism on the right gives zero. -/
theorem zero_whiskerRight_eq (f g : a ⟶ b) (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 :=
  zero_whiskerRight f g h

/-- Left whiskering commutes with finite sums. -/
theorem whiskerLeft_finset_sum {ι : Type*} (s : Finset ι) (f : a ⟶ b) {g h : b ⟶ c}
    (η : ι → (g ⟶ h)) : f ◁ (∑ i ∈ s, η i) = ∑ i ∈ s, f ◁ η i :=
  whiskerLeft_sum s f η

/-- Right whiskering commutes with finite sums. -/
theorem finset_sum_whiskerRight {ι : Type*} (s : Finset ι) {f g : a ⟶ b} (η : ι → (f ⟶ g))
    (h : b ⟶ c) : (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  sum_whiskerRight s η h

/-- Horizontal composition of 2-morphisms is additive in the first variable. -/
theorem hcomp_add_left {f f' : a ⟶ b} {g g' : b ⟶ c} (η η' : f ⟶ f') (θ : g ⟶ g') :
    (η + η') ▷ g ≫ f' ◁ θ = η ▷ g ≫ f' ◁ θ + η' ▷ g ≫ f' ◁ θ :=
  hcomp₂_add_left η η' θ

/-- Horizontal composition of 2-morphisms is additive in the second variable. -/
theorem hcomp_add_right {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ θ' : g ⟶ g') :
    η ▷ g ≫ f' ◁ (θ + θ') = η ▷ g ≫ f' ◁ θ + η ▷ g ≫ f' ◁ θ' :=
  hcomp₂_add_right η θ θ'

end Properties

section TwoObjects

/-- The two-object bicategory `ArrowBicat R` of a commutative ring `R`, whose 2-morphisms are
the elements of `R` and in which whiskering by a 1-morphism does not change the scalar, is
locally preadditive. -/
theorem arrowBicat_locallyPreadditive (R : Type u) [CommRing R] :
    LocallyPreadditive (ArrowBicat R) :=
  ArrowBicat.locallyPreadditive R

/-- The two-object bicategory of scalars of the field with five elements is locally
preadditive. -/
theorem arrowBicat_zmod_five_locallyPreadditive : LocallyPreadditive (ArrowBicat (ZMod 5)) :=
  ArrowBicat.locallyPreadditive (ZMod 5)

/-- In the two-object bicategory of scalars of a commutative ring, whiskering a scalar by the
1-morphism from the first object to the second, on either side, gives the same scalar. -/
theorem arrowBicat_whisker (R : Type u) [CommRing R] (r : R) :
    ArrowBicat.arrow R ◁ (show 𝟙 (ArrowBicat.tgt R) ⟶ 𝟙 (ArrowBicat.tgt R) from r) =
        (show ArrowBicat.arrow R ≫ 𝟙 _ ⟶ ArrowBicat.arrow R ≫ 𝟙 _ from r) ∧
      (show 𝟙 (ArrowBicat.src R) ⟶ 𝟙 (ArrowBicat.src R) from r) ▷ ArrowBicat.arrow R =
        (show 𝟙 _ ≫ ArrowBicat.arrow R ⟶ 𝟙 _ ≫ ArrowBicat.arrow R from r) :=
  ⟨rfl, rfl⟩

end TwoObjects

section Completion

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The additive completion of a locally preadditive bicategory `B`, the bicategory of the
formal finite direct sums of 1-morphisms of `B` with the matrices of 2-morphisms of `B`, is
again locally preadditive. -/
theorem formalSums_locallyPreadditive :
    @LocallyPreadditive (FormalSums B) (FormalSums.bicategory B) fun a b =>
      (inferInstance : Preadditive (Mat_ (a.as ⟶ b.as))) :=
  FormalSums.locallyPreadditive

/-- In the additive completion of a locally preadditive bicategory, any finite family of
1-morphisms between two objects has a direct sum. -/
theorem formalSums_hasFiniteBiproducts (a b : FormalSums B) :
    letI := FormalSums.bicategory B
    letI : Preadditive (a ⟶ b) := (inferInstance : Preadditive (Mat_ (a.as ⟶ b.as)))
    Limits.HasFiniteBiproducts (a ⟶ b) :=
  (inferInstance : Limits.HasFiniteBiproducts (Mat_ (a.as ⟶ b.as)))

end Completion

end CategoryTheory.Bicategory
