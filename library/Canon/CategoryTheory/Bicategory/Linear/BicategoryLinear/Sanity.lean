import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.ArrowConjunction
import Canon.Lemmas.Bicategory.Examples
import Canon.Lemmas.Bicategory.LinearisationLinear
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# Tests for linear bicategories

* Juxtaposition of 2-morphisms is bilinear, and a bicategory in which it is bilinear is linear.
* The delooping of a linear monoidal category, in particular of the modules over a commutative
  ring, and the linearisation of a category are linear bicategories.
* The locally linear bicategories are the linear ones with finite-dimensional spaces of
  2-morphisms.  The finite-dimensional vector spaces over a field have finite-dimensional spaces
  of morphisms, and their delooping is such a bicategory; all vector spaces do not.
* Conjugating the scalars on some 2-morphisms of a bicategory with two objects, or whiskering
  by a multiplicative map that is not additive, from either side, gives linear categories of
  1-morphisms in a bicategory that is not linear.
-/

namespace CategoryTheory

open Bicategory

universe w w' v u

section Juxtaposition

variable (k : Type w) [CommRing k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- Juxtaposition of 2-morphisms is additive in the first variable. -/
theorem BicategoryLinear.juxtaposition_add_left [BicategoryLinear k B] {a b c : B}
    {f g : a ⟶ b} {f' g' : b ⟶ c} (η η' : f ⟶ g) (θ : f' ⟶ g') :
    (η + η') ▷ f' ≫ g ◁ θ = (η ▷ f' ≫ g ◁ θ) + (η' ▷ f' ≫ g ◁ θ) := by
  rw [BicategoryLinear.add_whiskerRight (k := k), Preadditive.add_comp]

/-- Juxtaposition of 2-morphisms is `k`-linear in each variable. -/
theorem BicategoryLinear.juxtaposition_smul [BicategoryLinear k B] {a b c : B}
    {f g : a ⟶ b} {f' g' : b ⟶ c} (r s : k) (η : f ⟶ g) (θ : f' ⟶ g') :
    (r • η) ▷ f' ≫ g ◁ (s • θ) = (r * s) • (η ▷ f' ≫ g ◁ θ) := by
  rw [BicategoryLinear.smul_whiskerRight, BicategoryLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

/-- Juxtaposition of 2-morphisms is additive in the second variable. -/
theorem BicategoryLinear.juxtaposition_add_right [BicategoryLinear k B] {a b c : B}
    {f g : a ⟶ b} {f' g' : b ⟶ c} (η : f ⟶ g) (θ θ' : f' ⟶ g') :
    η ▷ f' ≫ g ◁ (θ + θ') = η ▷ f' ≫ g ◁ θ + η ▷ f' ≫ g ◁ θ' := by
  rw [BicategoryLinear.whiskerLeft_add (k := k), Preadditive.comp_add]

/-- Juxtaposition with the 2-morphism `0` is `0`. -/
theorem BicategoryLinear.zero_juxtaposition [BicategoryLinear k B] {a b c : B}
    {f g : a ⟶ b} {f' g' : b ⟶ c} (θ : f' ⟶ g') : (0 : f ⟶ g) ▷ f' ≫ g ◁ θ = 0 := by
  have h0 : (0 : f ⟶ g) ▷ f' = 0 := by
    rw [← zero_smul k (0 : f ⟶ g), BicategoryLinear.smul_whiskerRight, zero_smul]
  rw [h0, Limits.zero_comp]

/-- A bicategory with linear categories of 1-morphisms in which juxtaposition of 2-morphisms is
bilinear is linear. -/
theorem BicategoryLinear.of_juxtaposition_bilinear
    (addLeft : ∀ {a b c : B} {f g : a ⟶ b} {f' g' : b ⟶ c} (η η' : f ⟶ g) (θ : f' ⟶ g'),
      (η + η') ▷ f' ≫ g ◁ θ = (η ▷ f' ≫ g ◁ θ) + (η' ▷ f' ≫ g ◁ θ))
    (addRight : ∀ {a b c : B} {f g : a ⟶ b} {f' g' : b ⟶ c} (η : f ⟶ g) (θ θ' : f' ⟶ g'),
      η ▷ f' ≫ g ◁ (θ + θ') = η ▷ f' ≫ g ◁ θ + η ▷ f' ≫ g ◁ θ')
    (smul : ∀ {a b c : B} {f g : a ⟶ b} {f' g' : b ⟶ c} (r s : k) (η : f ⟶ g) (θ : f' ⟶ g'),
      (r • η) ▷ f' ≫ g ◁ (s • θ) = (r * s) • (η ▷ f' ≫ g ◁ θ)) :
    BicategoryLinear k B where
  whiskerLeft_add f _ _ θ θ' := by simpa using addRight (𝟙 f) θ θ'
  whiskerLeft_smul f _ _ r θ := by simpa using smul 1 r (𝟙 f) θ
  add_whiskerRight η η' h := by simpa using addLeft η η' (𝟙 h)
  smul_whiskerRight r η h := by simpa using smul r 1 η (𝟙 h)

end Juxtaposition

/-- A locally linear bicategory with finite-dimensional spaces of 2-morphisms is linear. -/
theorem BicategoryLinear.of_locallyLinear (K : Type w) [Field K] {B : Type u}
    [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear K (a ⟶ b)]
    [LocallyLinear K B] : BicategoryLinear K B :=
  ⟨LocallyLinear.whiskerLeft_add (k := K), LocallyLinear.whiskerLeft_smul,
    LocallyLinear.add_whiskerRight (k := K), LocallyLinear.smul_whiskerRight⟩

/-- A bicategory is locally linear exactly if it is linear and its spaces of 2-morphisms are
finite-dimensional. -/
theorem locallyLinear_iff (K : Type w) [Field K] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear K (a ⟶ b)] :
    LocallyLinear K B ↔ BicategoryLinear K B ∧ ∀ a b : B, Linear.HomFinite K (a ⟶ b) :=
  ⟨fun h => ⟨.of_locallyLinear K, h.homFinite⟩, fun ⟨h, hfin⟩ =>
    ⟨hfin, h.whiskerLeft_add, h.whiskerLeft_smul, h.add_whiskerRight, h.smul_whiskerRight⟩⟩

section Examples

open MonoidalCategory

/-- The delooping of a `k`-linear monoidal category is a `k`-linear bicategory. -/
theorem bicategoryLinear_monoidalSingleObj (k : Type w) [CommRing k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [hC : Preadditive C] [MonoidalPreadditive C]
    [hk : Linear k C] [MonoidalLinear k C] :
    @BicategoryLinear k _ (MonoidalSingleObj C) _ (fun _ _ => hC) (fun _ _ => hk) := by
  let _ : ∀ a b : MonoidalSingleObj C, Preadditive (a ⟶ b) := fun _ _ => hC
  let _ : ∀ a b : MonoidalSingleObj C, Linear k (a ⟶ b) := fun _ _ => hk
  constructor
  · intros; exact MonoidalPreadditive.whiskerLeft_add (C := C) _ _
  · intros; exact MonoidalLinear.whiskerLeft_smul (C := C) _ _ _
  · intros; exact MonoidalPreadditive.add_whiskerRight (C := C) _ _
  · intros; exact MonoidalLinear.smul_whiskerRight (C := C) _ _ _

/-- The delooping of the category of modules over a commutative ring `k` is `k`-linear. -/
theorem bicategoryLinear_moduleCat (k : Type u) [CommRing k] :
    @BicategoryLinear k _ (MonoidalSingleObj (ModuleCat.{u} k)) _
      (fun _ _ => inferInstanceAs (Preadditive (ModuleCat.{u} k)))
      (fun _ _ => inferInstanceAs (Linear k (ModuleCat.{u} k))) :=
  bicategoryLinear_monoidalSingleObj k (ModuleCat.{u} k)

/-- The linearisation over `R` of a category, whose 2-morphisms from a morphism to itself are
the scalars, is an `R`-linear bicategory. -/
theorem bicategoryLinear_linearisation (R : Type u) [CommRing R] (C : Type w) [Category.{v} C] :
    BicategoryLinear R (Linearisation R C) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- In the linearisation the scalar of a juxtaposition is the product of the scalars. -/
theorem scalar_juxtaposition_linearisation (R : Type u) [CommRing R] (C : Type w)
    [Category.{v} C] {a b c : Linearisation R C} {f g : a ⟶ b} {f' g' : b ⟶ c} (η : f ⟶ g)
    (θ : f' ⟶ g') :
    Linearisation.scalar (η ▷ f' ≫ g ◁ θ) =
      Linearisation.scalar η * Linearisation.scalar θ :=
  rfl

end Examples

section HomFinite

variable (k : Type u) [Field k]

/-- The morphisms between two finite-dimensional vector spaces over a field form a
finite-dimensional vector space. -/
theorem homFinite_fgModuleCat : Linear.HomFinite k (FGModuleCat.{u} k) :=
  ⟨fun _ _ => inferInstance⟩

/-- The dimension of the space of morphisms between two finite-dimensional vector spaces is the
product of their dimensions. -/
theorem finrank_hom_fgModuleCat (V W : FGModuleCat.{u} k) :
    Module.finrank k (V ⟶ W) = Module.finrank k V * Module.finrank k W := by
  rw [← Module.finrank_linearMap k k V W]
  exact (InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv).finrank_eq

/-- In the category of all vector spaces over a field, the morphisms from the field to a space of
infinite dimension form a space of infinite dimension. -/
theorem not_homFinite_moduleCat : ¬ Linear.HomFinite k (ModuleCat.{u} k) := fun h => by
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have : FiniteDimensional k (k →ₗ[k] ℕ →₀ k) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k) (M := ModuleCat.of k k)
      (N := ModuleCat.of k (ℕ →₀ k)))
  have : FiniteDimensional k (ℕ →₀ k) :=
    Module.Finite.equiv (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))
  exact (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))).not_infinite
    inferInstance

/-- The delooping of the category of finite-dimensional vector spaces is locally linear. -/
theorem locallyLinear_fgModuleCat :
    @LocallyLinear k _ (MonoidalSingleObj (FGModuleCat.{u} k)) _
      (fun _ _ => inferInstanceAs (Preadditive (FGModuleCat.{u} k)))
      (fun _ _ => inferInstanceAs (Linear k (FGModuleCat.{u} k))) :=
  (@locallyLinear_iff k _ (MonoidalSingleObj (FGModuleCat.{u} k)) _ (fun _ _ => _) fun _ _ => _).2
    ⟨bicategoryLinear_monoidalSingleObj k (FGModuleCat.{u} k), fun _ _ => homFinite_fgModuleCat k⟩

end HomFinite

section NonExample

/-- The scalars of the 2-morphisms of `ArrowBicat ℂ` between 1-morphisms into `a`: the
identity for the first object and complex conjugation for the second. -/
def arrowTwist (a : ArrowBicat ℂ) : ℂ →+* ℂ :=
  bif a.isSecond then starRingEnd ℂ else RingHom.id ℂ

/-- The categories of 1-morphisms of `ArrowBicat ℂ` with the twisted scalars are linear. -/
@[instance_reducible]
def arrowTwistLinear (a b : ArrowBicat ℂ) : Linear ℂ (a ⟶ b) where
  homModule _ _ := Module.compHom ℂ (arrowTwist b)
  smul_comp _ _ _ r x y := @mul_assoc ℂ _ (arrowTwist b r) x y
  comp_smul _ _ _ x r y := @mul_left_comm ℂ _ x (arrowTwist b r) y

attribute [local instance] arrowTwistLinear

/-- A bicategory whose categories of 1-morphisms are linear need not be linear: with scalars
conjugated on the 2-morphisms into the second object, whiskering with the 1-morphism from the
first object to the second is additive and takes `i • 1` to `i`, not to `i • 1`. -/
theorem not_bicategoryLinear_arrowTwist : ¬ BicategoryLinear ℂ (ArrowBicat ℂ) := by
  intro h
  have h1 := h.smul_whiskerRight Complex.I (𝟙 (𝟙 (ArrowBicat.src ℂ))) (ArrowBicat.arrow ℂ)
  have h2 : Complex.I * 1 = (starRingEnd ℂ) Complex.I * 1 := h1
  have h3 : (1 : ℝ) = -(1 : ℝ) := by simpa using congrArg Complex.im h2
  linarith

/-- The scalars twisted by the source of the 1-morphisms in place of the target. -/
@[instance_reducible]
def arrowSourceTwistLinear (a b : ArrowBicat ℂ) : Linear ℂ (a ⟶ b) where
  homModule _ _ := Module.compHom ℂ (arrowTwist a)
  smul_comp _ _ _ r x y := @mul_assoc ℂ _ (arrowTwist a r) x y
  comp_smul _ _ _ x r y := @mul_left_comm ℂ _ x (arrowTwist a r) y

/-- With the scalars conjugated on the 2-morphisms out of the second object, whiskering on the
left with the 1-morphism from the first object to the second does not commute with scalars. -/
theorem not_bicategoryLinear_arrowSourceTwist :
    ¬ @BicategoryLinear ℂ _ (ArrowBicat ℂ) _ _ arrowSourceTwistLinear := by
  intro h
  have h1 := @BicategoryLinear.whiskerLeft_smul ℂ _ (ArrowBicat ℂ) _ _ arrowSourceTwistLinear h
    _ _ _ (ArrowBicat.arrow ℂ) _ _ Complex.I (𝟙 (𝟙 (ArrowBicat.tgt ℂ)))
  have h2 : (starRingEnd ℂ) Complex.I * 1 = Complex.I * 1 := h1
  have h3 : -(1 : ℝ) = 1 := by simpa using congrArg Complex.im h2
  linarith

/-- When whiskering on the left with one arrow sends a pair of bits to its conjunction, the
other three laws hold and whiskering on the left does not preserve sums: the bicategory is not
linear over the field with two elements. -/
theorem not_bicategoryLinear_arrowConjunction :
    ¬ BicategoryLinear (ZMod 2) ArrowConjunction := fun h =>
  ArrowConjunction.arrow_whiskerLeft_add_ne
    (h.whiskerLeft_add ArrowConjunction.arrow (ArrowConjunction.cell (1, 0))
      (ArrowConjunction.cell (0, 1)))

open Bicategory.Opposite Opposite

/-- The 2-morphisms of the opposite of `ArrowConjunction` are pairs of bits as well. -/
def opCellEquiv {a b : ArrowConjunctionᵒᵖ} (f g : a ⟶ b) : (f ⟶ g) ≃ (f.unop ⟶ g.unop) :=
  ⟨Hom2.unop2, Hom2.op2', fun _ => rfl, fun _ => rfl⟩

/-- The categories of 1-morphisms of the opposite are preadditive. -/
@[instance_reducible]
def opPreadditive (a b : ArrowConjunctionᵒᵖ) : Preadditive (a ⟶ b) where
  homGroup f g := (opCellEquiv f g).addCommGroup
  add_comp _ _ _ _ _ _ := congrArg Hom2.op2' (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := congrArg Hom2.op2' (Preadditive.comp_add _ _ _ _ _ _)

attribute [local instance] opPreadditive

/-- The categories of 1-morphisms of the opposite are linear over the field with two elements. -/
@[instance_reducible]
def opLinear (a b : ArrowConjunctionᵒᵖ) : Linear (ZMod 2) (a ⟶ b) where
  homModule f g := (opCellEquiv f g).module (ZMod 2)
  smul_comp _ _ _ _ _ _ := congrArg Hom2.op2' (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := congrArg Hom2.op2' (Linear.comp_smul _ _ _ _ _ _)

attribute [local instance] opLinear

/-- In the opposite bicategory it is whiskering on the right that does not preserve sums. -/
theorem not_bicategoryLinear_arrowConjunction_op :
    ¬ BicategoryLinear (ZMod 2) ArrowConjunctionᵒᵖ := fun h =>
  ArrowConjunction.arrow_whiskerLeft_add_ne
    (congrArg Hom2.unop2 (h.add_whiskerRight (op2 (ArrowConjunction.cell (1, 0)))
      (op2 (ArrowConjunction.cell (0, 1))) ArrowConjunction.arrow.op))

end NonExample

end CategoryTheory
