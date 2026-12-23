import Canon.CategoryTheory.Monoidal.Comonoid
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for comonoids in a monoidal category

* The comonoids of `V` are the comonoid objects of Mathlib: `equivComon`.
* In the category of types with the cartesian product every type is a comonoid by its diagonal
  map, and these are the only comonoids there: `diagonal`, `comul_apply`, `eq_diagonal`.
* In the opposite of the category of types the comonoids are the monoids: `ofMonoid`,
  `opMul_assoc_and_one`.
* Maps that violate one of the three laws are not comultiplications: `not_exists_comul_const_snd`,
  `not_exists_comul_const_fst`, `not_exists_comul_nonassoc`.
-/

namespace CategoryTheory.Comonoid

open MonoidalCategory Opposite

universe v u

section Mathlib

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The comonoids of `V` correspond to the comonoid objects of Mathlib, with the same object,
comultiplication and counit. -/
def equivComon : Comonoid V ≃ Comon V where
  toFun M :=
    { X := M.obj
      comon :=
        { counit := M.counit
          comul := M.comul
          counit_comul := by
            rw [← cancel_mono (λ_ M.obj).hom, Category.assoc, M.counit_left, Iso.inv_hom_id]
          comul_counit := by
            rw [← cancel_mono (ρ_ M.obj).hom, Category.assoc, M.counit_right, Iso.inv_hom_id]
          comul_assoc := by
            rw [← M.coassoc] } }
  invFun M :=
    { obj := M.X
      comul := ComonObj.comul
      counit := ComonObj.counit
      coassoc := (ComonObj.comul_assoc M.X).symm
      counit_left := by
        rw [← Category.assoc, ComonObj.counit_comul, Iso.inv_hom_id]
      counit_right := by
        rw [← Category.assoc, ComonObj.comul_counit, Iso.inv_hom_id] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with Mathlib keeps the object, the comultiplication and the counit. -/
theorem equivComon_apply (M : Comonoid V) :
    (equivComon M).X = M.obj ∧ ComonObj.comul (X := (equivComon M).X) = M.comul ∧
      ComonObj.counit (X := (equivComon M).X) = M.counit :=
  ⟨rfl, rfl, rfl⟩

/-- The unit object is a comonoid: its comultiplication is the inverse of the unitor
`𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V` and its counit is the identity. -/
def unit (V : Type u) [Category.{v} V] [MonoidalCategory V] : Comonoid V :=
  equivComon.symm { X := 𝟙_ V, comon := ComonObj.instTensorUnit V }

/-- The comultiplication and the counit of the unit object. -/
theorem unit_comul_counit :
    (unit V).comul = (λ_ (𝟙_ V)).inv ∧ (unit V).counit = 𝟙 (𝟙_ V) :=
  ⟨rfl, rfl⟩

end Mathlib

section Types

/-- Every type is a comonoid in the category of types with the cartesian product: the
comultiplication is the diagonal map and the counit is the map to the one-point type. -/
def diagonal (X : Type u) : Comonoid (Type u) where
  obj := X
  comul := TypeCat.ofHom fun x => (x, x)
  counit := TypeCat.ofHom fun _ => PUnit.unit
  coassoc := rfl
  counit_left := rfl
  counit_right := rfl

/-- In the category of types the comultiplication of every comonoid is the diagonal map. -/
theorem comul_apply (M : Comonoid (Type u)) (x : M.obj) : M.comul x = (x, x) :=
  Prod.ext (types_congr_hom M.counit_right x) (types_congr_hom M.counit_left x)

/-- A comonoid in the category of types is determined by its underlying type. -/
theorem eq_diagonal (M : Comonoid (Type u)) : M = diagonal M.obj := by
  obtain ⟨X, δ, ε, h₁, h₂, h₃⟩ := M
  have hδ : δ = (diagonal X).comul :=
    ConcreteCategory.hom_ext _ _ fun x => comul_apply ⟨X, δ, ε, h₁, h₂, h₃⟩ x
  have hε : ε = (diagonal X).counit :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  subst hδ hε
  rfl

/-- On the type with two elements, the map `x ↦ (x, true)` is not the comultiplication of a
comonoid: the left counit law would fail. -/
theorem not_exists_comul_const_snd :
    ¬∃ M : Comonoid Type, (⟨M.obj, M.comul⟩ : Σ X : Type, X ⟶ X ⊗ X) =
      ⟨Bool, TypeCat.ofHom fun x => (x, true)⟩ := by
  rintro ⟨M, h⟩
  have h' := comul_apply M
  obtain ⟨X, δ, ε, h₁, h₂, h₃⟩ := M
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h4 : true = false := congrArg _root_.Prod.snd (h' false)
  exact absurd h4 (by decide)

/-- On the type with two elements, the map `x ↦ (true, x)` is not the comultiplication of a
comonoid: the right counit law would fail. -/
theorem not_exists_comul_const_fst :
    ¬∃ M : Comonoid Type, (⟨M.obj, M.comul⟩ : Σ X : Type, X ⟶ X ⊗ X) =
      ⟨Bool, TypeCat.ofHom fun x => (true, x)⟩ := by
  rintro ⟨M, h⟩
  have h' := comul_apply M
  obtain ⟨X, δ, ε, h₁, h₂, h₃⟩ := M
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h4 : true = false := congrArg _root_.Prod.fst (h' false)
  exact absurd h4 (by decide)

end Types

section OppositeTypes

/-- A monoid `A` is a comonoid in the opposite of the category of types: the comultiplication is
the multiplication `A × A → A` and the counit is the map from the one-point type to the unit
of `A`, both read in the opposite category. -/
def ofMonoid (A : Type u) [Monoid A] : Comonoid (Type u)ᵒᵖ where
  obj := op A
  comul := Quiver.Hom.op (X := A ⊗ A) (Y := A) (TypeCat.ofHom fun p => p.1 * p.2)
  counit := Quiver.Hom.op (X := 𝟙_ (Type u)) (Y := A) (TypeCat.ofHom fun _ => 1)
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

/-- The binary operation on the underlying type of a comonoid in the opposite of the category
of types. -/
def opMul (M : Comonoid (Type u)ᵒᵖ) (a b : M.obj.unop) : M.obj.unop :=
  M.comul.unop (a, b)

/-- The distinguished element of the underlying type of a comonoid in the opposite of the
category of types. -/
def opOne (M : Comonoid (Type u)ᵒᵖ) : M.obj.unop :=
  M.counit.unop PUnit.unit

/-- The operation of the comonoid of a monoid is its multiplication, and the distinguished
element is its unit. -/
theorem opMul_ofMonoid (A : Type u) [Monoid A] (a b : A) :
    opMul (ofMonoid A) a b = a * b ∧ opOne (ofMonoid A) = (1 : A) :=
  ⟨rfl, rfl⟩

/-- A comonoid in the opposite of the category of types is a monoid: its operation is
associative and its distinguished element is a unit on both sides. -/
theorem opMul_assoc_and_one (M : Comonoid (Type u)ᵒᵖ) (a b c : M.obj.unop) :
    opMul M (opMul M a b) c = opMul M a (opMul M b c) ∧ opMul M (opOne M) a = a ∧
      opMul M a (opOne M) = a :=
  ⟨types_congr_hom (congrArg Quiver.Hom.unop M.coassoc) (a, b, c),
    types_congr_hom (congrArg Quiver.Hom.unop M.counit_left) a,
    types_congr_hom (congrArg Quiver.Hom.unop M.counit_right) a⟩

/-- On the integers, the operation `(a, b) ↦ a + b + a ^ 2 * b ^ 2`, for which `0` is a unit on
both sides, is not the comultiplication of a comonoid in the opposite of the category of types:
it is not associative. -/
theorem not_exists_comul_nonassoc :
    ¬∃ M : Comonoid Typeᵒᵖ, (⟨M.obj, M.comul⟩ : Σ X : Typeᵒᵖ, X ⟶ X ⊗ X) =
      ⟨op ℤ, Quiver.Hom.op (X := ℤ ⊗ ℤ) (Y := ℤ)
        (TypeCat.ofHom fun p => p.1 + p.2 + p.1 ^ 2 * p.2 ^ 2)⟩ := by
  rintro ⟨M, h⟩
  have h' := opMul_assoc_and_one M
  obtain ⟨X, δ, ε, h₁, h₂, h₃⟩ := M
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  have h3 := (h' (1 : ℤ) 1 2).1
  simp only [opMul] at h3
  change ((1 : ℤ) + 1 + 1 ^ 2 * 1 ^ 2) + 2 + (1 + 1 + 1 ^ 2 * 1 ^ 2) ^ 2 * 2 ^ 2 =
    1 + (1 + 2 + 1 ^ 2 * 2 ^ 2) + 1 ^ 2 * (1 + 2 + 1 ^ 2 * 2 ^ 2) ^ 2 at h3
  norm_num at h3

end OppositeTypes

end CategoryTheory.Comonoid
