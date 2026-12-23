/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals and half-braidings

Lemmas on Mathlib's half-braidings and exact pairings from which the duals of the centre of a
rigid monoidal category are built.

* `CategoryTheory.ExactPairing.rotate`: for an exact pairing of `A` and `B`, a morphism
  `Z ⊗ A ⟶ A ⊗ Z` is bent into a morphism `B ⊗ Z ⟶ Z ⊗ B`.
* `CategoryTheory.lax_hom_inv_id`, `CategoryTheory.lax_inv_hom_id`: a natural, multiplicative
  and unital family `Y ⊗ U ⟶ U ⊗ Y` is invertible at every object with a left dual.
* `CategoryTheory.HalfBraiding.rotate_inv_naturality`, `rotate_inv_monoidal`, `rotate_inv_unit`:
  the inverses of a half-braiding on `X`, bent along an exact pairing of `X` and `X'`, form
  such a family on `X'`.
* `CategoryTheory.HalfBraiding.coevaluation_comm`, `evaluation_comm`: the coevaluation and the
  evaluation commute with the half-braidings.
* `CategoryTheory.ExactPairing.rotate_braiding_inv`: in a braided category the inverse braiding
  of `X`, bent along a pairing of `X` with `X'`, is the braiding of `X'`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace HalfBraiding

/-- The half-braiding at the unit object is the canonical isomorphism. -/
theorem β_tensorUnit_hom_eq {X : C} (b : HalfBraiding X) :
    (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h := b.monoidal (𝟙_ C) (𝟙_ C)
  have n := b.naturality (λ_ (𝟙_ C)).hom
  rw [h] at n
  have e : (b.β (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom := by
    rw [← whiskerRight_iff, ← cancel_epi (α_ X (𝟙_ C) (𝟙_ C)).inv,
      ← cancel_mono (b.β (𝟙_ C)).hom]
    calc ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ ((b.β (𝟙_ C)).hom ≫ (λ_ X).hom) ▷ 𝟙_ C) ≫ (b.β (𝟙_ C)).hom
        = ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (b.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom ≫
            𝟙_ C ◁ (b.β (𝟙_ C)).hom ≫ (α_ (𝟙_ C) (𝟙_ C) X).inv) ≫ (λ_ (𝟙_ C)).hom ▷ X := by
          rw [id_whiskerLeft]; monoidal
      _ = ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X).hom ▷ 𝟙_ C) ≫ (b.β (𝟙_ C)).hom := by
          rw [← n]; monoidal
  rw [← e]; simp

/-- The inverse of the half-braiding at a tensor product. -/
theorem monoidal_inv {X : C} (b : HalfBraiding X) (U V : C) :
    (b.β (U ⊗ V)).inv =
      (α_ U V X).hom ≫ U ◁ (b.β V).inv ≫ (α_ U X V).inv ≫ (b.β U).inv ▷ V ≫
        (α_ X U V).hom := by
  apply Iso.inv_ext
  rw [b.monoidal]
  simp

end HalfBraiding

/-- Bending along an exact pairing of `A` and `B`: a morphism `m : Z ⊗ A ⟶ A ⊗ Z` gives the
morphism `B ⊗ Z ⟶ Z ⊗ B` that creates `A ⊗ B` on the right by the coevaluation, applies `m`
in the middle and removes `B ⊗ A` on the left by the evaluation. -/
def ExactPairing.rotate (A B : C) [ExactPairing A B] {Z : C} (m : Z ⊗ A ⟶ A ⊗ Z) :
    B ⊗ Z ⟶ Z ⊗ B :=
  𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ⊗≫ B ◁ m ▷ B ⊗≫ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _

open ExactPairing

/-- The bent morphism written out: the coherence isomorphisms are left implicit. -/
theorem ExactPairing.rotate_eq (A B : C) [ExactPairing A B] {Z : C} (m : Z ⊗ A ⟶ A ⊗ Z) :
    rotate A B m = 𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ⊗≫ B ◁ m ▷ B ⊗≫ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _ :=
  rfl

/-- The bent morphism with every associator and unitor shown. -/
theorem ExactPairing.rotate_eq_comp (A B : C) [ExactPairing A B] {Z : C} (m : Z ⊗ A ⟶ A ⊗ Z) :
    rotate A B m =
      (ρ_ (B ⊗ Z)).inv ≫ (B ⊗ Z) ◁ η_ A B ≫ (α_ B Z (A ⊗ B)).hom ≫ B ◁ (α_ Z A B).inv ≫
        B ◁ m ▷ B ≫ B ◁ (α_ A Z B).hom ≫ (α_ B A (Z ⊗ B)).inv ≫ ε_ A B ▷ (Z ⊗ B) ≫
          (λ_ (Z ⊗ B)).hom := by
  dsimp only [rotate]; monoidal

section Rotate

variable (A B : C) [ExactPairing A B] {Z : C}

/-- A morphism `m` followed on one side of the coevaluation is the bent morphism on the other
side. -/
theorem ExactPairing.coevaluation_rotate (m : Z ⊗ A ⟶ A ⊗ Z) :
    (λ_ Z).inv ≫ η_ A B ▷ Z ≫ (α_ A B Z).hom ≫ A ◁ rotate A B m =
      (ρ_ Z).inv ≫ Z ◁ η_ A B ≫ (α_ Z A B).inv ≫ m ▷ B ≫ (α_ A Z B).hom := by
  rw [rotate_eq]
  calc (λ_ Z).inv ≫ η_ A B ▷ Z ≫ (α_ A B Z).hom ≫ A ◁ (𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ⊗≫
        B ◁ m ▷ B ⊗≫ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _)
      = 𝟙 _ ⊗≫ (η_ A B ▷ (Z ⊗ 𝟙_ C) ≫ (A ⊗ B) ◁ (Z ◁ η_ A B)) ⊗≫ A ◁ B ◁ m ▷ B ⊗≫
          A ◁ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ A B ⊗≫ (η_ A B ▷ ((Z ⊗ A) ⊗ B) ≫ (A ⊗ B) ◁ (m ▷ B)) ⊗≫
          A ◁ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ A B ⊗≫ m ▷ B ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ▷ (Z ⊗ B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The bent morphism on one side of the evaluation is the morphism `m` on the other side. -/
theorem ExactPairing.rotate_evaluation (m : Z ⊗ A ⟶ A ⊗ Z) :
    rotate A B m ▷ A ≫ (α_ Z B A).hom ≫ Z ◁ ε_ A B ≫ (ρ_ Z).hom =
      (α_ B Z A).hom ≫ B ◁ m ≫ (α_ B A Z).inv ≫ ε_ A B ▷ Z ≫ (λ_ Z).hom := by
  rw [rotate_eq]
  calc (𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ⊗≫ B ◁ m ▷ B ⊗≫ ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _) ▷ A ≫
        (α_ Z B A).hom ≫ Z ◁ ε_ A B ≫ (ρ_ Z).hom
      = 𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ▷ A ⊗≫ (B ◁ m) ▷ (B ⊗ A) ⊗≫
          (ε_ A B ▷ (Z ⊗ B ⊗ A) ≫ 𝟙_ C ◁ (Z ◁ ε_ A B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ Z) ◁ η_ A B ▷ A ⊗≫ ((B ◁ m) ▷ (B ⊗ A) ≫ (B ⊗ A ⊗ Z) ◁ ε_ A B) ⊗≫
          ε_ A B ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ Z) ◁ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ B ◁ m ⊗≫ ε_ A B ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The bent morphism is the only morphism that passes the coevaluation as it does. -/
theorem ExactPairing.eq_rotate (m : Z ⊗ A ⟶ A ⊗ Z) (g : B ⊗ Z ⟶ Z ⊗ B)
    (h : (λ_ Z).inv ≫ η_ A B ▷ Z ≫ (α_ A B Z).hom ≫ A ◁ g =
      (ρ_ Z).inv ≫ Z ◁ η_ A B ≫ (α_ Z A B).inv ≫ m ▷ B ≫ (α_ A Z B).hom) :
    g = rotate A B m := by
  rw [rotate_eq]
  calc g = 𝟙 _ ⊗≫ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ▷ Z ⊗≫ g := by
        rw [coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ η_ A B ▷ Z ⊗≫ (ε_ A B ▷ (B ⊗ Z) ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((λ_ Z).inv ≫ η_ A B ▷ Z ≫ (α_ A B Z).hom ≫ A ◁ g) ⊗≫
          ε_ A B ▷ (Z ⊗ B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

end Rotate

section Lax

variable {Y : C} (γ : ∀ U : C, Y ⊗ U ⟶ U ⊗ Y)

/-- A family of morphisms `γ U : Y ⊗ U ⟶ U ⊗ Y` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a right inverse at every object `U` with a left
dual `U'`: the morphism `γ U'` bent along the pairing. -/
theorem lax_hom_inv_id
    (nat : ∀ {U V : C} (f : U ⟶ V), Y ◁ f ≫ γ V = γ U ≫ f ▷ Y)
    (mon : ∀ U V : C, γ (U ⊗ V) =
      (α_ Y U V).inv ≫ γ U ▷ V ≫ (α_ U Y V).hom ≫ U ◁ γ V ≫ (α_ U V Y).inv)
    (unit : γ (𝟙_ C) = (ρ_ Y).hom ≫ (λ_ Y).inv)
    (U' U : C) [ExactPairing U' U] :
    γ U ≫ rotate U' U (γ U') = 𝟙 (Y ⊗ U) := by
  rw [rotate_eq]
  calc γ U ≫ 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ γ U' ▷ U ⊗≫ ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ (γ U ▷ 𝟙_ C ≫ (U ⊗ Y) ◁ η_ U' U) ⊗≫ U ◁ γ U' ▷ U ⊗≫
          ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫ ((α_ Y U U').inv ≫ γ U ▷ U' ≫ (α_ U Y U').hom ≫
          U ◁ γ U' ≫ (α_ U U' Y).inv) ▷ U ⊗≫ ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫ (γ (U ⊗ U') ≫ ε_ U' U ▷ Y) ▷ U ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ⊗ U) ◁ η_ U' U ⊗≫ (Y ◁ ε_ U' U ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ▷ U ⊗≫ 𝟙 _ := by
        rw [← nat, unit]
    _ = 𝟙 _ ⊗≫ Y ◁ (U ◁ η_ U' U ⊗≫ ε_ U' U ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ := by rw [coevaluation_evaluation'']; monoidal

/-- A family of morphisms `γ U : Y ⊗ U ⟶ U ⊗ Y` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a left inverse at every object `U` with a left
dual `U'`: the morphism `γ U'` bent along the pairing. -/
theorem lax_inv_hom_id
    (nat : ∀ {U V : C} (f : U ⟶ V), Y ◁ f ≫ γ V = γ U ≫ f ▷ Y)
    (mon : ∀ U V : C, γ (U ⊗ V) =
      (α_ Y U V).inv ≫ γ U ▷ V ≫ (α_ U Y V).hom ≫ U ◁ γ V ≫ (α_ U V Y).inv)
    (unit : γ (𝟙_ C) = (ρ_ Y).hom ≫ (λ_ Y).inv)
    (U' U : C) [ExactPairing U' U] :
    rotate U' U (γ U') ≫ γ U = 𝟙 (U ⊗ Y) := by
  rw [rotate_eq]
  calc (𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ γ U' ▷ U ⊗≫ ε_ U' U ▷ (Y ⊗ U) ⊗≫ 𝟙 _) ≫ γ U
      = 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ γ U' ▷ U ⊗≫
          (ε_ U' U ▷ (Y ⊗ U) ≫ 𝟙_ C ◁ γ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ Y) ◁ η_ U' U ⊗≫ U ◁ ((α_ Y U' U).inv ≫ γ U' ▷ U ≫ (α_ U' Y U).hom ≫
          U' ◁ γ U ≫ (α_ U' U Y).inv) ⊗≫ ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (Y ◁ η_ U' U ≫ γ (U' ⊗ U)) ⊗≫ ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← mon]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ η_ U' U ▷ Y) ⊗≫
          ε_ U' U ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [nat, unit]
    _ = 𝟙 _ ⊗≫ (U ◁ η_ U' U ⊗≫ ε_ U' U ▷ U) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ := by rw [coevaluation_evaluation'']; monoidal

end Lax

section Dual

variable {X : C} (b : HalfBraiding X) (X' : C) [ExactPairing X X']

/-- The inverses of a half-braiding on `X`, bent along a pairing of `X` with `X'`, are natural
in the second object. -/
theorem HalfBraiding.rotate_inv_naturality {U V : C} (f : U ⟶ V) :
    X' ◁ f ≫ rotate X X' (b.β V).inv = rotate X X' (b.β U).inv ≫ f ▷ X' := by
  have n : f ▷ X ≫ (b.β V).inv = (b.β U).inv ≫ X ◁ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, b.naturality]
  rw [rotate_eq, rotate_eq]
  calc X' ◁ f ≫ 𝟙 _ ⊗≫ (X' ⊗ V) ◁ η_ X X' ⊗≫ X' ◁ (b.β V).inv ▷ X' ⊗≫
        ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ ((X' ◁ f) ▷ 𝟙_ C ≫ (X' ⊗ V) ◁ η_ X X') ⊗≫ X' ◁ (b.β V).inv ▷ X' ⊗≫
          ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U) ◁ η_ X X' ⊗≫ X' ◁ (f ▷ X ≫ (b.β V).inv) ▷ X' ⊗≫
          ε_ X X' ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U) ◁ η_ X X' ⊗≫ X' ◁ (b.β U).inv ▷ X' ⊗≫
          (ε_ X X' ▷ (U ⊗ X') ≫ 𝟙_ C ◁ (f ▷ X')) ⊗≫ 𝟙 _ := by
        rw [n, ← whisker_exchange]; monoidal
    _ = _ := by monoidal

/-- The inverse of a half-braiding on `X` at the unit, bent along a pairing of `X` with `X'`,
is the canonical isomorphism `X' ⊗ 𝟙_ C ≅ 𝟙_ C ⊗ X'`. -/
theorem HalfBraiding.rotate_inv_unit :
    rotate X X' (b.β (𝟙_ C)).inv = (ρ_ X').hom ≫ (λ_ X').inv := by
  symm
  apply eq_rotate
  have h : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    apply Iso.inv_ext
    rw [b.β_tensorUnit_hom_eq]; simp
  rw [h]; monoidal

/-- The inverses of a half-braiding on `X`, bent along a pairing of `X` with `X'`, are
multiplicative: the value at `U ⊗ V` is the composite of the values at `U` and at `V`. -/
theorem HalfBraiding.rotate_inv_monoidal (U V : C) :
    rotate X X' (b.β (U ⊗ V)).inv =
      (α_ X' U V).inv ≫ rotate X X' (b.β U).inv ▷ V ≫ (α_ U X' V).hom ≫
        U ◁ rotate X X' (b.β V).inv ≫ (α_ U V X').inv := by
  symm
  apply eq_rotate
  have hU := coevaluation_rotate X X' (b.β U).inv
  have hV := coevaluation_rotate X X' (b.β V).inv
  calc (λ_ (U ⊗ V)).inv ≫ η_ X X' ▷ (U ⊗ V) ≫ (α_ X X' (U ⊗ V)).hom ≫
        X ◁ ((α_ X' U V).inv ≫ rotate X X' (b.β U).inv ▷ V ≫ (α_ U X' V).hom ≫
          U ◁ rotate X X' (b.β V).inv ≫ (α_ U V X').inv)
      = 𝟙 _ ⊗≫ ((λ_ U).inv ≫ η_ X X' ▷ U ≫ (α_ X X' U).hom ≫
          X ◁ rotate X X' (b.β U).inv) ▷ V ⊗≫ (X ⊗ U) ◁ rotate X X' (b.β V).inv ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X X' ▷ V ⊗≫ ((b.β U).inv ▷ (X' ⊗ V) ≫
          (X ⊗ U) ◁ rotate X X' (b.β V).inv) ⊗≫ 𝟙 _ := by
        rw [hU]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((λ_ V).inv ≫ η_ X X' ▷ V ≫ (α_ X X' V).hom ≫
          X ◁ rotate X X' (b.β V).inv) ⊗≫ (b.β U).inv ▷ (V ⊗ X') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hV, b.monoidal_inv]; monoidal

/-- The coevaluation of a pairing of `X` with `X'` commutes with the half-braidings, when `X'`
carries the bent inverses of the half-braiding of `X` and the unit the canonical one. -/
theorem HalfBraiding.coevaluation_comm (U : C) :
    η_ X X' ▷ U ≫ (α_ X X' U).hom ≫ X ◁ rotate X X' (b.β U).inv ≫ (α_ X U X').inv ≫
        (b.β U).hom ▷ X' ≫ (α_ U X X').hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X X' := by
  have hU := coevaluation_rotate X X' (b.β U).inv
  rw [Category.assoc]
  calc η_ X X' ▷ U ≫ (α_ X X' U).hom ≫ X ◁ rotate X X' (b.β U).inv ≫ (α_ X U X').inv ≫
        (b.β U).hom ▷ X' ≫ (α_ U X X').hom
      = (λ_ U).hom ≫ ((λ_ U).inv ≫ η_ X X' ▷ U ≫ (α_ X X' U).hom ≫
          X ◁ rotate X X' (b.β U).inv) ≫ (α_ X U X').inv ≫
            (b.β U).hom ▷ X' ≫ (α_ U X X').hom := by simp
    _ = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η_ X X' ≫ (α_ U X X').inv ≫
          ((b.β U).inv ≫ (b.β U).hom) ▷ X' ≫ (α_ U X X').hom := by
        rw [hU]; simp
    _ = _ := by simp

/-- The evaluation of a pairing of `X` with `X'` commutes with the half-braidings, when `X'`
carries the bent inverses of the half-braiding of `X` and the unit the canonical one. -/
theorem HalfBraiding.evaluation_comm (U : C) :
    ε_ X X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫
        rotate X X' (b.β U).inv ▷ X ≫ (α_ U X' X).hom) ≫ U ◁ ε_ X X' := by
  have hU := rotate_evaluation X X' (b.β U).inv
  simp only [Category.assoc]
  symm
  calc (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫
        rotate X X' (b.β U).inv ▷ X ≫ (α_ U X' X).hom ≫ U ◁ ε_ X X'
      = (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫
          (rotate X X' (b.β U).inv ▷ X ≫ (α_ U X' X).hom ≫ U ◁ ε_ X X' ≫ (ρ_ U).hom) ≫
            (ρ_ U).inv := by simp
    _ = (α_ X' X U).hom ≫ X' ◁ ((b.β U).hom ≫ (b.β U).inv) ≫ (α_ X' X U).inv ≫
          ε_ X X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        rw [hU]; simp
    _ = _ := by simp

end Dual

section Braided

variable [BraidedCategory C]

/-- In a braided category, bending the inverse braiding of `X` with `U` along a pairing of `X`
with `X'` gives the braiding of `X'` with `U`. -/
theorem ExactPairing.rotate_braiding_inv (X X' : C) [ExactPairing X X'] (U : C) :
    rotate X X' (β_ X U).inv = (β_ X' U).hom := by
  symm
  apply eq_rotate
  have n := BraidedCategory.braiding_naturality_left (η_ X X') U
  have hx : (β_ (X ⊗ X') U).hom = (α_ X X' U).hom ≫ X ◁ (β_ X' U).hom ≫ (α_ X U X').inv ≫
      (β_ X U).hom ▷ X' ≫ (α_ U X X').hom := by
    rw [← cancel_epi (α_ X X' U).inv, ← cancel_mono (α_ U X X').inv]
    simp
  rw [hx, braiding_tensorUnit_left] at n
  calc (λ_ U).inv ≫ η_ X X' ▷ U ≫ (α_ X X' U).hom ≫ X ◁ (β_ X' U).hom
      = (λ_ U).inv ≫ (η_ X X' ▷ U ≫ (α_ X X' U).hom ≫ X ◁ (β_ X' U).hom ≫ (α_ X U X').inv ≫
          (β_ X U).hom ▷ X' ≫ (α_ U X X').hom) ≫ (α_ U X X').inv ≫ (β_ X U).inv ▷ X' ≫
            (α_ X U X').hom := by
        simp [← comp_whiskerRight_assoc]
    _ = _ := by rw [n]; simp

end Braided

end CategoryTheory
