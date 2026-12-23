/-
Coupons from the unit, bent to morphisms from the duals of rows.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Bent coupons

A coupon `𝟙 ⟶ Q ⊗ X` on a row `Q` beside `X` is a morphism from the dual of `Q` to `X`, and one
on a row of two parts one from the product of their duals in the opposite order.  A cap `Q ⟶ 𝟙` is
a vector of the dual, and capping a part of a row puts this vector into its factor.

## Main definitions

* `FieldTheoryResults.DGGPR.bend`, `FieldTheoryResults.DGGPR.bendPair`, `FieldTheoryResults.DGGPR.capVector`.

## Main results

* `FieldTheoryResults.DGGPR.bend_comp`, `FieldTheoryResults.DGGPR.bendPair_comp`: natural on the right.
* `FieldTheoryResults.DGGPR.bend_capLeft`, `FieldTheoryResults.DGGPR.bend_capRight`: capping a part of a row.
* `FieldTheoryResults.DGGPR.capVector_ne_zero`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Bending the first factor of the target down to a factor of the source, linearly. -/
def bendLinear (Y Z Q Q' : C) [ExactPairing Q Q'] : (Y ⟶ Q ⊗ Z) ≃ₗ[k] (Q' ⊗ Y ⟶ Z) where
  toEquiv := (tensorLeftHomEquiv Y Q Q' Z).symm
  map_add' f g := by simp [tensorLeftHomEquiv]
  map_smul' a f := by simp [tensorLeftHomEquiv]

/-- The vector of the dual that a cap gives. -/
def capVector {Q Q' : C} [ExactPairing Q Q'] (c : Q ⟶ 𝟙_ C) : 𝟙_ C ⟶ Q' :=
  η_ Q Q' ≫ c ▷ Q' ≫ (λ_ Q').hom

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The vector of a cap, put into a bent morphism, caps it. -/
theorem capVector_comp_symm {Y Z Q Q' : C} [ExactPairing Q Q'] (c : Q ⟶ 𝟙_ C) (f : Y ⟶ Q ⊗ Z) :
    (λ_ Y).inv ≫ capVector c ▷ Y ≫ (tensorLeftHomEquiv Y Q Q' Z).symm f =
      f ≫ c ▷ Z ≫ (λ_ Z).hom := by
  have h : capVector (Q' := Q') c ▷ Q ≫ ε_ Q Q' = (λ_ Q).hom ≫ c := by
    calc capVector (Q' := Q') c ▷ Q ≫ ε_ Q Q'
        = η_ Q Q' ▷ Q ≫ (α_ Q Q' Q).hom ≫ (c ▷ (Q' ⊗ Q) ≫ 𝟙_ C ◁ ε_ Q Q') ≫
            (λ_ (𝟙_ C)).hom := by
          simp only [capVector]
          monoidal
      _ = (η_ Q Q' ▷ Q ≫ (α_ Q Q' Q).hom ≫ Q ◁ ε_ Q Q') ≫ c ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
          rw [← whisker_exchange]
          simp only [Category.assoc]
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation]
          monoidal
  calc (λ_ Y).inv ≫ capVector c ▷ Y ≫ (tensorLeftHomEquiv Y Q Q' Z).symm f
      = (λ_ Y).inv ≫ (capVector c ▷ Y ≫ Q' ◁ f) ≫ (α_ _ _ _).inv ≫ ε_ Q Q' ▷ Z ≫
          (λ_ Z).hom := by simp [tensorLeftHomEquiv]
    _ = f ≫ (λ_ (Q ⊗ Z)).inv ≫ (α_ _ _ _).inv ≫ (capVector c ▷ Q ≫ ε_ Q Q') ▷ Z ≫
          (λ_ Z).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [h]
        monoidal

variable [RightRigidCategory C]

/-- A coupon on a row `Q` beside `X`, bent. -/
def bend (Q X : C) : (𝟙_ C ⟶ Q ⊗ X) ≃ₗ[k] ((Qᘁ : C) ⟶ X) :=
  (bendLinear (k := k) (𝟙_ C) X Q (Qᘁ : C)).trans
    (Linear.homCongr k (ρ_ (Qᘁ : C)) (Iso.refl X))

/-- A coupon on a row of the parts `B`, `A` beside `X`, bent. -/
def bendPair (B A X : C) : (𝟙_ C ⟶ (B ⊗ A) ⊗ X) ≃ₗ[k] ((Aᘁ : C) ⊗ (Bᘁ : C) ⟶ X) :=
  ((Linear.homCongr k (Iso.refl (𝟙_ C)) (α_ B A X)).trans (bend B (A ⊗ X))).trans
    (bendLinear (Bᘁ : C) X A (Aᘁ : C))

theorem bend_apply {Q X : C} (f : 𝟙_ C ⟶ Q ⊗ X) :
    bend (k := k) Q X f = (ρ_ _).inv ≫ (tensorLeftHomEquiv _ Q (Qᘁ : C) _).symm f := by
  simp [bend, bendLinear, Linear.homCongr_apply]

theorem bendPair_apply {B A X : C} (f : 𝟙_ C ⟶ (B ⊗ A) ⊗ X) :
    bendPair (k := k) B A X f =
      (tensorLeftHomEquiv _ A (Aᘁ : C) _).symm (bend (k := k) B (A ⊗ X) (f ≫ (α_ B A X).hom)) := by
  simp [bendPair, bendLinear, Linear.homCongr_apply]

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- Bending the first factor down is natural on the right. -/
theorem symm_comp_whiskerLeft {Y Z Z' Q Q' : C} [ExactPairing Q Q'] (f : Y ⟶ Q ⊗ Z) (g : Z ⟶ Z') :
    (tensorLeftHomEquiv Y Q Q' Z').symm (f ≫ Q ◁ g) =
      (tensorLeftHomEquiv Y Q Q' Z).symm f ≫ g := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, id_whiskerLeft]
  simp

/-- Bending is natural on the right. -/
theorem bend_comp {Q X X' : C} (f : 𝟙_ C ⟶ Q ⊗ X) (g : X ⟶ X') :
    bend (k := k) Q X' (f ≫ Q ◁ g) = bend (k := k) Q X f ≫ g := by
  simp [bend_apply, symm_comp_whiskerLeft]

/-- Bending two parts is natural on the right. -/
theorem bendPair_comp {B A X X' : C} (f : 𝟙_ C ⟶ (B ⊗ A) ⊗ X) (g : X ⟶ X') :
    bendPair (k := k) B A X' (f ≫ (B ⊗ A) ◁ g) = bendPair (k := k) B A X f ≫ g := by
  rw [bendPair_apply, bendPair_apply,
    show (f ≫ (B ⊗ A) ◁ g) ≫ (α_ B A X').hom = (f ≫ (α_ B A X).hom) ≫ B ◁ (A ◁ g) by simp,
    bend_comp, symm_comp_whiskerLeft]

/-- The vector of a cap followed by a bent coupon is the capped coupon. -/
theorem capVector_comp_bend {Q X : C} (c : Q ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ Q ⊗ X) :
    capVector c ≫ bend (k := k) Q X f = f ≫ c ▷ X ≫ (λ_ X).hom := by
  rw [bend_apply, ← capVector_comp_symm (Q' := (Qᘁ : C)) c f, rightUnitor_inv_naturality_assoc,
    unitors_inv_equal]

/-- A non-zero cap has a non-zero vector. -/
theorem capVector_ne_zero {Q : C} {c : Q ⟶ 𝟙_ C} (hc : c ≠ 0) :
    capVector (Q' := (Qᘁ : C)) c ≠ 0 := fun h => by
  have e := capVector_comp_symm (Q' := (Qᘁ : C)) c (ρ_ Q).inv
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
    ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id] at e
  exact hc e.symm

/-- Capping the left part of a row puts the vector on the right. -/
theorem bend_capLeft {B A X : C} (c : B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ (B ⊗ A) ⊗ X) :
    bend (k := k) A X (f ≫ (c ▷ A ≫ (λ_ A).hom) ▷ X) =
      (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ capVector c ≫ bendPair (k := k) B A X f := by
  rw [bendPair_apply, ← tensorLeftHomEquiv_symm_naturality, bend_apply]
  congr 2
  rw [capVector_comp_bend]
  monoidal

/-- Capping the right part of a row puts the vector on the left. -/
theorem bend_capRight {B A X : C} (c : A ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ (B ⊗ A) ⊗ X) :
    bend (k := k) B X (f ≫ (B ◁ c ≫ (ρ_ B).hom) ▷ X) =
      (λ_ (Bᘁ : C)).inv ≫ capVector c ▷ (Bᘁ : C) ≫ bendPair (k := k) B A X f := by
  rw [bendPair_apply, capVector_comp_symm, ← bend_comp, Category.assoc]
  congr 2
  monoidal

end FieldTheoryResults.DGGPR

end
