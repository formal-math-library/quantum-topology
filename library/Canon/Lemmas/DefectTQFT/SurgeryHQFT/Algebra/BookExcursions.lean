/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPaths
import Mathlib.Tactic.Ring

/-!
# Excursions of a sweep

A flip that is undone again keeps a sweep up to a factor, also when in between one cell is
exchanged with others to meet a further flip that is itself undone.  The cells are arbitrary
morphisms; only their flips and exchanges enter.

## Main results

* `DefectTQFT.BookCells.swapFront_couponFront`: a coupon round an object that passes.
* `DefectTQFT.BookCells.couponFront_sweep_conj`, `couponFront_sweep_conj_three`,
  `couponFront_sweep_conj_swap`, `couponFront_sweep_conj_last`: the four kinds of excursion.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

section Rules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {U V V' W X A B D : C}

/-- A coupon between an object that passes another and one that has passed it is the coupon
behind that object. -/
theorem swapFront_couponFront (hA : N.mem A) (hD : N.mem D) (f : A ⊗ D ⟶ A ⊗ D) (R : C) :
    A ◁ swapFrontInv N hD B R ≫ couponFront f (B ⊗ R) ≫ A ◁ swapFront N hD B R ≫
        swapFront N hA B (D ⊗ R) =
      swapFront N hA B (D ⊗ R) ≫ B ◁ couponFront f R := by
  have hn : f ▷ B ≫ (α_ A D B).hom ≫ A ◁ (N.β D hD B).hom ≫ (α_ A B D).inv ≫
      (N.β A hA B).hom ▷ D ≫ (α_ B A D).hom =
      ((α_ A D B).hom ≫ A ◁ (N.β D hD B).hom ≫ (α_ A B D).inv ≫
        (N.β A hA B).hom ▷ D ≫ (α_ B A D).hom) ≫ B ◁ f := by
    rw [← N.β_tensor_left A D hA hD (N.tensor_mem hA hD)]
    exact N.natural_left _ _ f B
  calc _ = 𝟙 _ ⊗≫ A ◁ (N.β D hD B).inv ▷ R ⊗≫ (f ▷ B ≫ (α_ A D B).hom ≫
        A ◁ (N.β D hD B).hom ≫ (α_ A B D).inv ≫ (N.β A hA B).hom ▷ D ≫ (α_ B A D).hom) ▷ R ⊗≫
        𝟙 _ := by simp only [swapFront, swapFrontInv, couponFront]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((N.β D hD B).inv ≫ (N.β D hD B).hom) ▷ R ⊗≫
        (N.β A hA B).hom ▷ (D ⊗ R) ⊗≫ B ◁ f ▷ R ⊗≫ 𝟙 _ := by rw [hn]; monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]; simp only [swapFront, couponFront]; monoidal

/-- A cell behind one more object, that object in front. -/
@[reassoc]
theorem associator_whiskerLeft_sweep (Z : C) (φ : U ⊗ A ⟶ V) (R : C) :
    (α_ Z U (A ⊗ R)).hom ≫ Z ◁ sweep φ R = sweep (leftCell φ Z) R ≫ (α_ Z V R).hom := by
  simp only [sweep, leftCell]; monoidal

/-- A sweep that leaves an object behind after five cells, on flat paths. -/
theorem sweep_flatten {U₀ U₁ U₂ U₃ U₄ U₅ U₆ U₇ U₈ A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ T Y Z R : C}
    (c₀ : U₀ ⊗ A₀ ⟶ U₁) (c₁ : U₁ ⊗ A₁ ⟶ U₂) (c₂ : U₂ ⊗ A₂ ⟶ U₃) (c₃ : U₃ ⊗ A₃ ⟶ U₄)
    (c₄ : U₄ ⊗ A₄ ⟶ Z ⊗ U₅) (c₅ : U₅ ⊗ A₅ ⟶ U₆) (c₆ : U₆ ⊗ A₆ ⟶ U₇) (c₇ : U₇ ⊗ A₇ ⟶ U₈)
    (c₈ : U₈ ⊗ A₈ ⟶ W) (t : W ⊗ R ⟶ T) (y : Z ⊗ T ⟶ Y) :
    sweep c₀ _ ≫ (sweep c₁ _ ≫ sweep c₂ _) ≫ (sweep c₃ _ ≫ sweep c₄ _ ≫ (α_ Z U₅ _).hom ≫
        Z ◁ sweep c₅ _) ≫ Z ◁ ((sweep c₆ _ ≫ sweep c₇ _) ≫ sweep c₈ R ≫ t) ≫ y =
      (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ _ ≫ sweep c₃ _ ≫ sweep c₄ _ ≫ sweep (leftCell c₅ Z) _ ≫
        sweep (leftCell c₆ Z) _ ≫ sweep (leftCell c₇ Z) _ ≫ sweep (leftCell c₈ Z) R) ≫
        (α_ Z W R).hom ≫ Z ◁ t ≫ y := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_whiskerLeft_sweep_assoc]

variable {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {a b e : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- One morphism before another that carries a sweep to a multiple of a third. -/
theorem whiskerLeft_comp_sweep {P Q Q' Y : C} {f : Q' ⟶ Q} {g : Q ⟶ P} {Φ : U ⊗ P ⟶ Y}
    {Φ' : U ⊗ Q ⟶ Y} {Φ'' : U ⊗ Q' ⟶ Y} (hg : U ◁ g ≫ Φ = a • Φ')
    (hf : U ◁ f ≫ Φ' = b • Φ'') : U ◁ (f ≫ g) ≫ Φ = (a * b) • Φ'' := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, Linear.comp_smul, hf, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A flip of equal cells. -/
theorem flip_congr {f : A ⊗ B ⟶ A ⊗ B} {φ φ' : U ⊗ A ⟶ V} {ψ ψ' : V ⊗ B ⟶ W}
    (h : U ◁ f ≫ pairCell φ ψ = e • pairCell φ ψ) (eφ : φ = φ') (eψ : ψ = ψ') :
    U ◁ f ≫ pairCell φ' ψ' = e • pairCell φ' ψ' := by
  subst eφ eψ; exact h

/-- A flip keeps two cells up to a multiple, whatever follows them. -/
theorem couponFront_sweep_then {A' B' V' Y : C} {φ : U ⊗ A ⟶ V} {ψ : V ⊗ B ⟶ W}
    {φ' : U ⊗ A' ⟶ V'} {ψ' : V' ⊗ B' ⟶ W} {f : A' ⊗ B' ⟶ A ⊗ B}
    (h : U ◁ f ≫ pairCell φ ψ = e • pairCell φ' ψ') (R : C) (G : W ⊗ R ⟶ Y) :
    U ◁ couponFront f R ≫ sweep φ (B ⊗ R) ≫ sweep ψ R ≫ G =
      e • (sweep φ' (B' ⊗ R) ≫ sweep ψ' R ≫ G) := by
  rw [reassoc_of% (couponFront_sweep h R), Linear.smul_comp, Category.assoc]

/-- A flip of a cell and the one after the next, when the cell between may come first. -/
theorem couponFront_sweep_swap {φ : U ⊗ A ⟶ V} {ψ : V ⊗ B ⟶ W} {χ : W ⊗ D ⟶ X}
    {ψ' : U ⊗ B ⟶ V'} {φ' : V' ⊗ A ⟶ W} {hA : N.mem A} (hD : N.mem D) {f : A ⊗ D ⟶ A ⊗ D}
    (hx : pairCell φ ψ = U ◁ (N.β A hA B).hom ≫ pairCell ψ' φ')
    (hf : V' ◁ f ≫ pairCell φ' χ = e • pairCell φ' χ) (R : C) :
    U ◁ (A ◁ swapFrontInv N hD B R ≫ couponFront f (B ⊗ R) ≫ A ◁ swapFront N hD B R) ≫
        sweep φ _ ≫ sweep ψ _ ≫ sweep χ R =
      e • (sweep φ _ ≫ sweep ψ _ ≫ sweep χ R) := by
  have hs : sweep φ (B ⊗ (D ⊗ R)) ≫ sweep ψ (D ⊗ R) ≫ sweep χ R =
      U ◁ swapFront N hA B (D ⊗ R) ≫ sweep ψ' _ ≫ sweep φ' _ ≫ sweep χ R := by
    rw [reassoc_of% (swapFront_sweep N hx (D ⊗ R))]
  rw [hs, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
    swapFront_couponFront, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sweep_assoc,
    couponFront_sweep hf, Linear.comp_smul, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- What keeps the further cells up to a multiple keeps a sweep up to it. -/
theorem whiskerLeft_sweep_smul {R Y : C} {f : R ⟶ R} (φ : U ⊗ A ⟶ V) {g : V ⊗ R ⟶ Y}
    (h : V ◁ f ≫ g = e • g) : U ◁ (A ◁ f) ≫ sweep φ R ≫ g = e • (sweep φ R ≫ g) := by
  rw [whiskerLeft_sweep_assoc, h, Linear.comp_smul]

section Excursions

variable {U₀ U₁ U₁' U₂ U₂' U₃ U₃' U₄ U₄' U₅ U₅' U₆ A₀ A₁ A₂ A₃ A₄ A₅ A₅' B₀ B₁ R Y : C}

/-- A flip at the front, with one cell moved past its partner in between. -/
theorem couponFront_sweep_conj {c₀ : U₀ ⊗ A₀ ⟶ U₁} {c₁ : U₁ ⊗ A₁ ⟶ U₂} {c₂ : U₂ ⊗ A₂ ⟶ U₃}
    {b₀ : U₀ ⊗ B₀ ⟶ U₁'} {b₁ : U₁' ⊗ B₁ ⟶ U₂} {c₂' : U₁' ⊗ A₂ ⟶ U₂'} {b₂ : U₂' ⊗ B₁ ⟶ U₃}
    {p : B₀ ⊗ B₁ ⟶ A₀ ⊗ A₁} {q : A₀ ⊗ A₁ ⟶ B₀ ⊗ B₁} {f : B₀ ⊗ A₂ ⟶ B₀ ⊗ A₂}
    {hB : N.mem B₁} (hp : U₀ ◁ p ≫ pairCell c₀ c₁ = a • pairCell b₀ b₁)
    (hx : pairCell b₁ c₂ = U₁' ◁ (N.β B₁ hB A₂).hom ≫ pairCell c₂' b₂)
    (hf : U₀ ◁ f ≫ pairCell b₀ c₂' = e • pairCell b₀ c₂')
    (hq : U₀ ◁ q ≫ pairCell b₀ b₁ = b • pairCell c₀ c₁) (g : U₃ ⊗ R ⟶ Y) :
    U₀ ◁ (couponFront q (A₂ ⊗ R) ≫ B₀ ◁ swapFront N hB A₂ R ≫ couponFront f (B₁ ⊗ R) ≫
          B₀ ◁ swapFrontInv N hB A₂ R ≫ couponFront p (A₂ ⊗ R)) ≫
        sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R ≫ g =
      (e * (a * b)) • (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R ≫ g) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sweep_assoc,
    reassoc_of% (fun T => couponFront_sweep hp T), reassoc_of% (fun T => couponFront_sweep hf T),
    reassoc_of% (fun T => couponFront_sweep hq T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx T),
    reassoc_of% (fun T => swapFront_sweep N hx T),
    Linear.comp_smul, Linear.smul_comp, smul_smul]
  congr 1
  ring

/-- A flip at the front, with a cell moved past three others to its partner in between. -/
theorem couponFront_sweep_conj_three {c₀ : U₀ ⊗ A₀ ⟶ U₁} {c₁ : U₁ ⊗ A₁ ⟶ U₂}
    {c₂ : U₂ ⊗ A₂ ⟶ U₃} {c₃ : U₃ ⊗ A₃ ⟶ U₄} {c₄ : U₄ ⊗ A₄ ⟶ U₅} {c₅ : U₅ ⊗ A₅ ⟶ U₆}
    {b₀ : U₀ ⊗ B₀ ⟶ U₁'} {b₁ : U₁' ⊗ B₁ ⟶ U₂} {c₂' : U₁' ⊗ A₂ ⟶ U₂'} {b₂ : U₂' ⊗ B₁ ⟶ U₃}
    {c₃' : U₂' ⊗ A₃ ⟶ U₃'} {b₃ : U₃' ⊗ B₁ ⟶ U₄} {c₄' : U₃' ⊗ A₄ ⟶ U₄'} {b₄ : U₄' ⊗ B₁ ⟶ U₅}
    {p : B₀ ⊗ B₁ ⟶ A₀ ⊗ A₁} {q : A₀ ⊗ A₁ ⟶ B₀ ⊗ B₁} {f : B₁ ⊗ A₅ ⟶ B₁ ⊗ A₅}
    {hB : N.mem B₁} (hp : U₀ ◁ p ≫ pairCell c₀ c₁ = a • pairCell b₀ b₁)
    (hx₂ : pairCell b₁ c₂ = U₁' ◁ (N.β B₁ hB A₂).hom ≫ pairCell c₂' b₂)
    (hx₃ : pairCell b₂ c₃ = U₂' ◁ (N.β B₁ hB A₃).hom ≫ pairCell c₃' b₃)
    (hx₄ : pairCell b₃ c₄ = U₃' ◁ (N.β B₁ hB A₄).hom ≫ pairCell c₄' b₄)
    (hf : U₄' ◁ f ≫ pairCell b₄ c₅ = e • pairCell b₄ c₅)
    (hq : U₀ ◁ q ≫ pairCell b₀ b₁ = b • pairCell c₀ c₁) (g : U₆ ⊗ R ⟶ Y) :
    U₀ ◁ (couponFront q _ ≫ B₀ ◁ swapFront N hB A₂ _ ≫ B₀ ◁ A₂ ◁ swapFront N hB A₃ _ ≫
          B₀ ◁ A₂ ◁ A₃ ◁ swapFront N hB A₄ _ ≫ B₀ ◁ A₂ ◁ A₃ ◁ A₄ ◁ couponFront f R ≫
          B₀ ◁ A₂ ◁ A₃ ◁ swapFrontInv N hB A₄ _ ≫ B₀ ◁ A₂ ◁ swapFrontInv N hB A₃ _ ≫
          B₀ ◁ swapFrontInv N hB A₂ _ ≫ couponFront p _) ≫
        sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ _ ≫ sweep c₃ _ ≫ sweep c₄ _ ≫ sweep c₅ R ≫ g =
      (e * (a * b)) • (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ _ ≫ sweep c₃ _ ≫ sweep c₄ _ ≫
        sweep c₅ R ≫ g) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sweep_assoc,
    reassoc_of% (fun T => couponFront_sweep hp T), reassoc_of% (fun T => couponFront_sweep hf T),
    reassoc_of% (fun T => couponFront_sweep hq T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx₂ T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx₃ T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx₄ T),
    reassoc_of% (fun T => swapFront_sweep N hx₂ T), reassoc_of% (fun T => swapFront_sweep N hx₃ T),
    reassoc_of% (fun T => swapFront_sweep N hx₄ T),
    Linear.comp_smul, Linear.smul_comp, smul_smul]
  congr 1
  ring

/-- A flip at the end and back around a flip of the first cell and the last, when the cell
between may come first. -/
theorem couponFront_sweep_conj_swap {c₀ : U₀ ⊗ A₀ ⟶ U₁} {c₁ : U₁ ⊗ A₁ ⟶ U₂}
    {c₂ : U₂ ⊗ A₂ ⟶ U₃} {b₁ : U₁ ⊗ B₀ ⟶ U₂'} {b₂ : U₂' ⊗ B₁ ⟶ U₃}
    {b₁' : U₀ ⊗ B₀ ⟶ U₁'} {c₀' : U₁' ⊗ A₀ ⟶ U₂'}
    {p : B₀ ⊗ B₁ ⟶ A₁ ⊗ A₂} {q : A₁ ⊗ A₂ ⟶ B₀ ⊗ B₁} {f : A₀ ⊗ B₁ ⟶ A₀ ⊗ B₁}
    {hA : N.mem A₀} (hB : N.mem B₁) (hp : U₁ ◁ p ≫ pairCell c₁ c₂ = a • pairCell b₁ b₂)
    (hx : pairCell c₀ b₁ = U₀ ◁ (N.β A₀ hA B₀).hom ≫ pairCell b₁' c₀')
    (hf : U₁' ◁ f ≫ pairCell c₀' b₂ = e • pairCell c₀' b₂)
    (hq : U₁ ◁ q ≫ pairCell b₁ b₂ = b • pairCell c₁ c₂) (R : C) :
    U₀ ◁ (A₀ ◁ couponFront q R ≫ A₀ ◁ swapFrontInv N hB B₀ R ≫ couponFront f (B₀ ⊗ R) ≫
          A₀ ◁ swapFront N hB B₀ R ≫ A₀ ◁ couponFront p R) ≫
        sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R =
      (e * (a * b)) • (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R) := by
  have hp' : U₀ ◁ (A₀ ◁ couponFront p R) ≫ sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R =
      a • (sweep c₀ _ ≫ sweep b₁ _ ≫ sweep b₂ R) := by
    rw [whiskerLeft_sweep_assoc, couponFront_sweep hp, Linear.comp_smul]
  have hq' : U₀ ◁ (A₀ ◁ couponFront q R) ≫ sweep c₀ _ ≫ sweep b₁ _ ≫ sweep b₂ R =
      b • (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ R) := by
    rw [whiskerLeft_sweep_assoc, couponFront_sweep hq, Linear.comp_smul]
  rw [show e * (a * b) = a * e * b by ring]
  refine Eq.trans ?_ (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep hp'
    (couponFront_sweep_swap N hB hx hf R)) hq')
  simp only [Category.assoc]

/-- A flip at the end and back around a flip of the first cell and one moved past three others. -/
theorem couponFront_sweep_conj_last {c₀ : U₀ ⊗ A₀ ⟶ U₁} {c₁ : U₁ ⊗ A₁ ⟶ U₂}
    {c₂ : U₂ ⊗ A₂ ⟶ U₃} {c₃ : U₃ ⊗ A₃ ⟶ U₄} {c₄ : U₄ ⊗ A₄ ⟶ U₅} {c₅ : U₅ ⊗ A₅ ⟶ U₆}
    {b₄ : U₄ ⊗ B₀ ⟶ U₅'} {b₅ : U₅' ⊗ B₁ ⟶ U₆}
    {b₃ : U₃ ⊗ B₀ ⟶ U₄'} {c₃' : U₄' ⊗ A₃ ⟶ U₅'}
    {b₂ : U₂ ⊗ B₀ ⟶ U₃'} {c₂' : U₃' ⊗ A₂ ⟶ U₄'}
    {b₁ : U₁ ⊗ B₀ ⟶ U₂'} {c₁' : U₂' ⊗ A₁ ⟶ U₃'}
    {p : B₀ ⊗ B₁ ⟶ A₄ ⊗ A₅} {q : A₄ ⊗ A₅ ⟶ B₀ ⊗ B₁} {f : A₀ ⊗ B₀ ⟶ A₀ ⊗ B₀}
    {h₁ : N.mem A₁} {h₂ : N.mem A₂} {h₃ : N.mem A₃}
    (hp : U₄ ◁ p ≫ pairCell c₄ c₅ = a • pairCell b₄ b₅)
    (hx₃ : pairCell c₃ b₄ = U₃ ◁ (N.β A₃ h₃ B₀).hom ≫ pairCell b₃ c₃')
    (hx₂ : pairCell c₂ b₃ = U₂ ◁ (N.β A₂ h₂ B₀).hom ≫ pairCell b₂ c₂')
    (hx₁ : pairCell c₁ b₂ = U₁ ◁ (N.β A₁ h₁ B₀).hom ≫ pairCell b₁ c₁')
    (hf : U₀ ◁ f ≫ pairCell c₀ b₁ = e • pairCell c₀ b₁)
    (hq : U₄ ◁ q ≫ pairCell b₄ b₅ = b • pairCell c₄ c₅) (R : C) :
    U₀ ◁ (A₀ ◁ A₁ ◁ A₂ ◁ A₃ ◁ couponFront q R ≫ A₀ ◁ A₁ ◁ A₂ ◁ swapFront N h₃ B₀ _ ≫
          A₀ ◁ A₁ ◁ swapFront N h₂ B₀ _ ≫ A₀ ◁ swapFront N h₁ B₀ _ ≫ couponFront f _ ≫
          A₀ ◁ swapFrontInv N h₁ B₀ _ ≫ A₀ ◁ A₁ ◁ swapFrontInv N h₂ B₀ _ ≫
          A₀ ◁ A₁ ◁ A₂ ◁ swapFrontInv N h₃ B₀ _ ≫ A₀ ◁ A₁ ◁ A₂ ◁ A₃ ◁ couponFront p R) ≫
        sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ _ ≫ sweep c₃ _ ≫ sweep c₄ _ ≫ sweep c₅ R =
      (e * (a * b)) • (sweep c₀ _ ≫ sweep c₁ _ ≫ sweep c₂ _ ≫ sweep c₃ _ ≫ sweep c₄ _ ≫
        sweep c₅ R) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sweep_assoc,
    couponFront_sweep hp, reassoc_of% (fun T => couponFront_sweep hf T), couponFront_sweep hq,
    reassoc_of% (fun T => swapFrontInv_sweep N hx₁ T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx₂ T),
    reassoc_of% (fun T => swapFrontInv_sweep N hx₃ T),
    reassoc_of% (fun T => swapFront_sweep N hx₁ T), reassoc_of% (fun T => swapFront_sweep N hx₂ T),
    reassoc_of% (fun T => swapFront_sweep N hx₃ T),
    Linear.comp_smul, Linear.smul_comp, smul_smul]
  congr 1
  ring

end Excursions

end Rules

end DefectTQFT.BookCells

end
