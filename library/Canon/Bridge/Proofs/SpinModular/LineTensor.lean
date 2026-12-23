import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Lines of products of two colours

When the double braidings of the first factors with the second factors are scalars, the action of a
word on a line of products `E a ⊗ f a` is, after the middle interchange, the product of the
actions on the two lines of factors times the product of these scalars over the crossings.

## Main definitions

* `Canon.SpinModular.lineTensorIso`: the middle interchange of a line.
* `Canon.SpinModular.crossFactor`: the product of the scalars over the crossings of a word.

## Main results

* `Canon.SpinModular.cross_lineTensorIso`
* `Canon.SpinModular.act_lineTensorIso`
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Canon.SpinModular

open SlicedTangle (swapAt)
open BraidLine (cross act top)

universe w v u w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {α : Type w'}

/-- The middle interchange of two pairs as an isomorphism. -/
def middleIso (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) where
  hom := tensorμ X₁ X₂ Y₁ Y₂
  inv := tensorδ X₁ X₂ Y₁ Y₂
  hom_inv_id := tensorμ_tensorδ X₁ X₂ Y₁ Y₂
  inv_hom_id := tensorδ_tensorμ X₁ X₂ Y₁ Y₂

/-- The line of products is the product of the lines. -/
def lineTensorIso (E f : α → C) : ∀ L : List α,
    tensorList (fun a => E a ⊗ f a) L ≅ tensorList E L ⊗ tensorList f L
  | [] => (λ_ (𝟙_ C)).symm
  | a :: L => whiskerLeftIso (E a ⊗ f a) (lineTensorIso E f L) ≪≫
      middleIso (E a) (f a) (tensorList E L) (tensorList f L)

/-- Equal lines are interchanged equally. -/
theorem eqToHom_lineTensorIso (E f : α → C) {L L' : List α} (e : L = L') :
    eqToHom (congrArg (tensorList fun a => E a ⊗ f a) e) ≫ (lineTensorIso E f L').hom =
      (lineTensorIso E f L).hom ≫
        (eqToHom (congrArg (tensorList E) e) ⊗ₘ eqToHom (congrArg (tensorList f) e)) := by
  subst e; simp

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A double braiding that is a scalar lets the positive crossing pass the interchange. -/
theorem braiding_tensorμ {A X B Y : C} {m : k}
    (h : (β_ A Y).hom ≫ (β_ Y A).hom = m • 𝟙 (A ⊗ Y)) :
    (β_ (A ⊗ X) (B ⊗ Y)).hom ≫ tensorμ B Y A X =
      m • (tensorμ A X B Y ≫ ((β_ A B).hom ⊗ₘ (β_ X Y).hom)) := by
  have h1 : (β_ (A ⊗ X) (B ⊗ Y)).hom ≫ tensorμ B Y A X =
      𝟙 _ ⊗≫ A ◁ (β_ X B).hom ▷ Y ⊗≫ ((β_ A B).hom ▷ (X ⊗ Y) ≫ (B ⊗ A) ◁ (β_ X Y).hom) ⊗≫
        B ◁ ((β_ A Y).hom ≫ (β_ Y A).hom) ▷ X ⊗≫ 𝟙 _ := by
    simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom]
    monoidal
  rw [h1, h, tensorμ, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    monoidalComp, Linear.comp_smul, Linear.smul_comp]
  refine congrArg (m • ·) ?_
  monoidal

/-- A double braiding that is a scalar lets the negative crossing pass the interchange. -/
theorem braiding_inv_tensorμ {A X B Y : C} {m : k} (hm : m ≠ 0)
    (h : (β_ B X).hom ≫ (β_ X B).hom = m • 𝟙 (B ⊗ X)) :
    (β_ (B ⊗ Y) (A ⊗ X)).inv ≫ tensorμ B Y A X =
      m⁻¹ • (tensorμ A X B Y ≫ ((β_ B A).inv ⊗ₘ (β_ Y X).inv)) := by
  rw [Iso.inv_comp_eq, Linear.comp_smul, ← Category.assoc, braiding_tensorμ h, Linear.smul_comp,
    Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
    Category.comp_id, smul_smul, inv_mul_cancel₀ hm, one_smul]

variable {E f : α → C} {m : α → α → k}

/-- The scalar of one crossing. -/
def letterFactor (m : α → α → k) (a b : α) : Bool → k
  | true => m a b
  | false => (m b a)⁻¹

variable (hm0 : ∀ a b, m a b ≠ 0)
  (hm : ∀ a b, (β_ (E a) (f b)).hom ≫ (β_ (f b) (E a)).hom = m a b • 𝟙 (E a ⊗ f b))

include hm0 hm

/-- A crossing of two products passes the interchange. -/
theorem overUnder_tensorμ (a b : α) (o : Bool) :
    overUnder (E a ⊗ f a) (E b ⊗ f b) o ≫ tensorμ (E b) (f b) (E a) (f a) =
      letterFactor m a b o • (tensorμ (E a) (f a) (E b) (f b) ≫
        (overUnder (E a) (E b) o ⊗ₘ overUnder (f a) (f b) o)) := by
  cases o
  · exact braiding_inv_tensorμ (hm0 b a) (hm b a)
  · exact braiding_tensorμ (hm a b)

omit hm0 hm in
/-- The factor of a crossing at a place of a line. -/
def crossLetterFactor (m : α → α → k) : List α → ℕ → Bool → k
  | _ :: L, i + 1, o => crossLetterFactor m L i o
  | a :: b :: _, 0, o => letterFactor m a b o
  | [], _, _ => 1
  | [_], 0, _ => 1

omit hm0 hm in
/-- The product of the factors of the crossings of a word. -/
def crossFactor (m : α → α → k) : List α → List (ℕ × Bool) → k
  | _, [] => 1
  | L, x :: v => crossLetterFactor m L x.1 x.2 * crossFactor m (swapAt L x.1) v

/-- **A crossing on a line of products.** -/
theorem cross_lineTensorIso : ∀ (L : List α) (i : ℕ) (o : Bool),
    cross (fun a => E a ⊗ f a) L i o ≫ (lineTensorIso E f (swapAt L i)).hom =
      crossLetterFactor m L i o •
        ((lineTensorIso E f L).hom ≫ (cross E L i o ⊗ₘ cross f L i o))
  | [], i, o => by
    cases i <;>
    · rw [crossLetterFactor, one_smul]
      show 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))
      simp
  | [a], 0, o => by
    rw [crossLetterFactor, one_smul]
    exact (Category.id_comp _).trans
      ((congrArg ((lineTensorIso E f [a]).hom ≫ ·) (id_tensorHom_id _ _)).trans
        (Category.comp_id _)).symm
  | a :: b :: L, 0, o => by
    show ((α_ _ _ _).inv ≫ overUnder (E a ⊗ f a) (E b ⊗ f b) o ▷ _ ≫ (α_ _ _ _).hom) ≫
        (E b ⊗ f b) ◁ ((E a ⊗ f a) ◁ (lineTensorIso E f L).hom ≫ tensorμ _ _ _ _) ≫
          tensorμ _ _ _ _ =
      letterFactor m a b o •
        (((E a ⊗ f a) ◁ ((E b ⊗ f b) ◁ (lineTensorIso E f L).hom ≫ tensorμ _ _ _ _) ≫
          tensorμ _ _ _ _) ≫
          (((α_ _ _ _).inv ≫ overUnder (E a) (E b) o ▷ _ ≫ (α_ _ _ _).hom) ⊗ₘ
            ((α_ _ _ _).inv ≫ overUnder (f a) (f b) o ▷ _ ≫ (α_ _ _ _).hom)))
    generalize (lineTensorIso E f L).hom = φ
    generalize tensorList E L = S, tensorList f L = T at φ
    generalize tensorList (fun a => E a ⊗ f a) L = R at φ
    have hassoc : ∀ (x y : α), (E x ⊗ f x) ◁ ((E y ⊗ f y) ◁ φ ≫ tensorμ (E y) (f y) S T) ≫
        tensorμ (E x) (f x) (E y ⊗ S) (f y ⊗ T) =
        ((α_ _ _ _).inv ≫ ((E x ⊗ f x) ⊗ (E y ⊗ f y)) ◁ φ) ≫
          tensorμ (E x) (f x) (E y) (f y) ▷ (S ⊗ T) ≫
          tensorμ (E x ⊗ E y) (f x ⊗ f y) S T ≫ ((α_ _ _ _).hom ⊗ₘ (α_ _ _ _).hom) := by
      intro x y
      rw [tensor_associativity, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
    rw [hassoc, hassoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, overUnder_tensorμ hm0 hm,
      MonoidalLinear.smul_whiskerRight, comp_whiskerRight]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
    refine congrArg (letterFactor m a b o • ·) ?_
    rw [reassoc_of% tensorμ_natural_left (overUnder (E a) (E b) o) (overUnder (f a) (f b) o) S T,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc]
  | a :: L, i + 1, o => by
    show (E a ⊗ f a) ◁ cross (fun a => E a ⊗ f a) L i o ≫
        (E a ⊗ f a) ◁ (lineTensorIso E f (swapAt L i)).hom ≫ tensorμ _ _ _ _ =
      crossLetterFactor m L i o •
        (((E a ⊗ f a) ◁ (lineTensorIso E f L).hom ≫ tensorμ _ _ _ _) ≫
          (E a ◁ cross E L i o ⊗ₘ f a ◁ cross f L i o))
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, cross_lineTensorIso L i o,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, tensorμ_natural_right]

/-- **A word on a line of products.** -/
theorem act_lineTensorIso : ∀ (L : List α) (v : List (ℕ × Bool)),
    act (fun a => E a ⊗ f a) L v ≫ (lineTensorIso E f (top L v)).hom =
      crossFactor m L v • ((lineTensorIso E f L).hom ≫ (act E L v ⊗ₘ act f L v))
  | L, [] => by
    rw [crossFactor, one_smul]
    exact (Category.id_comp _).trans
      ((congrArg ((lineTensorIso E f L).hom ≫ ·) (id_tensorHom_id _ _)).trans
        (Category.comp_id _)).symm
  | L, x :: v => by
    show (cross _ L x.1 x.2 ≫ act _ (swapAt L x.1) v) ≫ _ = _
    rw [crossFactor]
    show _ = _ • (_ ≫ ((cross E L x.1 x.2 ≫ act E _ v) ⊗ₘ (cross f L x.1 x.2 ≫ act f _ v)))
    erw [Category.assoc, act_lineTensorIso (swapAt L x.1) v, Linear.comp_smul, ← Category.assoc,
      cross_lineTensorIso hm0 hm L x.1 x.2, Linear.smul_comp, smul_smul, Category.assoc,
      tensorHom_comp_tensorHom, mul_comm]
    rfl

end Canon.SpinModular

end
