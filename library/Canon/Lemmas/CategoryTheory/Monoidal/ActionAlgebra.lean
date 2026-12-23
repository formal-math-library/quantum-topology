import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# Algebra of actions in braided categories

Pairs act on tensor products of two objects, the second element passing over the first object.
A pair whose action is an inverse double braiding satisfies the identities of a copairing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ActionAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The first element acts on the first object. -/
def actLeft {H A A' : C} (a : H ⊗ A ⟶ A') (B : C) : H ⊗ (A ⊗ B) ⟶ A' ⊗ B :=
  (α_ H A B).inv ≫ a ▷ B

/-- An element passes over the first object and acts on the second. -/
def actRight {H B B' : C} (A : C) (b : H ⊗ B ⟶ B') : H ⊗ (A ⊗ B) ⟶ A ⊗ B' :=
  (α_ H A B).inv ≫ (β_ H A).hom ▷ B ≫ (α_ A H B).hom ≫ A ◁ b

/-- A pair acts on a pair of objects. -/
def pairAct {H K A A' B B' : C} (a : H ⊗ A ⟶ A') (b : K ⊗ B ⟶ B') :
    (H ⊗ K) ⊗ (A ⊗ B) ⟶ A' ⊗ B' :=
  tensorμ H K A B ≫ (a ⊗ₘ b)

theorem pairAct_eq {H K A A' B B' : C} (a : H ⊗ A ⟶ A') (b : K ⊗ B ⟶ B') :
    pairAct a b = (α_ H K (A ⊗ B)).hom ≫ H ◁ actRight A b ≫ actLeft a B' := by
  simp only [pairAct, tensorμ, actRight, actLeft, tensorHom_def']
  monoidal

theorem whisker_pairAct {H H' K K' A A' B B' : C} (f : H' ⟶ H) (g : K' ⟶ K) (a : H ⊗ A ⟶ A')
    (b : K ⊗ B ⟶ B') :
    (f ⊗ₘ g) ▷ (A ⊗ B) ≫ pairAct a b = pairAct (f ▷ A ≫ a) (g ▷ B ≫ b) := by
  rw [pairAct, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, pairAct]

theorem pairAct_comp {H K A A' A'' B B' B'' : C} (a : H ⊗ A ⟶ A') (b : K ⊗ B ⟶ B')
    (f : A' ⟶ A'') (g : B' ⟶ B'') :
    pairAct a b ≫ (f ⊗ₘ g) = pairAct (a ≫ f) (b ≫ g) := by
  rw [pairAct, Category.assoc, tensorHom_comp_tensorHom, pairAct]

/-- Sliding an element to the other object. -/
theorem actRight_eq {H A B B' : C} (b : H ⊗ B ⟶ B') :
    actRight A b = H ◁ (β_ B A).inv ≫ actLeft b A ≫ (β_ B' A).hom := by
  simp only [actRight, actLeft, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp

/-- Left then right is the crossed pair. -/
theorem actLeft_actRight {H K A A' B B' : C} (a : H ⊗ A ⟶ A') (b : K ⊗ B ⟶ B') :
    K ◁ actLeft a B ≫ actRight A' b =
      (α_ K H (A ⊗ B)).inv ≫ (β_ K H).hom ▷ (A ⊗ B) ≫ pairAct a b := by
  rw [pairAct_eq]
  simp only [actRight, actLeft]
  have h := BraidedCategory.braiding_naturality_right K a
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  calc _ = 𝟙 _ ⊗≫ (K ◁ a ≫ (β_ K A').hom) ▷ B ⊗≫ A' ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ K H).hom ▷ (A ⊗ B) ⊗≫ H ◁ (β_ K A).hom ▷ B ⊗≫
        (a ▷ (K ⊗ B) ≫ A' ◁ b) := by
        rw [h]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- Three elements act alike in both bracketings. -/
theorem pairAct_assoc {H K L A A' B B' D D' : C} (a : H ⊗ A ⟶ A') (b : K ⊗ B ⟶ B')
    (c : L ⊗ D ⟶ D') :
    (α_ H K L).hom ▷ (A ⊗ (B ⊗ D)) ≫ pairAct a (pairAct b c) =
      ((H ⊗ K) ⊗ L) ◁ (α_ A B D).inv ≫ pairAct (pairAct a b) c ≫ (α_ A' B' D').hom := by
  simp only [pairAct, tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ H ◁ (K ◁ (β_ L A).hom ⊗≫ (β_ K A).hom ▷ L) ▷ (B ⊗ D) ⊗≫
        (H ⊗ A) ◁ K ◁ (β_ L B).hom ▷ D ⊗≫ (H ⊗ A) ◁ ((K ⊗ B) ◁ c ≫ b ▷ D') ⊗≫
        a ▷ (B' ⊗ D') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ K ◁ (β_ L A).hom ▷ (B ⊗ D) ⊗≫
        H ◁ ((β_ K A).hom ▷ (L ⊗ B) ≫ (A ⊗ K) ◁ (β_ L B).hom) ▷ D ⊗≫
        (H ⊗ A) ◁ ((K ⊗ B) ◁ c ≫ b ▷ D') ⊗≫ a ▷ (B' ⊗ D') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ K ◁ (β_ L A).hom ▷ (B ⊗ D) ⊗≫
        H ◁ K ◁ A ◁ (β_ L B).hom ▷ D ⊗≫
        H ◁ ((β_ K A).hom ▷ (B ⊗ (L ⊗ D)) ≫ (A ⊗ K) ◁ (B ◁ c)) ⊗≫
        (H ⊗ A) ◁ (b ▷ D') ⊗≫ a ▷ (B' ⊗ D') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- A pair whose first element acts on nothing. -/
theorem pairAct_unit_left {H K B B' : C} (e : H ⟶ 𝟙_ C) (b : K ⊗ B ⟶ B') :
    (H ⊗ K) ◁ (λ_ B).inv ≫ pairAct ((ρ_ H).hom ≫ e) b ≫ (λ_ B').hom =
      (e ▷ K ≫ (λ_ K).hom) ▷ B ≫ b := by
  simp only [pairAct, tensorμ, braiding_tensorUnit_right, tensorHom_def]
  monoidal

/-- A pair whose second element acts on nothing. -/
theorem pairAct_unit_right {H K A A' : C} (a : H ⊗ A ⟶ A') (e : K ⟶ 𝟙_ C) :
    (H ⊗ K) ◁ (ρ_ A).inv ≫ pairAct a ((ρ_ K).hom ≫ e) ≫ (ρ_ A').hom =
      (H ◁ e ≫ (ρ_ H).hom) ▷ A ≫ a := by
  have h := BraidedCategory.braiding_naturality_left e A
  rw [braiding_tensorUnit_left] at h
  simp only [pairAct, tensorμ, tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ H ◁ ((β_ K A).hom ≫ A ◁ e) ⊗≫ a ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← h]
        monoidal

/-- The second element, on its own, passes the acted object. -/
theorem whiskerLeft_counit_act {H K A A' : C} (a : H ⊗ A ⟶ A') (e : K ⟶ 𝟙_ C) :
    (H ◁ e ≫ (ρ_ H).hom) ▷ A ≫ a = (α_ H K A).hom ≫ H ◁ (β_ K A).hom ≫ (α_ H A K).inv ≫
      a ▷ K ≫ A' ◁ e ≫ (ρ_ A').hom := by
  have h := BraidedCategory.braiding_naturality_left e A
  rw [braiding_tensorUnit_left] at h
  calc _ = 𝟙 _ ⊗≫ H ◁ (e ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ⊗≫ a := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (β_ K A).hom ⊗≫ ((H ⊗ A) ◁ e ≫ a ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [h]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

omit [BraidedCategory C] in
/-- A scalar action before a pairing. -/
theorem whiskerLeft_scalar {H A : C} (c : A ⟶ 𝟙_ C) (e : H ⟶ 𝟙_ C) :
    H ◁ c ≫ (ρ_ H).hom ≫ e = e ▷ A ≫ (λ_ A).hom ≫ c :=
  calc _ = 𝟙 _ ⊗≫ (H ◁ c ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- Endomorphisms of the two factors pass the crossing with the acted object. -/
theorem whisker_firstAct {H K L A A' : C} (f : H ⟶ H) (g : K ⟶ K) (g' : K ⟶ L) (a : H ⊗ A ⟶ A') :
    (f ⊗ₘ g) ▷ A ≫ (α_ H K A).hom ≫ H ◁ (β_ K A).hom ≫ (α_ H A K).inv ≫ a ▷ K ≫ A' ◁ g' =
      (α_ H K A).hom ≫ H ◁ (β_ K A).hom ≫ (α_ H A K).inv ≫ (f ▷ A ≫ a) ▷ K ≫ A' ◁ (g ≫ g') := by
  rw [tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ f ▷ (K ⊗ A) ⊗≫ H ◁ (g ▷ A ≫ (β_ K A).hom) ⊗≫ a ▷ K ⊗≫ A' ◁ g' := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (K ⊗ A) ≫ H ◁ (β_ K A).hom) ⊗≫ ((H ⊗ A) ◁ g ≫ a ▷ K) ⊗≫ A' ◁ g' := by
        rw [BraidedCategory.braiding_naturality_left]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, whisker_exchange a]
        monoidal

/-- The fixed element is determined by what it does to the test object. -/
def Detects {K Z Z' : C} (e : K ⟶ K) (a : K ⊗ Z ⟶ Z') : Prop :=
  ∀ {P Y : C} (f g : Y ⟶ P ⊗ K),
    f ▷ Z ≫ (α_ P K Z).hom ≫ P ◁ a = g ▷ Z ≫ (α_ P K Z).hom ≫ P ◁ a →
      f ≫ P ◁ e = g ≫ P ◁ e

omit [BraidedCategory C] in
theorem Detects.comp_eq {K Z Z' Y : C} {e : K ⟶ K} {a : K ⊗ Z ⟶ Z'} (he : Detects e a)
    {f g : Y ⟶ K} (h : f ▷ Z ≫ a = g ▷ Z ≫ a) : f ≫ e = g ≫ e := by
  have k := he (f ≫ (λ_ K).inv) (g ≫ (λ_ K).inv) ?_
  · rw [Category.assoc, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc,
      ← Category.assoc] at k
    exact (cancel_mono _).1 k
  · have e' : ∀ k : Y ⟶ K, (k ≫ (λ_ K).inv) ▷ Z ≫ (α_ (𝟙_ C) K Z).hom ≫ 𝟙_ C ◁ a =
        (k ▷ Z ≫ a) ≫ (λ_ Z').inv := fun k => by monoidal
    rw [e', e', h]

omit [BraidedCategory C] in
theorem detects_bend {X : C} [ExactPairing X X] (a : (X ⊗ X) ⊗ X ⟶ X) :
    Detects ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ η_ X X ≫ (α_ (X ⊗ X) X X).inv ≫ a ▷ X) a := by
  intro P Y f g h
  have e : ∀ f : Y ⟶ P ⊗ (X ⊗ X),
      f ≫ P ◁ ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ η_ X X ≫ (α_ (X ⊗ X) X X).inv ≫ a ▷ X) =
        𝟙 _ ⊗≫ Y ◁ η_ X X ⊗≫ (f ▷ X ≫ (α_ P (X ⊗ X) X).hom ≫ P ◁ a) ▷ X ⊗≫ 𝟙 _ := fun f => by
    symm
    calc _ = 𝟙 _ ⊗≫ (Y ◁ η_ X X ≫ f ▷ (X ⊗ X)) ⊗≫ (P ◁ a) ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  rw [e f, e g, h]

theorem Detects.tensor {K L Z Z' W W' : C} {e : K ⟶ K} {d : L ⟶ L} {a : K ⊗ Z ⟶ Z'}
    {b : L ⊗ W ⟶ W'} (he : Detects e a) (hd : Detects d b) :
    Detects (e ⊗ₘ d) (pairAct a b) := by
  intro P Y f g h
  let m : (K ⊗ L) ⊗ Z ⟶ Z' ⊗ L :=
    (α_ K L Z).hom ≫ K ◁ (β_ L Z).hom ≫ (α_ K Z L).inv ≫ a ▷ L
  let i : (Y ⊗ Z) ⊗ W ⟶ Y ⊗ (Z ⊗ W) := (α_ Y Z W).hom
  have hm : ∀ f : Y ⟶ P ⊗ (K ⊗ L),
      (f ▷ Z ≫ (α_ P (K ⊗ L) Z).hom ≫ P ◁ m ≫ (α_ P Z' L).inv) ▷ W ≫ (α_ (P ⊗ Z') L W).hom ≫
          (P ⊗ Z') ◁ b = i ≫ (f ▷ (Z ⊗ W) ≫ (α_ P (K ⊗ L) (Z ⊗ W)).hom ≫ P ◁ pairAct a b) ≫
            (α_ P Z' W').inv := fun f => by
    simp only [m, i, pairAct, tensorμ, tensorHom_def]
    monoidal
  have h1 := hd (f ▷ Z ≫ (α_ P (K ⊗ L) Z).hom ≫ P ◁ m ≫ (α_ P Z' L).inv)
    (g ▷ Z ≫ (α_ P (K ⊗ L) Z).hom ≫ P ◁ m ≫ (α_ P Z' L).inv) (by rw [hm f, hm g, h])
  have hd' : m ≫ Z' ◁ d = (K ◁ d) ▷ Z ≫ m := by
    simp only [m, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ K ◁ (β_ L Z).hom ⊗≫ (a ▷ L ≫ Z' ◁ d) := by monoidal
      _ = 𝟙 _ ⊗≫ K ◁ ((β_ L Z).hom ≫ Z ◁ d) ⊗≫ a ▷ L := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left]
          monoidal
  have hs : m = (β_ L K).inv ▷ Z ≫ (α_ L K Z).hom ≫ L ◁ a ≫ (β_ L Z').hom := by
    simp only [m]
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  have h2 : ∀ f : Y ⟶ P ⊗ (K ⊗ L),
      (f ▷ Z ≫ (α_ P (K ⊗ L) Z).hom ≫ P ◁ m ≫ (α_ P Z' L).inv) ≫ (P ⊗ Z') ◁ d =
        ((f ≫ P ◁ ((K ◁ d) ≫ (β_ L K).inv) ≫ (α_ P L K).inv) ▷ Z ≫
          (α_ (P ⊗ L) K Z).hom ≫ (P ⊗ L) ◁ a) ≫
            (α_ P L Z').hom ≫ P ◁ (β_ L Z').hom ≫ (α_ P Z' L).inv := fun f =>
    calc _ = (f ▷ Z ≫ (α_ P (K ⊗ L) Z).hom ≫ P ◁ (m ≫ Z' ◁ d) ≫ (α_ P Z' L).inv) := by monoidal
      _ = _ := by
          rw [hd', hs]
          monoidal
  rw [h2 f, h2 g, cancel_mono] at h1
  have h3 := he _ _ h1
  have h4 : ∀ f : Y ⟶ P ⊗ (K ⊗ L),
      (f ≫ P ◁ ((K ◁ d) ≫ (β_ L K).inv) ≫ (α_ P L K).inv) ≫ (P ⊗ L) ◁ e =
        (f ≫ P ◁ (e ⊗ₘ d)) ≫ P ◁ (β_ L K).inv ≫ (α_ P L K).inv := fun f =>
    calc _ = f ≫ P ◁ (K ◁ d ≫ (β_ L K).inv ≫ L ◁ e) ≫ (α_ P L K).inv := by monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_inv_naturality_left, tensorHom_def' e d]
          monoidal
  rw [h4 f, h4 g, cancel_mono] at h3
  exact h3

/-- A morphism beside a passing object, conjugated by the passage. -/
theorem braiding_conj {P Q A A' Y : C} (f : P ⊗ A ⟶ Q ⊗ A') :
    P ◁ (β_ Y A).hom ≫ (α_ P A Y).inv ≫ f ▷ Y ≫ (α_ Q A' Y).hom ≫ Q ◁ (β_ Y A').inv =
      (α_ P Y A).inv ≫ (β_ Y P).inv ▷ A ≫ (α_ Y P A).hom ≫ Y ◁ f ≫ (α_ Y Q A').inv ≫
        (β_ Y Q).hom ▷ A' ≫ (α_ Q Y A').hom := by
  have h := BraidedCategory.braiding_naturality_right Y f
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono (Q ◁ (β_ Y A').hom), ← cancel_mono (α_ Q A' Y).inv]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  simp

/-- The inverse of the double braiding. -/
def omega (A B : C) : A ⊗ B ⟶ A ⊗ B :=
  (β_ B A).inv ≫ (β_ A B).inv

/-- The inverse double braiding of the outer two of three objects. -/
def omegaOuter (A B D : C) : (A ⊗ B) ⊗ D ⟶ (A ⊗ B) ⊗ D :=
  ((α_ A B D).hom ≫ A ◁ (β_ D B).inv ≫ (α_ A D B).inv) ≫ omega A D ▷ B ≫
    (α_ A D B).hom ≫ A ◁ (β_ D B).hom ≫ (α_ A B D).inv

theorem braiding_omega (A B : C) :
    ((β_ A B).hom ≫ (β_ B A).hom) ≫ omega A B = 𝟙 _ := by
  simp [omega]

theorem omega_natural {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ omega A' B' = omega A B ≫ (f ⊗ₘ g) := by
  simp only [omega]
  rw [← Category.assoc, BraidedCategory.braiding_inv_naturality, Category.assoc,
    BraidedCategory.braiding_inv_naturality, Category.assoc]

theorem omega_tensor_left (A B D : C) :
    omega (A ⊗ B) D = omegaOuter A B D ≫ (α_ A B D).hom ≫ A ◁ omega B D ≫ (α_ A B D).inv := by
  simp only [omega, omegaOuter, BraidedCategory.braiding_tensor_left_inv,
    BraidedCategory.braiding_tensor_right_inv]
  simp

theorem omegaOuter_eq (A B D : C) :
    omegaOuter A B D = (β_ A B).hom ▷ D ≫ (α_ B A D).hom ≫ B ◁ omega A D ≫ (α_ B A D).inv ≫
      (β_ A B).inv ▷ D := by
  rw [← cancel_mono ((β_ A B).hom ▷ D), ← cancel_mono (α_ B A D).hom]
  simp only [omegaOuter, Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id]
  have h := BraidedCategory.braiding_naturality_left (omega A D) B
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h
  simp only [h]
  simp

theorem omega_tensor_right (A B D : C) :
    (α_ A B D).hom ≫ omega A (B ⊗ D) = omega A B ▷ D ≫ omegaOuter A B D ≫ (α_ A B D).hom := by
  rw [omegaOuter_eq]
  simp only [omega, BraidedCategory.braiding_tensor_left_inv,
    BraidedCategory.braiding_tensor_right_inv]
  simp

/-- Double crossings of three objects in the two bracketings. -/
theorem omega_cocycle (A B D : C) :
    omega A B ▷ D ≫ omega (A ⊗ B) D =
      (α_ A B D).hom ≫ omega A (B ⊗ D) ≫ A ◁ omega B D ≫ (α_ A B D).inv := by
  rw [omega_tensor_left, reassoc_of% (omega_tensor_right A B D)]

section

variable {H : C} (μ : H ⊗ H ⟶ H) (a : ∀ A : C, H ⊗ A ⟶ A)

/-- A product in the first place acts twice on the first object. -/
theorem mul_left_pairAct {K A B B' : C} (b : K ⊗ B ⟶ B')
    (hμ : μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    ((α_ H H K).inv ≫ μ ▷ K) ▷ (A ⊗ B) ≫ pairAct (a A) b =
      (α_ H (H ⊗ K) (A ⊗ B)).hom ≫ H ◁ pairAct (a A) b ≫ actLeft (a A) B' := by
  rw [comp_whiskerRight, Category.assoc, ← tensorHom_id μ K, whisker_pairAct, hμ,
    id_whiskerRight, Category.id_comp]
  simp only [pairAct, tensorμ, actLeft, tensorHom_def']
  monoidal

/-- A product in the second place acts twice on the second object. -/
theorem mul_right_pairAct {K A A' B : C} (c : K ⊗ A ⟶ A')
    (hμ : μ ▷ B ≫ a B = (α_ H H B).hom ≫ H ◁ a B ≫ a B) :
    ((α_ K H H).hom ≫ K ◁ μ) ▷ (A ⊗ B) ≫ pairAct c (a B) =
      (α_ (K ⊗ H) H (A ⊗ B)).hom ≫ (K ⊗ H) ◁ actRight A (a B) ≫ pairAct c (a B) := by
  rw [comp_whiskerRight, Category.assoc, ← id_tensorHom K μ, whisker_pairAct, hμ,
    id_whiskerRight, Category.id_comp]
  simp only [pairAct, tensorμ, actRight, tensorHom_def',
    BraidedCategory.braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ K ◁ (H ◁ (β_ H A).hom) ▷ B ⊗≫
        K ◁ ((β_ H A).hom ▷ (H ⊗ B) ≫ (A ⊗ H) ◁ a B) ⊗≫
        (K ⊗ A) ◁ a B ⊗≫ c ▷ B := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

omit [BraidedCategory C] in
theorem unit_mul_act {B : C} (ι : 𝟙_ C ⟶ H)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)
    (hι : ∀ A, ι ▷ A ≫ a A = (λ_ A).hom) :
    (ι ▷ H ≫ μ) ▷ B ≫ a B = (λ_ H).hom ▷ B ≫ a B :=
  calc _ = 𝟙 _ ⊗≫ (ι ▷ (H ⊗ B) ≫ H ◁ a B) ⊗≫ a B := by
        rw [comp_whiskerRight, Category.assoc, hμ]
        monoidal
    _ = 𝟙 _ ⊗≫ a B ⊗≫ (ι ▷ B ≫ a B) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [hι]
        monoidal

omit [BraidedCategory C] in
theorem mul_unit_act {B : C} (ι : 𝟙_ C ⟶ H)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)
    (hι : ∀ A, ι ▷ A ≫ a A = (λ_ A).hom) :
    (H ◁ ι ≫ μ) ▷ B ≫ a B = (ρ_ H).hom ▷ B ≫ a B :=
  calc _ = 𝟙 _ ⊗≫ H ◁ (ι ▷ B ≫ a B) ⊗≫ a B := by
        rw [comp_whiskerRight, Category.assoc, hμ]
        monoidal
    _ = _ := by
        rw [hι]
        monoidal

omit [BraidedCategory C] in
theorem mul_assoc_act {B : C} (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    (μ ▷ H ≫ μ) ▷ B ≫ a B = ((α_ H H H).hom ≫ H ◁ μ ≫ μ) ▷ B ≫ a B := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [hμ]
  calc _ = 𝟙 _ ⊗≫ (μ ▷ (H ⊗ B) ≫ H ◁ a B) ⊗≫ a B := by monoidal
    _ = 𝟙 _ ⊗≫ (H ⊗ H) ◁ a B ⊗≫ (μ ▷ B ≫ a B) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (μ ▷ B ≫ a B) ⊗≫ a B := by
        rw [hμ]
        monoidal
    _ = _ := by monoidal

omit [BraidedCategory C] in
/-- A morphism applied to the first factor of a product changes the later action. -/
theorem endo_mul_act {K B : C} (S : K ⟶ H)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    (S ▷ H ≫ μ) ▷ B ≫ a B = (α_ K H B).hom ≫ K ◁ a B ≫ S ▷ B ≫ a B :=
  calc _ = 𝟙 _ ⊗≫ (S ▷ (H ⊗ B) ≫ H ◁ a B) ⊗≫ a B := by
        rw [comp_whiskerRight, Category.assoc, hμ]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

omit [BraidedCategory C] in
/-- A morphism applied to the second factor of a product changes the earlier action. -/
theorem mul_endo_act {K B : C} (S : K ⟶ H)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    (H ◁ S ≫ μ) ▷ B ≫ a B = (α_ H K B).hom ≫ H ◁ (S ▷ B ≫ a B) ≫ a B :=
  calc _ = 𝟙 _ ⊗≫ H ◁ (S ▷ B ≫ a B) ⊗≫ a B := by
        rw [comp_whiskerRight, Category.assoc, hμ]
        monoidal
    _ = _ := by monoidal

omit [BraidedCategory C] in
/-- The counit is multiplicative when it is the action on the unit object. -/
theorem mul_counit_act (e : H ⟶ 𝟙_ C) (he : a (𝟙_ C) = (ρ_ H).hom ≫ e)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    μ ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  have h := hμ (𝟙_ C)
  rw [he] at h
  rw [← cancel_epi (ρ_ (H ⊗ H)).hom, ← rightUnitor_naturality_assoc, h, tensorHom_def']
  monoidal

/-- Two pairs multiplied act one after the other. -/
theorem mul_pairAct (A B : C) (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A) :
    (tensorμ H H H H ≫ (μ ⊗ₘ μ)) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      (α_ (H ⊗ H) (H ⊗ H) (A ⊗ B)).hom ≫ (H ⊗ H) ◁ pairAct (a A) (a B) ≫
        pairAct (a A) (a B) := by
  rw [comp_whiskerRight, Category.assoc, whisker_pairAct, hμ, hμ]
  simp only [pairAct, ← tensorHom_comp_tensorHom]
  rw [tensor_associativity_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    tensorμ_natural_right_assoc]

end

section

variable {H : C} (μ : H ⊗ H ⟶ H) (a : ∀ A : C, H ⊗ A ⟶ A) (w : 𝟙_ C ⟶ H ⊗ H)

/-- A coproduct acting as the action on a pair of objects is multiplicative. -/
theorem mul_comul_act (Δ : H ⟶ H ⊗ H) (A B : C)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)
    (hΔ : Δ ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = a (A ⊗ B)) :
    (μ ≫ Δ) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      ((Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (μ ⊗ₘ μ)) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) := by
  rw [comp_whiskerRight, Category.assoc, hΔ, hμ, comp_whiskerRight, Category.assoc,
    mul_pairAct μ a A B hμ, tensorHom_def', comp_whiskerRight, Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ H ◁ Δ ▷ (A ⊗ B) ⊗≫
        (Δ ▷ ((H ⊗ H) ⊗ (A ⊗ B)) ≫ (H ⊗ H) ◁ pairAct (a A) (a B)) ⊗≫
        pairAct (a A) (a B) := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (Δ ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) ⊗≫
        (Δ ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [hΔ]
        monoidal

/-- An element multiplied into the first place of a pair. -/
theorem rightPair_act {A B : C} (ω : A ⊗ B ⟶ A ⊗ B)
    (hμ : μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)
    (hw : w ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = (λ_ (A ⊗ B)).hom ≫ ω) :
    ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      H ◁ ω ≫ actLeft (a A) B := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    mul_left_pairAct μ a (a B) hμ]
  calc _ = H ◁ ((λ_ (A ⊗ B)).inv ≫ w ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) ≫ actLeft (a A) B := by
        monoidal
    _ = _ := by rw [hw, Iso.inv_hom_id_assoc]

/-- An element multiplied into the second place of a pair. -/
theorem leftPair_act {A B : C} (ω : A ⊗ B ⟶ A ⊗ B)
    (hμ : μ ▷ B ≫ a B = (α_ H H B).hom ≫ H ◁ a B ≫ a B)
    (hw : w ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = (λ_ (A ⊗ B)).hom ≫ ω) :
    ((λ_ H).inv ≫ w ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      actRight A (a B) ≫ ω := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    mul_right_pairAct μ a (a A) hμ]
  calc _ = 𝟙 _ ⊗≫ (w ▷ (H ⊗ (A ⊗ B)) ≫ (H ⊗ H) ◁ actRight A (a B)) ⊗≫
        pairAct (a A) (a B) := by monoidal
    _ = 𝟙 _ ⊗≫ actRight A (a B) ⊗≫ (w ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [hw]
        monoidal

/-- The action of the monodromy. -/
theorem monodromy_act {A B : C} (ω : A ⊗ B ⟶ A ⊗ B)
    (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)
    (hw : w ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = (λ_ (A ⊗ B)).hom ≫ ω) :
    ((((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv) ▷ H ≫ (α_ (H ⊗ H) H H).hom) ≫ (μ ⊗ₘ μ)) ▷ (A ⊗ B) ≫
        pairAct (a A) (a B) =
      (α_ H H (A ⊗ B)).hom ≫ H ◁ (actRight A (a B) ≫ ω) ≫ actLeft (a A) B := by
  have e : ((((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv) ▷ H ≫ (α_ (H ⊗ H) H H).hom) ≫ (μ ⊗ₘ μ)) =
      ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ := by
    rw [tensorHom_def]
    monoidal
  rw [e, comp_whiskerRight, Category.assoc, mul_right_pairAct μ a (a A) (hμ B)]
  calc _ = 𝟙 _ ⊗≫ (((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ▷ (H ⊗ (A ⊗ B)) ≫
        (H ⊗ H) ◁ actRight A (a B)) ⊗≫ pairAct (a A) (a B) := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ actRight A (a B) ⊗≫
        (((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [rightPair_act μ a w ω (hμ A) hw]
        monoidal

end

/-- Acting on the left of a pair of objects, paired with a third object. -/
theorem pairAct_actLeft {H L A A' B D D' : C} (a : H ⊗ A ⟶ A') (c : L ⊗ D ⟶ D') :
    pairAct (actLeft a B) c =
      (H ⊗ L) ◁ ((α_ A B D).hom ≫ A ◁ (β_ D B).inv ≫ (α_ A D B).inv) ≫
        (α_ (H ⊗ L) (A ⊗ D) B).inv ≫ pairAct a c ▷ B ≫
          (α_ A' D' B).hom ≫ A' ◁ (β_ D' B).hom ≫ (α_ A' B D').inv := by
  have h := actRight_eq (A := B) c
  simp only [actRight, actLeft, Category.assoc] at h
  simp only [pairAct, tensorμ, actLeft, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ H ◁ (β_ L A).hom ▷ (B ⊗ D) ⊗≫
        (H ⊗ A) ◁ ((α_ L B D).inv ≫ (β_ L B).hom ▷ D ≫ (α_ B L D).hom ≫ B ◁ c) ⊗≫
        a ▷ (B ⊗ D') ⊗≫ 𝟙 _ := by
        simp only [tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ H ◁ ((β_ L A).hom ▷ (B ⊗ D) ≫ (A ⊗ L) ◁ (β_ D B).inv) ⊗≫
        (H ⊗ A) ◁ c ▷ B ⊗≫ ((H ⊗ A) ◁ (β_ D' B).hom ≫ a ▷ (B ⊗ D')) ⊗≫ 𝟙 _ := by
        rw [h]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, whisker_exchange a]
        simp only [tensorHom_def']
        monoidal

/-- Acting on the second of a pair of objects after passing the first. -/
theorem pairAct_actRight {H L A A' B D D' : C} (a : H ⊗ A ⟶ A') (c : L ⊗ D ⟶ D') :
    pairAct a (actRight B c) =
      (H ⊗ L) ◁ (α_ A B D).inv ≫ pairAct (actLeft a B) c ≫ (α_ A' B D').hom := by
  simp only [pairAct, tensorμ, actLeft, actRight, BraidedCategory.braiding_tensor_right_hom,
    tensorHom_def']
  monoidal

section

open BPHopfObj
variable {H : C} (μ : H ⊗ H ⟶ H) (ι : 𝟙_ C ⟶ H) (a : ∀ A : C, H ⊗ A ⟶ A) (w : 𝟙_ C ⟶ H ⊗ H)
  (hμ : ∀ A, μ ▷ A ≫ a A = (α_ H H A).hom ≫ H ◁ a A ≫ a A)

/-- The monodromy of a pair for a product that need not have a unit. -/
def monodromyWith : H ⊗ H ⟶ H ⊗ H :=
  insertCopairing w ≫ (μ ⊗ₘ μ)

/-- The composite of the last axiom for a product that need not have a unit. -/
def braidingCompositeWith (S : H ⟶ H) : H ⊗ H ⟶ H ⊗ H :=
  (((λ_ H).inv ≫ w ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ) ⊗ₘ
      ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H)) ≫
    (α_ H H (H ⊗ H)).hom ≫ H ◁ (α_ H H H).inv ≫
      (S ⊗ₘ ((monodromyWith μ w ≫ (β_ H H).inv ≫ monodromyWith μ w) ⊗ₘ S)) ≫
        H ◁ (α_ H H H).hom ≫ (α_ H H (H ⊗ H)).inv ≫ (μ ⊗ₘ μ)

include hμ in
omit [BraidedCategory C] in
theorem mul_actLeft (A B : C) :
    μ ▷ (A ⊗ B) ≫ actLeft (a A) B =
      (α_ H H (A ⊗ B)).hom ≫ H ◁ actLeft (a A) B ≫ actLeft (a A) B := by
  calc _ = 𝟙 _ ⊗≫ (μ ▷ A ≫ a A) ▷ B ⊗≫ 𝟙 _ := by
        simp only [actLeft]
        monoidal
    _ = _ := by
        rw [hμ]
        simp only [actLeft]
        monoidal

variable (hw : ∀ A B : C, w ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = (λ_ (A ⊗ B)).hom ≫ omega A B)

include hμ hw

theorem monodromy_act_omega (A B : C) :
    monodromyWith μ w ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      (α_ H H (A ⊗ B)).hom ≫ H ◁ (actRight A (a B) ≫ omega A B) ≫ actLeft (a A) B :=
  monodromy_act μ a w _ hμ (hw A B)

/-- The monodromy after the inverse crossing acts on the crossed objects. -/
theorem braidingInv_monodromy_act (A B : C) :
    ((β_ H H).inv ≫ monodromyWith μ w) ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      (H ⊗ H) ◁ (β_ B A).inv ≫ pairAct (a B) (a A) ≫ (β_ A B).inv := by
  have h₁ : actRight A (a B) ≫ omega A B =
      H ◁ (β_ B A).inv ≫ actLeft (a B) A ≫ (β_ A B).inv := by
    simp [actRight_eq, omega]
  have h₂ : H ◁ (β_ A B).inv ≫ actLeft (a A) B = actRight B (a A) ≫ (β_ A B).inv := by
    simp [actRight_eq]
  rw [comp_whiskerRight, Category.assoc, monodromy_act_omega μ a w hμ hw, h₁]
  calc _ = 𝟙 _ ⊗≫ ((β_ H H).inv ▷ (A ⊗ B) ≫ (H ⊗ H) ◁ (β_ B A).inv) ⊗≫ H ◁ actLeft (a B) A ⊗≫
        (H ◁ (β_ A B).inv ≫ actLeft (a A) B) := by monoidal
    _ = 𝟙 _ ⊗≫ (H ⊗ H) ◁ (β_ B A).inv ⊗≫ (β_ H H).inv ▷ (B ⊗ A) ⊗≫
        (H ◁ actLeft (a B) A ≫ actRight B (a A)) ≫ (β_ A B).inv := by
        rw [h₂, ← whisker_exchange]
        monoidal
    _ = _ := by
        rw [actLeft_actRight]
        calc _ = 𝟙 _ ⊗≫ (H ⊗ H) ◁ (β_ B A).inv ⊗≫
              ((β_ H H).inv ≫ (β_ H H).hom) ▷ (B ⊗ A) ⊗≫
              pairAct (a B) (a A) ≫ (β_ A B).inv := by monoidal
          _ = _ := by
              rw [Iso.inv_hom_id]
              monoidal

/-- The action of the first expansion of a copairing. -/
theorem insert_mul_act (A B D : C) :
    (w ≫ insertCopairing w ≫ μ ▷ (H ⊗ H)) ▷ (A ⊗ (B ⊗ D)) ≫
        pairAct (a A) (pairAct (a B) (a D)) = (λ_ _).hom ≫ omega A (B ⊗ D) := by
  have e : w ≫ insertCopairing w ≫ μ ▷ (H ⊗ H) =
      (w ≫ (((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ⊗ₘ 𝟙 H)) ≫ (α_ H H H).hom := by
    simp only [insertCopairing, tensorHom_id]
    monoidal
  have h : (H ⊗ H) ◁ (omega A B ▷ D) ≫ pairAct (actLeft (a A) B) (a D) =
      pairAct (H ◁ omega A B ≫ actLeft (a A) B) (a D) := by
    simp only [pairAct]
    rw [← tensorHom_id (omega A B) D, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [e, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, pairAct_assoc,
    ← whisker_exchange_assoc,
    reassoc_of% (whisker_pairAct _ (𝟙 H) (pairAct (a A) (a B)) (a D)),
    rightPair_act μ a w (omega A B) (hμ A) (hw A B), id_whiskerRight, Category.id_comp, ← h,
    pairAct_actLeft]
  calc _ = 𝟙 _ ⊗≫ (w ▷ ((A ⊗ B) ⊗ D) ≫ (H ⊗ H) ◁ (omega A B ▷ D)) ⊗≫
        (H ⊗ H) ◁ ((α_ A B D).hom ≫ A ◁ (β_ D B).inv ≫ (α_ A D B).inv) ≫
          (α_ (H ⊗ H) (A ⊗ D) B).inv ≫ pairAct (a A) (a D) ▷ B ≫
          (α_ A D B).hom ≫ A ◁ (β_ D B).hom := by monoidal
    _ = 𝟙 _ ⊗≫ omega A B ▷ D ⊗≫ (w ▷ ((A ⊗ B) ⊗ D) ≫
        (H ⊗ H) ◁ ((α_ A B D).hom ≫ A ◁ (β_ D B).inv ≫ (α_ A D B).inv)) ⊗≫
          pairAct (a A) (a D) ▷ B ⊗≫ A ◁ (β_ D B).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ omega A B ▷ D ⊗≫
        ((α_ A B D).hom ≫ A ◁ (β_ D B).inv ≫ (α_ A D B).inv) ⊗≫
          (w ▷ (A ⊗ D) ≫ pairAct (a A) (a D)) ▷ B ⊗≫ A ◁ (β_ D B).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = (λ_ _).hom ≫ (α_ A B D).inv ≫ (omega A B ▷ D ≫ omegaOuter A B D ≫ (α_ A B D).hom) := by
        rw [hw]
        simp only [omegaOuter]
        monoidal
    _ = _ := by rw [← omega_tensor_right, Iso.inv_hom_id_assoc]

/-- The action of the second expansion of a copairing. -/
theorem expand_mul_act (A B D : C) :
    (w ≫ ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv) ▷ H ≫ (α_ (H ⊗ H) H H).hom ≫
        (α_ H H (H ⊗ H)).hom ≫ H ◁ H ◁ μ) ▷ (A ⊗ (B ⊗ D)) ≫
        pairAct (a A) (pairAct (a B) (a D)) =
      (λ_ _).hom ≫ (α_ A B D).inv ≫ omega (A ⊗ B) D ≫ (α_ A B D).hom := by
  have e : w ≫ ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv) ▷ H ≫ (α_ (H ⊗ H) H H).hom ≫
        (α_ H H (H ⊗ H)).hom ≫ H ◁ H ◁ μ =
      w ≫ (𝟙 H ⊗ₘ ((λ_ H).inv ≫ w ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ)) := by
    rw [id_tensorHom]
    monoidal
  rw [e, comp_whiskerRight, Category.assoc, whisker_pairAct, id_whiskerRight, Category.id_comp,
    leftPair_act μ a w (omega B D) (hμ D) (hw B D), ← Category.comp_id (a A), ← pairAct_comp,
    pairAct_actRight, pairAct_actLeft, id_tensorHom, omega_tensor_left]
  calc _ = 𝟙 _ ⊗≫ (w ▷ ((A ⊗ (B ⊗ D))) ≫
        (H ⊗ H) ◁ (A ◁ (β_ D B).inv ≫ (α_ A D B).inv)) ⊗≫
          pairAct (a A) (a D) ▷ B ⊗≫ A ◁ (β_ D B).hom ⊗≫ A ◁ omega B D := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (β_ D B).inv ≫ (α_ A D B).inv) ⊗≫
          (w ▷ (A ⊗ D) ≫ pairAct (a A) (a D)) ▷ B ⊗≫ A ◁ (β_ D B).hom ⊗≫ A ◁ omega B D := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [hw]
        simp only [omegaOuter]
        monoidal

variable (hη : ∀ A, ι ▷ A ≫ a A = (λ_ A).hom)

include hη in
/-- A pair that cancels the copairing acts as nothing after the monodromy. -/
theorem cancel_monodromy_act (A B : C) (w' : 𝟙_ C ⟶ H ⊗ H)
    (h : w' ≫ monodromyWith μ w = (λ_ (𝟙_ C)).inv ≫ (ι ⊗ₘ ι)) :
    w' ▷ (A ⊗ B) ≫ (α_ H H (A ⊗ B)).hom ≫ H ◁ (actRight A (a B) ≫ omega A B) ≫
      actLeft (a A) B = (λ_ (A ⊗ B)).hom := by
  rw [← monodromy_act_omega μ a w hμ hw, ← comp_whiskerRight_assoc, h, comp_whiskerRight,
    Category.assoc, whisker_pairAct, hη, hη, pairAct, tensor_left_unitality]

include hη in
/-- The composite of the last axiom acts as the crossing. -/
theorem braidingComposite_act (S : H ⟶ H)
    (hl : (w ≫ S ▷ H) ≫ monodromyWith μ w = (λ_ (𝟙_ C)).inv ≫ (ι ⊗ₘ ι))
    (hr : (w ≫ H ◁ S) ≫ monodromyWith μ w = (λ_ (𝟙_ C)).inv ≫ (ι ⊗ₘ ι)) (A B : C) :
    braidingCompositeWith μ w S ▷ (A ⊗ B) ≫ pairAct (a A) (a B) =
      (β_ H H).hom ▷ (A ⊗ B) ≫ pairAct (a A) (a B) := by
  let G := monodromyWith μ w ≫ (β_ H H).inv ≫ monodromyWith μ w
  let L : H ⟶ H ⊗ H := (λ_ H).inv ≫ (w ≫ S ▷ H) ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ
  let R : H ⟶ H ⊗ H := (ρ_ H).inv ≫ H ◁ (w ≫ H ◁ S) ≫ (α_ H H H).inv ≫ μ ▷ H
  let I : H ⊗ (H ⊗ H) ⟶ H ⊗ H := (α_ H H H).inv ≫ G ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ
  let O : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ H :=
    (α_ H H (H ⊗ H)).hom ≫ H ◁ I ≫ (α_ H H H).inv ≫ μ ▷ H
  have hL : ((λ_ H).inv ≫ w ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ) ≫ S ▷ H = L := by
    simp only [L, Category.assoc]
    rw [whisker_exchange]
    monoidal
  have hR : ((ρ_ H).inv ≫ H ◁ w ≫ (α_ H H H).inv ≫ μ ▷ H) ≫ H ◁ S = R := by
    simp only [R, Category.assoc]
    rw [← whisker_exchange]
    monoidal
  have e₀ : ∀ l r : H ⟶ H ⊗ H, (l ⊗ₘ r) ≫ (α_ H H (H ⊗ H)).hom ≫ H ◁ (α_ H H H).inv ≫
      (S ⊗ₘ (G ⊗ₘ S)) ≫ H ◁ (α_ H H H).hom ≫ (α_ H H (H ⊗ H)).inv ≫ (μ ⊗ₘ μ) =
        ((l ≫ S ▷ H) ⊗ₘ (r ≫ H ◁ S)) ≫ O := fun l r => by
    rw [← tensorHom_comp_tensorHom, tensorHom_def S, tensorHom_def' _ S, tensorHom_def' μ μ,
      tensorHom_def (S ▷ H)]
    simp only [O, I, Category.assoc]
    monoidal
  have e : braidingCompositeWith μ w S = (L ⊗ₘ R) ≫ O := by
    rw [← hL, ← hR, ← e₀]
    rfl
  have hG : G ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = (H ⊗ H) ◁ (β_ B A).inv ≫
      ((α_ H H (B ⊗ A)).hom ≫ H ◁ (actRight B (a A) ≫ omega B A) ≫ actLeft (a B) A) ≫
        (β_ A B).inv := by
    simp only [G]
    rw [comp_whiskerRight, Category.assoc, braidingInv_monodromy_act μ a w hμ hw A B,
      ← whisker_exchange_assoc, ← Category.assoc (monodromyWith μ w ▷ (B ⊗ A)),
      monodromy_act_omega μ a w hμ hw]
  have hI : I ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = 𝟙 _ ⊗≫
      H ◁ H ◁ (actRight A (a B) ≫ (β_ B A).inv) ⊗≫ H ◁ (actRight B (a A) ≫ omega B A) ⊗≫
        actLeft (a B) A ⊗≫ (β_ A B).inv :=
    calc _ = 𝟙 _ ⊗≫ G ▷ H ▷ (A ⊗ B) ⊗≫
          (((α_ H H H).hom ≫ H ◁ μ) ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
          simp only [I]
          monoidal
      _ = 𝟙 _ ⊗≫ (G ▷ (H ⊗ (A ⊗ B)) ≫ (H ⊗ H) ◁ actRight A (a B)) ⊗≫
          pairAct (a A) (a B) := by
          rw [mul_right_pairAct μ a (a A) (hμ B)]
          monoidal
      _ = 𝟙 _ ⊗≫ (H ⊗ H) ◁ actRight A (a B) ⊗≫
          (G ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [hG]
          monoidal
  have hO : O ▷ (A ⊗ B) ≫ pairAct (a A) (a B) = 𝟙 _ ⊗≫
      H ◁ H ◁ H ◁ (actRight A (a B) ≫ (β_ B A).inv) ⊗≫ H ◁ H ◁ (actRight B (a A) ≫ omega B A) ⊗≫
        H ◁ (actLeft (a B) A ≫ (β_ A B).inv) ⊗≫ actLeft (a A) B :=
    calc _ = 𝟙 _ ⊗≫ (H ◁ I) ▷ (A ⊗ B) ⊗≫
          (((α_ H H H).inv ≫ μ ▷ H) ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) := by
          simp only [O]
          monoidal
      _ = 𝟙 _ ⊗≫ H ◁ (I ▷ (A ⊗ B) ≫ pairAct (a A) (a B)) ⊗≫ actLeft (a A) B := by
          rw [mul_left_pairAct μ a (a B) (hμ A)]
          monoidal
      _ = _ := by
          rw [hI]
          monoidal
  -- the coaction on the right
  have hP : H ◁ (actRight A (a B) ≫ (β_ B A).inv) ≫ actRight B (a A) ≫ omega B A =
      H ◁ (actRight A (a B) ≫ omega A B) ≫ actLeft (a A) B ≫ (β_ B A).inv := by
    simp [actRight_eq, omega]
  have hR' : R ▷ (A ⊗ B) ≫ (α_ H H (A ⊗ B)).hom ≫ H ◁ (actRight A (a B) ≫ (β_ B A).inv) ≫
      actRight B (a A) ≫ omega B A = actLeft (a A) B ≫ (β_ B A).inv := by
    rw [hP]
    calc _ = 𝟙 _ ⊗≫ H ◁ (w ≫ H ◁ S) ▷ (A ⊗ B) ⊗≫
          (μ ▷ (H ⊗ (A ⊗ B)) ≫ H ◁ (actRight A (a B) ≫ omega A B)) ⊗≫
            actLeft (a A) B ≫ (β_ B A).inv := by
          simp only [R]
          monoidal
      _ = 𝟙 _ ⊗≫ H ◁ (w ≫ H ◁ S) ▷ (A ⊗ B) ⊗≫
          (H ⊗ H) ◁ (actRight A (a B) ≫ omega A B) ⊗≫
            (μ ▷ (A ⊗ B) ≫ actLeft (a A) B) ≫ (β_ B A).inv := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ H ◁ ((w ≫ H ◁ S) ▷ (A ⊗ B) ≫ (α_ H H (A ⊗ B)).hom ≫
          H ◁ (actRight A (a B) ≫ omega A B) ≫ actLeft (a A) B) ⊗≫
            actLeft (a A) B ≫ (β_ B A).inv := by
          rw [mul_actLeft μ a hμ]
          monoidal
      _ = _ := by
          rw [cancel_monodromy_act μ ι a w hμ hw hη A B _ hr]
          monoidal
  -- the coaction on the left
  have h₁ : actLeft (a B) A = H ◁ (β_ B A).hom ≫ actRight A (a B) ≫ (β_ B A).inv := by
    simp [actRight_eq]
  have hL' : L ▷ (B ⊗ A) ≫ (α_ H H (B ⊗ A)).hom ≫ H ◁ (actLeft (a B) A ≫ (β_ A B).inv) ≫
      actLeft (a A) B = actLeft (a B) A ≫ (β_ B A).hom :=
    calc _ = 𝟙 _ ⊗≫ (w ≫ S ▷ H) ▷ (H ⊗ (B ⊗ A)) ⊗≫
          H ◁ (μ ▷ (B ⊗ A) ≫ actLeft (a B) A) ⊗≫ H ◁ (β_ A B).inv ⊗≫ actLeft (a A) B := by
          simp only [L]
          monoidal
      _ = 𝟙 _ ⊗≫ ((w ≫ S ▷ H) ▷ (H ⊗ (B ⊗ A)) ≫ (H ⊗ H) ◁ actLeft (a B) A) ⊗≫
          H ◁ (actLeft (a B) A ≫ (β_ A B).inv) ⊗≫ actLeft (a A) B := by
          rw [mul_actLeft μ a hμ]
          monoidal
      _ = 𝟙 _ ⊗≫ actLeft (a B) A ⊗≫ ((w ≫ S ▷ H) ▷ (B ⊗ A) ≫ (H ⊗ H) ◁ (β_ B A).hom) ⊗≫
          H ◁ (actRight A (a B) ≫ omega A B) ⊗≫ actLeft (a A) B := by
          rw [← whisker_exchange]
          nth_rewrite 2 [h₁]
          simp only [omega]
          monoidal
      _ = 𝟙 _ ⊗≫ actLeft (a B) A ⊗≫ (β_ B A).hom ⊗≫ ((w ≫ S ▷ H) ▷ (A ⊗ B) ≫
          (α_ H H (A ⊗ B)).hom ≫ H ◁ (actRight A (a B) ≫ omega A B) ≫ actLeft (a A) B) := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [cancel_monodromy_act μ ι a w hμ hw hη A B _ hl]
          monoidal
  have h₂ : H ◁ (β_ B A).inv ≫ actLeft (a B) A ≫ (β_ B A).hom = actRight A (a B) :=
    (actRight_eq _).symm
  rw [e, comp_whiskerRight, Category.assoc, hO]
  calc _ = 𝟙 _ ⊗≫ H ◁ R ▷ (A ⊗ B) ⊗≫
        (L ▷ (H ⊗ (H ⊗ (A ⊗ B))) ≫
          (H ⊗ H) ◁ (H ◁ (actRight A (a B) ≫ (β_ B A).inv) ≫ actRight B (a A) ≫ omega B A)) ⊗≫
        H ◁ (actLeft (a B) A ≫ (β_ A B).inv) ⊗≫ actLeft (a A) B := by
        rw [tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (R ▷ (A ⊗ B) ≫ (α_ H H (A ⊗ B)).hom ≫
        H ◁ (actRight A (a B) ≫ (β_ B A).inv) ≫ actRight B (a A) ≫ omega B A) ⊗≫
        (L ▷ (B ⊗ A) ≫ (α_ H H (B ⊗ A)).hom ≫ H ◁ (actLeft (a B) A ≫ (β_ A B).inv) ≫
          actLeft (a A) B) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ actLeft (a A) B ≫
        (H ◁ (β_ B A).inv ≫ actLeft (a B) A ≫ (β_ B A).hom)) := by
        rw [hR', hL']
        monoidal
    _ = _ := by
        rw [h₂, actLeft_actRight]
        monoidal

end

omit [BraidedCategory C] in
/-- Morphisms to a self-dual object are determined by their maxima. -/
theorem ext_evaluation {A Z : C} [ExactPairing A A] {f g : Z ⟶ A}
    (h : A ◁ f ≫ ε_ A A = A ◁ g ≫ ε_ A A) : f = g := by
  have e : ∀ k : Z ⟶ A,
      k = 𝟙 _ ⊗≫ η_ A A ▷ Z ⊗≫ A ◁ (A ◁ k ≫ ε_ A A) ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ A A ▷ Z ≫ (A ⊗ A) ◁ k) ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  rw [e f, e g, h]

/-- A transposed action of one factor cancels the other on the left. -/
theorem antipode_act_left {H A : C} [ExactPairing A A] (Δ : H ⟶ H ⊗ H) (e : H ⟶ 𝟙_ C)
    (a σ : H ⊗ A ⟶ A)
    (ht : a ▷ A ≫ ε_ A A = (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫ A ◁ σ ≫ ε_ A A)
    (hΔ : Δ ▷ (A ⊗ A) ≫ pairAct a a ≫ ε_ A A = e ▷ (A ⊗ A) ≫ (λ_ _).hom ≫ ε_ A A) :
    Δ ▷ A ≫ (α_ H H A).hom ≫ H ◁ a ≫ σ = e ▷ A ≫ (λ_ A).hom := by
  refine ext_evaluation ?_
  rw [← cancel_epi (α_ A H A).hom, ← cancel_epi ((β_ H A).hom ▷ A),
    ← cancel_epi (α_ H A A).inv]
  have h1 : (α_ H A A).inv ≫ (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫
        A ◁ (Δ ▷ A ≫ (α_ H H A).hom ≫ H ◁ a ≫ σ) ≫ ε_ A A =
      Δ ▷ (A ⊗ A) ≫ pairAct a a ≫ ε_ A A := by
    rw [pairAct_eq]
    simp only [actRight, actLeft, Category.assoc]
    rw [ht]
    calc _ = 𝟙 _ ⊗≫ ((β_ H A).hom ≫ A ◁ Δ) ▷ A ⊗≫ A ◁ (H ◁ a ⊗≫ σ) ⊗≫ ε_ A A := by monoidal
      _ = 𝟙 _ ⊗≫ Δ ▷ A ▷ A ⊗≫ H ◁ (β_ H A).hom ▷ A ⊗≫
          ((β_ H A).hom ▷ (H ⊗ A) ≫ (A ⊗ H) ◁ a) ⊗≫ A ◁ σ ⊗≫ ε_ A A := by
          rw [← BraidedCategory.braiding_naturality_left,
            BraidedCategory.braiding_tensor_left_hom]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have h2 : (α_ H A A).inv ≫ (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫
        A ◁ (e ▷ A ≫ (λ_ A).hom) ≫ ε_ A A = e ▷ (A ⊗ A) ≫ (λ_ _).hom ≫ ε_ A A :=
    calc _ = 𝟙 _ ⊗≫ ((β_ H A).hom ≫ A ◁ e) ▷ A ⊗≫ ε_ A A := by monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
          monoidal
  rw [h1, h2, hΔ]

/-- The transposed action seen on a minimum. -/
theorem coevaluation_transpose {H A : C} [ExactPairing A A] (a σ : H ⊗ A ⟶ A)
    (ht : a ▷ A ≫ ε_ A A = (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫ A ◁ σ ≫ ε_ A A) :
    H ◁ η_ A A ≫ actRight A a = H ◁ η_ A A ≫ actLeft σ A := by
  have e : ∀ k : H ⊗ 𝟙_ C ⟶ A ⊗ A, k =
      𝟙 _ ⊗≫ H ◁ η_ A A ⊗≫ (𝟙 _ ⊗≫ k ▷ A ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A : H ⊗ A ⟶ A) ▷ A ⊗≫ 𝟙 _ := by
    intro k
    symm
    calc _ = 𝟙 _ ⊗≫ ((H ⊗ 𝟙_ C) ◁ η_ A A ≫ k ▷ (A ⊗ A)) ⊗≫ A ◁ ε_ A A ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ A ◁ (A ◁ η_ A A ⊗≫ ε_ A A ▷ A) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          monoidal
  have h1 : (𝟙 _ ⊗≫ (H ◁ η_ A A ≫ actRight A a) ▷ A ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A : H ⊗ A ⟶ A) = σ := by
    simp only [actRight]
    have hn := BraidedCategory.braiding_naturality_right H (η_ A A)
    rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at hn
    calc _ = 𝟙 _ ⊗≫ H ◁ η_ A A ▷ A ⊗≫ (β_ H A).hom ▷ A ▷ A ⊗≫ A ◁ (a ▷ A ≫ ε_ A A) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (H ◁ η_ A A ≫ (α_ H A A).inv ≫ (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫
          A ◁ (β_ H A).hom ≫ (α_ A A H).inv) ▷ A ⊗≫ A ◁ A ◁ σ ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 _ := by
          rw [ht]
          monoidal
      _ = 𝟙 _ ⊗≫ (η_ A A ▷ (H ⊗ A) ≫ (A ⊗ A) ◁ σ) ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 _ := by
          rw [hn]
          monoidal
      _ = 𝟙 _ ⊗≫ σ ⊗≫ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  have h2 : (𝟙 _ ⊗≫ (H ◁ η_ A A ≫ actLeft σ A) ▷ A ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A : H ⊗ A ⟶ A) = σ :=
    calc _ = 𝟙 _ ⊗≫ H ◁ η_ A A ▷ A ⊗≫ (σ ▷ (A ⊗ A) ≫ A ◁ ε_ A A) ⊗≫ 𝟙 _ := by
          simp only [actLeft]
          monoidal
      _ = 𝟙 _ ⊗≫ H ◁ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ σ ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  rw [e (H ◁ η_ A A ≫ actRight A a), e (H ◁ η_ A A ≫ actLeft σ A), h1, h2]

/-- A transposed action of one factor cancels the other on the right. -/
theorem antipode_act_right {H A : C} [ExactPairing A A] (Δ : H ⟶ H ⊗ H) (e : H ⟶ 𝟙_ C)
    (a σ : H ⊗ A ⟶ A)
    (ht : a ▷ A ≫ ε_ A A = (β_ H A).hom ▷ A ≫ (α_ A H A).hom ≫ A ◁ σ ≫ ε_ A A)
    (hΔ : H ◁ η_ A A ≫ Δ ▷ (A ⊗ A) ≫ pairAct a a = (ρ_ H).hom ≫ e ≫ η_ A A) :
    Δ ▷ A ≫ (α_ H H A).hom ≫ H ◁ σ ≫ a = e ▷ A ≫ (λ_ A).hom := by
  let G : H ⊗ A ⟶ A := Δ ▷ A ≫ (α_ H H A).hom ≫ H ◁ σ ≫ a
  have h : H ◁ η_ A A ≫ Δ ▷ (A ⊗ A) ≫ pairAct a a = H ◁ η_ A A ≫ actLeft G A := by
    rw [whisker_exchange_assoc, pairAct_eq]
    calc _ = 𝟙 _ ⊗≫ Δ ⊗≫ H ◁ (H ◁ η_ A A ≫ actRight A a) ⊗≫ actLeft a A := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ ▷ 𝟙_ C ≫ (H ⊗ H) ◁ η_ A A) ⊗≫ H ◁ actLeft σ A ⊗≫ actLeft a A := by
          rw [coevaluation_transpose a σ ht]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [actLeft, G]
          monoidal
  have e' : ∀ k : H ⊗ A ⟶ A, k =
      𝟙 _ ⊗≫ (H ◁ η_ A A ≫ actLeft k A) ▷ A ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ H ◁ η_ A A ▷ A ⊗≫ (k ▷ (A ⊗ A) ≫ A ◁ ε_ A A) ⊗≫ 𝟙 _ := by
          simp only [actLeft]
          monoidal
      _ = 𝟙 _ ⊗≫ H ◁ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ k ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  refine (e' G).trans ((?_ : _ = _).trans (e' (e ▷ A ≫ (λ_ A).hom)).symm)
  rw [← h, hΔ]
  congr 3
  simp only [actLeft]
  calc _ = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ A A) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

end CategoryTheory.ActionAlgebra
