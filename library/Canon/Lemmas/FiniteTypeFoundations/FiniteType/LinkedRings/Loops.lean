/-
Loops that link objects of a braided monoidal category.
-/
import Canon.Lemmas.Pivotal.Braided

/-!
# Loops that link objects

A cup `η` and a cap `ev` of a leg and a partner close an endomorphism into a loop. A loop around a
tensor product is a chain: one leg links the first factor and the other leg, with the opposite
sign, the second one. A loop that links a leg of another loop slides over the cup to the other
leg of that loop.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.clasp`: the double braiding or its inverse.
* `FiniteTypeFoundations.LinkedRings.closeLoop`, `FiniteTypeFoundations.LinkedRings.chain`.

## Main results

* `FiniteTypeFoundations.LinkedRings.closeLoop_clasp_tensor`: a loop around two objects.
* `FiniteTypeFoundations.LinkedRings.moveLeg`, `FiniteTypeFoundations.LinkedRings.slide`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- An object passes a cup of a loop. -/
theorem cup_pass (X : C) :
    (ρ_ X).inv ≫ X ◁ η ⊗≫ (β_ X s).hom ▷ s' =
      (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ (β_ X s').inv ⊗≫ 𝟙 ((s ⊗ X) ⊗ s') := by
  have h : X ◁ η ≫ (β_ X (s ⊗ s')).hom = (β_ X (𝟙_ C)).hom ≫ η ▷ X :=
    BraidedCategory.braiding_naturality_right X η
  calc (ρ_ X).inv ≫ X ◁ η ⊗≫ (β_ X s).hom ▷ s'
      = (ρ_ X).inv ≫ (X ◁ η ≫ (β_ X (s ⊗ s')).hom) ⊗≫ s ◁ (β_ X s').inv ⊗≫
          𝟙 ((s ⊗ X) ⊗ s') := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        calc _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (β_ X s).hom ▷ s' ⊗≫
              s ◁ ((β_ X s').hom ≫ (β_ X s').inv) ⊗≫ 𝟙 ((s ⊗ X) ⊗ s') := by
              rw [Iso.hom_inv_id]; monoidal
          _ = _ := by monoidal
    _ = _ := by
        rw [h, braiding_tensorUnit_right]
        monoidal

/-- An object passes a cap of a loop. -/
theorem cap_pass (X : C) :
    (β_ s X).hom ▷ s' ⊗≫ X ◁ ev ≫ (ρ_ X).hom =
      𝟙 ((s ⊗ X) ⊗ s') ⊗≫ s ◁ (β_ s' X).inv ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
  have h : ev ▷ X ≫ (β_ (𝟙_ C) X).hom = (β_ (s ⊗ s') X).hom ≫ X ◁ ev :=
    (BraidedCategory.braiding_naturality_left ev X)
  calc (β_ s X).hom ▷ s' ⊗≫ X ◁ ev ≫ (ρ_ X).hom
      = 𝟙 ((s ⊗ X) ⊗ s') ⊗≫ s ◁ (β_ s' X).inv ⊗≫
          ((β_ (s ⊗ s') X).hom ≫ X ◁ ev) ≫ (ρ_ X).hom := by
        rw [BraidedCategory.braiding_tensor_left_hom]
        calc _ = 𝟙 ((s ⊗ X) ⊗ s') ⊗≫ s ◁ ((β_ s' X).inv ≫ (β_ s' X).hom) ⊗≫
              (β_ s X).hom ▷ s' ⊗≫ X ◁ ev ≫ (ρ_ X).hom := by
              rw [Iso.inv_hom_id]; monoidal
          _ = _ := by monoidal
    _ = _ := by
        rw [← h, braiding_tensorUnit_left]
        monoidal

/-- The double braiding of two objects or its inverse. -/
def clasp : Bool → ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y
  | true => Pivotal.monodromy
  | false => fun X Y => (β_ Y X).inv ≫ (β_ X Y).inv

/-- The two clasps cancel. -/
@[simp] theorem clasp_comp_not (σ : Bool) (X Y : C) : clasp σ X Y ≫ clasp (!σ) X Y = 𝟙 _ := by
  cases σ <;> simp [clasp, Pivotal.monodromy]

/-- The clasps are natural. -/
theorem clasp_naturality (σ : Bool) {X X' Y Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (a ⊗ₘ b) ≫ clasp σ X' Y' = clasp σ X Y ≫ (a ⊗ₘ b) := by
  cases σ <;> simp [clasp, Pivotal.monodromy]

/-- An endomorphism closed by a loop on the right. -/
def closeLoop {V : C} (f : V ⊗ s ⟶ V ⊗ s) : V ⟶ V :=
  (ρ_ V).inv ≫ V ◁ η ⊗≫ f ▷ s' ⊗≫ V ◁ ev ≫ (ρ_ V).hom

/-- Two objects linked with one loop between them. -/
def chain {A B : C} (f : A ⊗ s ⟶ A ⊗ s) (g : s' ⊗ B ⟶ s' ⊗ B) : A ⊗ B ⟶ A ⊗ B :=
  A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ (f ⊗ₘ g) ⊗≫ A ◁ (ev ▷ B ≫ (λ_ B).hom)

/-- A positively clasped loop around a tensor product links the two factors with its two legs. -/
theorem closeLoop_monodromy_tensor (A B : C) (ψ : s ⟶ s) :
    closeLoop η ev (Pivotal.monodromy (A ⊗ B) s ≫ (A ⊗ B) ◁ ψ) =
      chain η ev (Pivotal.monodromy A s ≫ A ◁ ψ) (clasp false s' B) := by
  calc closeLoop η ev (Pivotal.monodromy (A ⊗ B) s ≫ (A ⊗ B) ◁ ψ)
      = 𝟙 (A ⊗ B) ⊗≫ A ◁ ((ρ_ B).inv ≫ B ◁ η ⊗≫ (β_ B s).hom ▷ s') ⊗≫
          (Pivotal.monodromy A s ▷ B ≫ ((A ◁ ψ) ▷ B)) ▷ s' ⊗≫
          A ◁ ((β_ s B).hom ▷ s' ⊗≫ B ◁ ev ≫ (ρ_ B).hom) ⊗≫ 𝟙 (A ⊗ B) := by
        have hψ : (β_ s B).hom ≫ B ◁ ψ = ψ ▷ B ≫ (β_ s B).hom :=
          (BraidedCategory.braiding_naturality_left ψ B).symm
        simp only [closeLoop, Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        calc _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ ((ρ_ B).inv ≫ B ◁ η ⊗≫ (β_ B s).hom ▷ s') ⊗≫
              ((β_ A s).hom ≫ (β_ s A).hom) ▷ B ▷ s' ⊗≫
              A ◁ ((β_ s B).hom ≫ B ◁ ψ) ▷ s' ⊗≫
              A ◁ (B ◁ ev ≫ (ρ_ B).hom) ⊗≫ 𝟙 (A ⊗ B) := by monoidal
          _ = _ := by rw [hψ]; monoidal
    _ = _ := by
        rw [cup_pass, cap_pass]
        calc _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫
              ((A ⊗ s) ◁ (β_ B s').inv ≫
                (Pivotal.monodromy A s ≫ A ◁ ψ) ▷ (B ⊗ s')) ⊗≫
              (A ⊗ s) ◁ (β_ s' B).inv ⊗≫ A ◁ (ev ▷ B ≫ (λ_ B).hom) := by monoidal
          _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫
              ((Pivotal.monodromy A s ≫ A ◁ ψ) ▷ (s' ⊗ B) ≫
                (A ⊗ s) ◁ clasp false s' B) ⊗≫ A ◁ (ev ▷ B ≫ (λ_ B).hom) := by
              rw [whisker_exchange]; simp only [clasp]; monoidal
          _ = _ := by rw [chain, tensorHom_def]; monoidal

/-- A loop around a tensor product links the two factors with its two legs. -/
theorem closeLoop_clasp_tensor (σ : Bool) (A B : C) (ψ : s ⟶ s) :
    closeLoop η ev (clasp σ (A ⊗ B) s ≫ (A ⊗ B) ◁ ψ) =
      chain η ev (clasp σ A s ≫ A ◁ ψ) (clasp (!σ) s' B) := by
  cases σ
  · exact @closeLoop_monodromy_tensor C _ _ (reverseBraiding C) _ _ η ev A B ψ
  · exact closeLoop_monodromy_tensor η ev A B ψ

/-- A clasp with a leg of a loop is moved to the other leg. -/
theorem moveLeg (X : C) :
    (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ Pivotal.monodromy s' X =
      (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ (β_ X s').inv ⊗≫ clasp false s X ▷ s' ⊗≫
        s ◁ (β_ X s').hom := by
  have hc := clasp_comp_not false s X
  have h1 : η ▷ X ≫ (Pivotal.monodromy (s ⊗ s') X) = η ▷ X := by
    rw [Pivotal.monodromy_naturality_left]
    simp [Pivotal.monodromy]
  have h2 : Pivotal.monodromy (s ⊗ s') X =
      𝟙 _ ⊗≫ s ◁ (β_ s' X).hom ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫ s ◁ (β_ X s').hom ⊗≫ 𝟙 _ := by
    simp only [Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  -- the same with the clasp on the second leg first
  have h3 : Pivotal.monodromy (s ⊗ s') X ⊗≫ s ◁ (β_ X s').inv ⊗≫ clasp false s X ▷ s' ⊗≫
        s ◁ (β_ X s').hom = 𝟙 _ ⊗≫ s ◁ Pivotal.monodromy s' X := by
    rw [h2]
    calc _ = 𝟙 _ ⊗≫ s ◁ (β_ s' X).hom ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫
          s ◁ ((β_ X s').hom ≫ (β_ X s').inv) ⊗≫ clasp false s X ▷ s' ⊗≫
          s ◁ (β_ X s').hom := by monoidal
      _ = 𝟙 _ ⊗≫ s ◁ (β_ s' X).hom ⊗≫ (Pivotal.monodromy s X ≫ clasp false s X) ▷ s' ⊗≫
          s ◁ (β_ X s').hom := by rw [Iso.hom_inv_id]; monoidal
      _ = _ := by
        rw [show Pivotal.monodromy s X ≫ clasp false s X = 𝟙 _ from clasp_comp_not true s X,
          Pivotal.monodromy]
        monoidal
  calc (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ Pivotal.monodromy s' X
      = (λ_ X).inv ≫ η ▷ X ≫ (𝟙 _ ⊗≫ s ◁ Pivotal.monodromy s' X) := by monoidal
    _ = (λ_ X).inv ≫ (η ▷ X ≫ Pivotal.monodromy (s ⊗ s') X) ⊗≫ s ◁ (β_ X s').inv ⊗≫
        clasp false s X ▷ s' ⊗≫ s ◁ (β_ X s').hom := by rw [← h3]; monoidal
    _ = _ := by rw [h1]

/-- A loop between a leg of another loop and `E` slides to the other leg. -/
theorem slide (E : C) (ψ : s ⟶ s) (g : s' ⊗ E ⟶ s' ⊗ E) :
    (λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ chain η ev (Pivotal.monodromy s' s ≫ s' ◁ ψ) g =
      (λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv ⊗≫
        chain η ev (clasp false s s ≫ s ◁ ψ) g ▷ s' ⊗≫ s ◁ (β_ E s').hom := by
  -- the morphism after the clasp
  let G : s ⊗ (s' ⊗ E) ⟶ E := (ψ ⊗ₘ g) ⊗≫ ev ▷ E ≫ (λ_ E).hom
  have hG : (β_ s s').hom ▷ (s' ⊗ E) ⊗≫ s' ◁ G =
      𝟙 _ ⊗≫ s ◁ (β_ (s' ⊗ E) s').inv ⊗≫ G ▷ s' ≫ (β_ E s').hom := by
    rw [BraidedCategory.braiding_naturality_left G s', BraidedCategory.braiding_tensor_left_hom
      s (s' ⊗ E) s']
    calc _ = 𝟙 _ ⊗≫ s ◁ ((β_ (s' ⊗ E) s').inv ≫ (β_ (s' ⊗ E) s').hom) ⊗≫
          (β_ s s').hom ▷ (s' ⊗ E) ⊗≫ s' ◁ G := by rw [Iso.inv_hom_id]; monoidal
      _ = _ := by monoidal
  have hη : s' ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ (β_ s s').inv ▷ (s' ⊗ E) ⊗≫
        s ◁ (β_ (s' ⊗ E) s').inv =
      (β_ E s').inv ≫ ((λ_ E).inv ≫ η ▷ E) ▷ s' ⊗≫ 𝟙 _ := by
    calc _ = (s' ◁ ((λ_ E).inv ≫ η ▷ E ≫ (α_ s s' E).hom) ≫ (β_ (s ⊗ (s' ⊗ E)) s').inv) ⊗≫
          𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_inv s (s' ⊗ E) s']; monoidal
      _ = _ := by
          rw [BraidedCategory.braiding_inv_naturality_right]
          monoidal
  calc (λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ chain η ev (Pivotal.monodromy s' s ≫ s' ◁ ψ) g
      = (λ_ E).inv ≫ (η ▷ E ≫ (s ⊗ s') ◁ ((λ_ E).inv ≫ η ▷ E)) ⊗≫
          s ◁ (Pivotal.monodromy s' s ▷ (s' ⊗ E) ⊗≫ s' ◁ G) := by
        simp only [chain, G, tensorHom_def]; monoidal
    _ = ((λ_ E).inv ≫ η ▷ E) ⊗≫
          ((λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ Pivotal.monodromy s' s) ▷ (s' ⊗ E) ⊗≫ s ◁ s' ◁ G := by
        rw [← whisker_exchange]; monoidal
    _ = ((λ_ E).inv ≫ η ▷ E) ⊗≫
          ((λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ (β_ s s').inv ⊗≫ clasp false s s ▷ s') ▷ (s' ⊗ E) ⊗≫
            s ◁ ((β_ s s').hom ▷ (s' ⊗ E) ⊗≫ s' ◁ G) := by
        rw [moveLeg]; monoidal
    _ = ((λ_ E).inv ≫ η ▷ E) ⊗≫
          ((λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ (β_ s s').inv) ▷ (s' ⊗ E) ⊗≫
            (clasp false s s ▷ (s' ⊗ (s' ⊗ E)) ≫ (s ⊗ s) ◁ (β_ (s' ⊗ E) s').inv) ⊗≫
              s ◁ (G ▷ s' ≫ (β_ E s').hom) := by
        rw [hG]; monoidal
    _ = (λ_ E).inv ≫ (η ▷ E ≫ (s ⊗ s') ◁ ((λ_ E).inv ≫ η ▷ E)) ⊗≫
          s ◁ ((β_ s s').inv ▷ (s' ⊗ E) ⊗≫ s ◁ (β_ (s' ⊗ E) s').inv) ⊗≫
            clasp false s s ▷ ((s' ⊗ E) ⊗ s') ⊗≫ s ◁ (G ▷ s' ≫ (β_ E s').hom) := by
        rw [← whisker_exchange (clasp false s s), ← whisker_exchange η]; monoidal
    _ = (λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (s' ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫
          (β_ s s').inv ▷ (s' ⊗ E) ⊗≫ s ◁ (β_ (s' ⊗ E) s').inv) ⊗≫
            clasp false s s ▷ ((s' ⊗ E) ⊗ s') ⊗≫ s ◁ (G ▷ s' ≫ (β_ E s').hom) := by monoidal
    _ = _ := by
        rw [hη]
        simp only [chain, G, tensorHom_def]
        monoidal

omit [BraidedCategory C] in
/-- Endomorphisms of the linked objects come out of the chain. -/
theorem chain_comp {A B : C} (f : A ⊗ s ⟶ A ⊗ s) (g : s' ⊗ B ⟶ s' ⊗ B) (a : A ⟶ A) (b : B ⟶ B) :
    chain η ev (f ≫ a ▷ s) (g ≫ s' ◁ b) = chain η ev f g ≫ (a ⊗ₘ b) := by
  calc chain η ev (f ≫ a ▷ s) (g ≫ s' ◁ b)
      = A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ (f ▷ (s' ⊗ B) ≫ (a ▷ s) ▷ (s' ⊗ B) ≫ (A ⊗ s) ◁ g) ⊗≫
          A ◁ ((s ⊗ s') ◁ b ≫ ev ▷ B) ⊗≫ A ◁ (λ_ B).hom := by
        simp only [chain, tensorHom_def]; monoidal
    _ = A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ (f ▷ (s' ⊗ B) ≫ (A ⊗ s) ◁ g) ⊗≫
          (a ▷ ((s ⊗ s') ⊗ B) ≫ A ◁ ev ▷ B) ⊗≫ A ◁ (𝟙_ C) ◁ b ⊗≫ A ◁ (λ_ B).hom := by
        rw [← whisker_exchange (a ▷ s) g, whisker_exchange ev]; monoidal
    _ = A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ (f ▷ (s' ⊗ B) ≫ (A ⊗ s) ◁ g) ⊗≫
          A ◁ ev ▷ B ⊗≫ (a ▷ B ≫ A ◁ b) := by
        rw [← whisker_exchange a (ev ▷ B)]; monoidal
    _ = _ := by simp only [chain, tensorHom_def]; monoidal

omit [BraidedCategory C] in
/-- Chains of loops associate. -/
theorem chain_assoc {A E : C} (f : A ⊗ s ⟶ A ⊗ s) (g : s' ⊗ s ⟶ s' ⊗ s)
    (h : s' ⊗ E ⟶ s' ⊗ E) :
    chain η ev (chain η ev f g) h = chain η ev f (chain η ev g h) := by
  let G := 𝟙 (s' ⊗ (s ⊗ (s' ⊗ E))) ⊗≫ g ▷ (s' ⊗ E) ⊗≫
    s' ◁ (s ◁ h ⊗≫ (ev ▷ E ≫ (λ_ E).hom))
  calc chain η ev (chain η ev f g) h
      = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ A ◁ ((λ_ s).inv ≫ η ▷ s) ▷ (s' ⊗ E) ⊗≫
          f ▷ (s' ⊗ s) ▷ (s' ⊗ E) ⊗≫ A ◁ s ◁ (g ▷ (s' ⊗ E)) ⊗≫
          A ◁ ((ev ▷ (s ⊗ (s' ⊗ E))) ≫ 𝟙_ C ◁ (s ◁ h ⊗≫ (ev ▷ E ≫ (λ_ E).hom))) ⊗≫
            𝟙 (A ⊗ E) := by
        simp only [chain, tensorHom_def]; monoidal
    _ = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ A ◁ ((λ_ s).inv ≫ η ▷ s) ▷ (s' ⊗ E) ⊗≫
          f ▷ (s' ⊗ s) ▷ (s' ⊗ E) ⊗≫ A ◁ s ◁ G ⊗≫
          A ◁ ev ▷ E ⊗≫ 𝟙 (A ⊗ E) := by
        simp only [G]; rw [← whisker_exchange ev]; monoidal
    _ = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫
          A ◁ (η ▷ (s ⊗ (s' ⊗ E))) ⊗≫
          (f ▷ (s' ⊗ (s ⊗ (s' ⊗ E))) ≫ (A ⊗ s) ◁ G) ⊗≫
          A ◁ ev ▷ E ⊗≫ 𝟙 (A ⊗ E) := by monoidal
    _ = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫
          A ◁ (η ▷ (s ⊗ (s' ⊗ E))) ⊗≫
          ((A ⊗ s) ◁ G ≫ f ▷ (s' ⊗ E)) ⊗≫
          A ◁ ev ▷ E ⊗≫ 𝟙 (A ⊗ E) := by
        rw [whisker_exchange f]
    _ = A ◁ ((λ_ E).inv ≫
            (𝟙_ C ◁ ((λ_ E).inv ≫ η ▷ E ≫ (α_ s s' E).hom) ≫ η ▷ (s ⊗ (s' ⊗ E)))) ⊗≫
          ((A ⊗ s) ◁ G ≫ f ▷ (s' ⊗ E)) ⊗≫
          A ◁ ev ▷ E ⊗≫ 𝟙 (A ⊗ E) := by monoidal
    _ = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫
          ((A ⊗ s) ◁ (s' ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ g ▷ (s' ⊗ E) ⊗≫
            s' ◁ (s ◁ h ⊗≫ (ev ▷ E ≫ (λ_ E).hom)) ⊗≫ 𝟙 (s' ⊗ E)) ≫ f ▷ (s' ⊗ E)) ⊗≫
          A ◁ ev ▷ E ⊗≫ 𝟙 (A ⊗ E) := by
        rw [whisker_exchange η]; simp only [G]; monoidal
    _ = _ := by
        rw [whisker_exchange f]; simp only [chain, tensorHom_def]; monoidal

omit [BraidedCategory C] in
/-- A chain with the clasp of the second object first. -/
theorem chain_eq_cup {B E : C} (f : B ⊗ s ⟶ B ⊗ s) (g : s' ⊗ E ⟶ s' ⊗ E) :
    chain η ev f g = B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ g) ⊗≫ f ▷ (s' ⊗ E) ⊗≫
      B ◁ (ev ▷ E ≫ (λ_ E).hom) := by
  calc chain η ev f g = B ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ ((B ⊗ s) ◁ g ≫ f ▷ (s' ⊗ E)) ⊗≫
        B ◁ (ev ▷ E ≫ (λ_ E).hom) := by rw [chain, tensorHom_def, whisker_exchange]
    _ = _ := by monoidal

end FiniteTypeFoundations.LinkedRings

end
