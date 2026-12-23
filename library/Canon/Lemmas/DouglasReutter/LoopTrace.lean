import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing a strand in a braided monoidal category

For morphisms `η : 𝟙 ⟶ X ⊗ X'` and `ε : X ⊗ X' ⟶ 𝟙` in a monoidal category, a morphism
`h : A ⊗ X ⟶ B ⊗ X` has a trace `A ⟶ B`, obtained by closing the strand of `X` on the right.
In a braided category the trace of the braiding of `X` with itself is the curl of `X`.  The curl
commutes with morphisms along which `η` and `ε` slide, and the curl of a tensor product is the
product of the two curls and of the double braiding.

## Main definitions and results

* `DouglasReutter.LoopTrace.loopTrace η ε h`: the trace.
* `DouglasReutter.LoopTrace.curl η ε`: the trace of the braiding of `X` with itself.
* `DouglasReutter.LoopTrace.curl_naturality`: the curl commutes with a sliding morphism.
* `DouglasReutter.LoopTrace.curl_tensor`: the curl of a tensor product.
-/

namespace DouglasReutter.LoopTrace

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A A' B B' X X' Y Y' : C} (η : 𝟙_ C ⟶ X ⊗ X') (ε : X ⊗ X' ⟶ 𝟙_ C)
  (η' : 𝟙_ C ⟶ Y ⊗ Y') (ε' : Y ⊗ Y' ⟶ 𝟙_ C)

/-- The trace of `h : A ⊗ X ⟶ B ⊗ X` that closes the strand of `X` on the right with `η` and
`ε`. -/
def loopTrace (h : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η ≫ (α_ A X X').inv ≫ h ▷ X' ≫ (α_ B X X').hom ≫ B ◁ ε ≫ (ρ_ B).hom

/-- The trace is natural in the source. -/
theorem comp_loopTrace (a : A' ⟶ A) (h : A ⊗ X ⟶ B ⊗ X) :
    a ≫ loopTrace η ε h = loopTrace η ε (a ▷ X ≫ h) := by
  simp only [loopTrace]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]

/-- The trace is natural in the target. -/
theorem loopTrace_comp (h : A ⊗ X ⟶ B ⊗ X) (b : B ⟶ B') :
    loopTrace η ε h ≫ b = loopTrace η ε (h ≫ b ▷ X) := by
  simp only [loopTrace, Category.assoc]
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- The trace commutes with tensoring on the left. -/
theorem loopTrace_whiskerLeft (Z : C) (h : A ⊗ X ⟶ B ⊗ X) :
    loopTrace η ε ((α_ Z A X).hom ≫ Z ◁ h ≫ (α_ Z B X).inv) = Z ◁ loopTrace η ε h := by
  simp only [loopTrace]
  monoidal

/-- A second unit of a loop factors through the first one, when the strand of `X` can be
straightened against a second counit. -/
theorem unit_factor {Z : C} (ev' : X' ⊗ X ⟶ 𝟙_ C)
    (hz : η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ev' = (λ_ X).hom ≫ (ρ_ X).inv) (δ : 𝟙_ C ⟶ X ⊗ Z) :
    η ≫ X ◁ ((ρ_ X').inv ≫ X' ◁ δ ≫ (α_ X' X Z).inv ≫ ev' ▷ Z ≫ (λ_ Z).hom) = δ := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (X ⊗ X') ◁ δ) ⊗≫ X ◁ (ev' ▷ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = δ ⊗≫ (η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ev') ▷ Z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = δ := by
      rw [hz]
      monoidal

/-- If two endomorphisms of `X` and `X'` agree on a unit, then the endomorphism of `X` and every
endomorphism of `Z` that commutes with the comparison morphism agree on every other unit. -/
theorem unit_slide {Z : C} (ev' : X' ⊗ X ⟶ 𝟙_ C)
    (hz : η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ev' = (λ_ X).hom ≫ (ρ_ X).inv) (δ : 𝟙_ C ⟶ X ⊗ Z)
    (t : X ⟶ X) (t' : X' ⟶ X') (tZ : Z ⟶ Z) (h : η ≫ t ▷ X' = η ≫ X ◁ t')
    (hn : ∀ u : X' ⟶ Z, t' ≫ u = u ≫ tZ) :
    δ ≫ t ▷ Z = δ ≫ X ◁ tZ := by
  rw [← unit_factor η ev' hz δ]
  generalize (ρ_ X').inv ≫ X' ◁ δ ≫ (α_ X' X Z).inv ≫ ev' ▷ Z ≫ (λ_ Z).hom = u
  rw [Category.assoc, Category.assoc, whisker_exchange, reassoc_of% h, ← whiskerLeft_comp, hn,
    whiskerLeft_comp]

/-- When a morphism and an endomorphism of the dual object agree on the coevaluation, the dual
of the morphism is that endomorphism. -/
theorem rightAdjointMate_eq [HasRightDual X] (t : X ⟶ X) (t' : (Xᘁ : C) ⟶ (Xᘁ : C))
    (h : η_ X (Xᘁ : C) ≫ t ▷ (Xᘁ : C) = η_ X (Xᘁ : C) ≫ X ◁ t') :
    rightAdjointMate t = t' := by
  calc
    _ = (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ t ▷ (Xᘁ : C)) ≫
          (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom := by
      simp only [rightAdjointMate, whiskerLeft_comp, Category.assoc]
    _ = (ρ_ (Xᘁ : C)).inv ≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫
          ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ≫ (λ_ (Xᘁ : C)).hom ≫ t' := by
      rw [h]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation]
      monoidal

/-- A morphism slides around the loop from the source to the target. -/
theorem loopTrace_slide (a : X ⟶ Y) (a' : Y' ⟶ X')
    (hη : η' ≫ Y ◁ a' = η ≫ a ▷ X') (hε : a ▷ Y' ≫ ε' = X ◁ a' ≫ ε) (h : A ⊗ Y ⟶ B ⊗ X) :
    loopTrace η ε (A ◁ a ≫ h) = loopTrace η' ε' (h ≫ B ◁ a) := by
  simp only [loopTrace]
  calc
    _ = (ρ_ A).inv ≫ A ◁ (η ≫ a ▷ X') ≫ (α_ A Y X').inv ≫ h ▷ X' ≫ (α_ B X X').hom ≫
          B ◁ ε ≫ (ρ_ B).hom := by
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        associator_inv_naturality_middle_assoc]
    _ = (ρ_ A).inv ≫ A ◁ η' ≫ (α_ A Y Y').inv ≫ h ▷ Y' ≫ (α_ B X Y').hom ≫
          B ◁ (X ◁ a' ≫ ε) ≫ (ρ_ B).hom := by
      rw [← hη]
      simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc, associator_naturality_right_assoc]
    _ = _ := by
      rw [← hε]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        associator_naturality_middle_assoc]

/-- The unit of the pair of a tensor product: `η` with `η'` inserted in the middle. -/
def tensorUnitPair : 𝟙_ C ⟶ (X ⊗ Y) ⊗ (Y' ⊗ X') :=
  η ≫ X ◁ ((λ_ X').inv ≫ η' ▷ X' ≫ (α_ Y Y' X').hom) ≫ (α_ X Y (Y' ⊗ X')).inv

/-- The counit of the pair of a tensor product: `ε'` followed by `ε`. -/
def tensorCounitPair : (X ⊗ Y) ⊗ (Y' ⊗ X') ⟶ 𝟙_ C :=
  (α_ X Y (Y' ⊗ X')).hom ≫ X ◁ ((α_ Y Y' X').inv ≫ ε' ▷ X' ≫ (λ_ X').hom) ≫ ε

/-- Closing the strands of a tensor product closes the right strand and then the left one. -/
theorem loopTrace_tensor (h : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    loopTrace (tensorUnitPair η η') (tensorCounitPair ε ε') h =
      loopTrace η ε (loopTrace η' ε' ((α_ A X Y).hom ≫ h ≫ (α_ B X Y).inv)) := by
  simp only [loopTrace, tensorUnitPair, tensorCounitPair]
  monoidal

variable [BraidedCategory C]

/-- The curl of `X`: the trace of the braiding of `X` with itself. -/
def curl : X ⟶ X :=
  loopTrace η ε (β_ X X).hom

/-- The curl does not change along an equality of the closing objects. -/
theorem curl_congr {Z : C} (e : X' = Z) (δ : 𝟙_ C ⟶ X ⊗ Z) (δ' : X ⊗ Z ⟶ 𝟙_ C)
    (hη : η ≫ X ◁ eqToHom e = δ) (hε : ε = X ◁ eqToHom e ≫ δ') : curl η ε = curl δ δ' := by
  subst e
  rw [eqToHom_refl, whiskerLeft_id, Category.comp_id] at hη
  rw [eqToHom_refl, whiskerLeft_id, Category.id_comp] at hε
  rw [hη, hε]

/-- The curl commutes with a morphism along which the loop slides. -/
theorem curl_naturality (a : X ⟶ Y) (a' : Y' ⟶ X')
    (hη : η' ≫ Y ◁ a' = η ≫ a ▷ X') (hε : a ▷ Y' ≫ ε' = X ◁ a' ≫ ε) :
    curl η ε ≫ a = a ≫ curl η' ε' := by
  rw [curl, curl, loopTrace_comp, comp_loopTrace, ← BraidedCategory.braiding_naturality_right,
    loopTrace_slide η ε η' ε' a a' hη hε, ← BraidedCategory.braiding_naturality_left]

/-- The self-braiding of a tensor product as the composite of the four crossings of its
factors. -/
theorem loopTrace_braiding_tensor :
    (α_ (X ⊗ Y) X Y).hom ≫ (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ (α_ (X ⊗ Y) X Y).inv =
      (α_ X Y X).hom ▷ Y ≫ (X ◁ (β_ Y X).hom) ▷ Y ≫ (α_ X X Y).inv ▷ Y ≫
        (α_ (X ⊗ X) Y Y).hom ≫ (X ⊗ X) ◁ (β_ Y Y).hom ≫ (α_ (X ⊗ X) Y Y).inv ≫
        ((β_ X X).hom ▷ Y) ▷ Y ≫ (α_ X X Y).hom ▷ Y ≫ (X ◁ (β_ X Y).hom) ▷ Y ≫
        (α_ X Y X).inv ▷ Y := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The curl of a tensor product is the double braiding followed by the product of the curls. -/
theorem curl_tensor :
    curl (tensorUnitPair η η') (tensorCounitPair ε ε') =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (curl η ε ⊗ₘ curl η' ε') := by
  have hl := loopTrace_whiskerLeft η' ε' (X ⊗ X) (β_ Y Y).hom
  -- the strand of the second factor closes to its curl
  have h₁ : loopTrace η' ε' ((α_ (X ⊗ Y) X Y).hom ≫ (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫
        (α_ (X ⊗ Y) X Y).inv) =
      ((α_ X Y X).hom ≫ X ◁ (β_ Y X).hom ≫ (α_ X X Y).inv) ≫ (X ⊗ X) ◁ curl η' ε' ≫
        (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv := by
    rw [loopTrace_braiding_tensor, curl, ← hl, loopTrace_comp, comp_loopTrace]
    simp only [comp_whiskerRight, Category.assoc]
  -- the braid relation carries the crossing of the strands of `X` to the left
  have h₂ : ((α_ X Y X).hom ≫ X ◁ (β_ Y X).hom ≫ (α_ X X Y).inv) ≫ (X ⊗ X) ◁ curl η' ε' ≫
        (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv =
      ((X ◁ curl η' ε') ≫ (β_ X Y).hom) ▷ X ≫
        ((α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv) ≫ (β_ Y X).hom ▷ X := by
    calc
      _ = (X ◁ curl η' ε') ▷ X ⊗≫
            ((X ◁ (β_ Y X).hom) ⊗≫ (β_ X X).hom ▷ Y ⊗≫ X ◁ (β_ X Y).hom) ⊗≫ 𝟙 _ := by
        have hn : (X ⊗ X) ◁ curl η' ε' =
            (α_ X X Y).hom ≫ X ◁ (X ◁ curl η' ε') ≫ (α_ X X Y).inv := by monoidal
        have hb : X ◁ (β_ Y X).hom ≫ X ◁ (X ◁ curl η' ε') =
            X ◁ (curl η' ε' ▷ X) ≫ X ◁ (β_ Y X).hom := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp,
            BraidedCategory.braiding_naturality_left]
        rw [hn]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [reassoc_of% hb]
        monoidal
      _ = (X ◁ curl η' ε') ▷ X ⊗≫
            ((β_ X Y).hom ▷ X ⊗≫ Y ◁ (β_ X X).hom ⊗≫ (β_ Y X).hom ▷ X) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.yang_baxter' X Y X]
        monoidal
      _ = _ := by
        monoidal
  rw [curl, loopTrace_tensor, h₁, h₂, ← comp_loopTrace, ← loopTrace_comp,
    loopTrace_whiskerLeft, tensorHom_def]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, curl, curl, ← whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_naturality_right_assoc]


end DouglasReutter.LoopTrace
