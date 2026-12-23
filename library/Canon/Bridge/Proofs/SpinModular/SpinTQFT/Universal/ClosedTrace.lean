import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Traces in symmetric monoidal categories

The trace of an endomorphism of an object with a dual is closed by the coevaluation, the braiding
and the evaluation.  It does not depend on the dual, is cyclic and multiplicative, and the trace
of the braiding after two endomorphisms is that of their composite.

## Main definitions

* `Canon.SpinTQFT.closedTrace X Y h`.
* `Canon.SpinTQFT.tensorPairing`: the dual of a tensor product.

## Main results

* `Canon.SpinTQFT.closedTrace_eq`, `closedTrace_comp_comm`, `closedTrace_tensorHom`,
  `closedTrace_braiding_tensorHom`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinTQFT

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- The comparison of two duals of one object. -/
theorem exists_dual_comparison (X Y Y' : 𝒞) [ExactPairing X Y] [ExactPairing X Y'] :
    ∃ u : Y ⟶ Y', η_ X Y ≫ X ◁ u = η_ X Y' ∧ u ▷ X ≫ ε_ X Y' = ε_ X Y := by
  refine ⟨(ρ_ Y).inv ≫ Y ◁ η_ X Y' ≫ (α_ Y X Y').inv ≫ ε_ X Y ▷ Y' ≫ (λ_ Y').hom, ?_, ?_⟩
  · calc
      _ = 𝟙 _ ⊗≫ (η_ X Y ▷ 𝟙_ 𝒞 ≫ (X ⊗ Y) ◁ η_ X Y') ⊗≫ X ◁ (ε_ X Y ▷ Y') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ 𝒞 ◁ η_ X Y' ⊗≫
            (η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y) ▷ Y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal
  · calc
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X Y' ▷ X) ⊗≫ (ε_ X Y ▷ (Y' ⊗ X) ≫ 𝟙_ 𝒞 ◁ ε_ X Y') ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X Y' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y') ⊗≫
            ε_ X Y ▷ 𝟙_ 𝒞 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

/-- A morphism has a transpose between the duals. -/
theorem exists_transpose {X X' Z Z' : 𝒞} [ExactPairing X X'] [ExactPairing Z Z'] (g : Z ⟶ X) :
    ∃ g' : X' ⟶ Z', η_ Z Z' ≫ g ▷ Z' = η_ X X' ≫ X ◁ g' ∧
      g' ▷ Z ≫ ε_ Z Z' = X' ◁ g ≫ ε_ X X' := by
  refine ⟨(ρ_ X').inv ≫ X' ◁ (η_ Z Z' ≫ g ▷ Z') ≫ (α_ X' X Z').inv ≫ ε_ X X' ▷ Z' ≫
    (λ_ Z').hom, ?_, ?_⟩
  · symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ X X' ▷ 𝟙_ 𝒞 ≫ (X ⊗ X') ◁ (η_ Z Z' ≫ g ▷ Z')) ⊗≫
            X ◁ (ε_ X X' ▷ Z') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ 𝒞 ◁ (η_ Z Z' ≫ g ▷ Z') ⊗≫
            (η_ X X' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X X') ▷ Z' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal
  · calc
      _ = 𝟙 _ ⊗≫ X' ◁ ((η_ Z Z' ≫ g ▷ Z') ▷ Z) ⊗≫
            (ε_ X X' ▷ (Z' ⊗ Z) ≫ 𝟙_ 𝒞 ◁ ε_ Z Z') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X' ◁ (η_ Z Z' ▷ Z) ⊗≫
            X' ◁ (g ▷ (Z' ⊗ Z) ≫ X ◁ ε_ Z Z') ⊗≫ ε_ X X' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ X' ◁ (η_ Z Z' ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ Z Z') ⊗≫
            X' ◁ (g ▷ 𝟙_ 𝒞) ⊗≫ ε_ X X' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

/-- The coevaluation of a tensor product. -/
abbrev pairCoevaluation (X X' Z Z' : 𝒞) [ExactPairing X X'] [ExactPairing Z Z'] :
    𝟙_ 𝒞 ⟶ (X ⊗ Z) ⊗ Z' ⊗ X' :=
  η_ X X' ⊗≫ X ◁ (η_ Z Z' ▷ X') ⊗≫ 𝟙 _

/-- The evaluation of a tensor product. -/
abbrev pairEvaluation (X X' Z Z' : 𝒞) [ExactPairing X X'] [ExactPairing Z Z'] :
    (Z' ⊗ X') ⊗ X ⊗ Z ⟶ 𝟙_ 𝒞 :=
  𝟙 _ ⊗≫ Z' ◁ (ε_ X X' ▷ Z) ⊗≫ ε_ Z Z'

/-- The dual of a tensor product is that of the factors in the other order. -/
@[reducible]
def tensorPairing (X X' Z Z' : 𝒞) [ExactPairing X X'] [ExactPairing Z Z'] :
    ExactPairing (X ⊗ Z) (Z' ⊗ X') where
  coevaluation' := pairCoevaluation X X' Z Z'
  evaluation' := pairEvaluation X X' Z Z'
  coevaluation_evaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ Z' ◁ (X' ◁ η_ X X') ⊗≫
            Z' ◁ ((X' ⊗ X) ◁ (η_ Z Z' ▷ X') ≫ ε_ X X' ▷ ((Z ⊗ Z') ⊗ X')) ⊗≫
            ε_ Z Z' ▷ (Z' ⊗ X') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Z' ◁ (X' ◁ η_ X X' ≫ (α_ _ _ _).inv ≫ ε_ X X' ▷ X') ⊗≫
            (Z' ◁ η_ Z Z' ≫ (α_ _ _ _).inv ≫ ε_ Z Z' ▷ Z') ▷ X' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation, ExactPairing.coevaluation_evaluation]
        monoidal
  evaluation_coevaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ η_ X X' ▷ X ▷ Z ⊗≫
            X ◁ ((η_ Z Z' ▷ (X' ⊗ X) ≫ (Z ⊗ Z') ◁ ε_ X X') ▷ Z) ⊗≫
            (X ⊗ Z) ◁ ε_ Z Z' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X X') ▷ Z ⊗≫
            X ◁ (η_ Z Z' ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ Z Z') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation, ExactPairing.evaluation_coevaluation]
        monoidal

variable [SymmetricCategory 𝒞]

/-- The closed morphism of an endomorphism of an object with a dual. -/
def closedTrace (X Y : 𝒞) [ExactPairing X Y] (h : X ⟶ X) : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 :=
  η_ X Y ≫ h ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y

/-- The trace does not depend on the dual. -/
theorem closedTrace_eq (X Y Y' : 𝒞) [ExactPairing X Y] [ExactPairing X Y'] (h : X ⟶ X) :
    closedTrace X Y h = closedTrace X Y' h := by
  obtain ⟨u, hη, hε⟩ := exists_dual_comparison X Y Y'
  rw [closedTrace, closedTrace, ← hε, ← hη, Category.assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

/-- The trace is cyclic. -/
theorem closedTrace_comp_comm {X X' Z Z' : 𝒞} [ExactPairing X X'] [ExactPairing Z Z']
    (f : X ⟶ Z) (g : Z ⟶ X) : closedTrace X X' (f ≫ g) = closedTrace Z Z' (g ≫ f) := by
  obtain ⟨g', hη, hε⟩ := exists_transpose (X' := X') (Z' := Z') g
  rw [closedTrace, closedTrace, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, reassoc_of% hη, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, hε,
    BraidedCategory.braiding_naturality_left_assoc]

/-- Closing the braided pair of a tensor product closes the inner pair and then the outer one. -/
theorem braiding_pairEvaluation (X X' Z Z' : 𝒞) [ExactPairing X X'] [ExactPairing Z Z'] :
    (β_ (X ⊗ Z) (Z' ⊗ X')).hom ≫ pairEvaluation X X' Z Z' =
      𝟙 _ ⊗≫ X ◁ (((β_ Z Z').hom ≫ ε_ Z Z') ▷ X') ⊗≫ (β_ X X').hom ≫ ε_ X X' := by
  have h₁ : X ◁ (β_ Z X').hom ⊗≫ ((β_ X X').hom ≫ ε_ X X') ▷ Z =
      𝟙 _ ⊗≫ (β_ X Z).hom ▷ X' ⊗≫ Z ◁ ((β_ X X').hom ≫ ε_ X X') ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (β_ X Z).hom ▷ X' ⊗≫
            ((β_ Z (X ⊗ X')).hom ≫ ((β_ X X').hom ≫ ε_ X X') ▷ Z) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        calc
          _ = 𝟙 _ ⊗≫ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ X' ⊗≫ X ◁ (β_ Z X').hom ⊗≫
                ((β_ X X').hom ≫ ε_ X X') ▷ Z ⊗≫ 𝟙 _ := by
            rw [SymmetricCategory.symmetry]
            monoidal
          _ = _ := by monoidal
      _ = _ := by
        rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
  have h₂ : (β_ X (Z' ⊗ Z)).hom ≫ ε_ Z Z' ▷ X = X ◁ ε_ Z Z' ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Z Z').hom ▷ X') ⊗≫
          ((X ⊗ Z') ◁ (β_ Z X').hom ≫ (β_ X Z').hom ▷ (X' ⊗ Z)) ⊗≫
          Z' ◁ (((β_ X X').hom ≫ ε_ X X') ▷ Z) ⊗≫ ε_ Z Z' ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_right_hom, pairEvaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Z Z').hom ▷ X') ⊗≫ (β_ X Z').hom ▷ (Z ⊗ X') ⊗≫
          Z' ◁ (X ◁ (β_ Z X').hom ⊗≫ ((β_ X X').hom ≫ ε_ X X') ▷ Z) ⊗≫ ε_ Z Z' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Z Z').hom ▷ X') ⊗≫ (β_ X (Z' ⊗ Z)).hom ▷ X' ⊗≫
          ((Z' ⊗ Z) ◁ ((β_ X X').hom ≫ ε_ X X') ≫ ε_ Z Z' ▷ 𝟙_ 𝒞) ⊗≫ 𝟙 _ := by
      rw [h₁, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Z Z').hom ▷ X') ⊗≫
          ((β_ X (Z' ⊗ Z)).hom ≫ ε_ Z Z' ▷ X) ▷ X' ⊗≫ ((β_ X X').hom ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [h₂]
      monoidal

/-- An endomorphism of the unit passes an object. -/
theorem whiskerLeft_scalar (X : 𝒞) (t : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) :
    X ◁ t = (ρ_ X).hom ≫ (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := BraidedCategory.braiding_naturality_right X t
  rw [braiding_tensorUnit_right] at h
  simp only [Category.assoc] at h
  rw [← reassoc_of% h]
  simp

/-- The trace of a tensor product is the product of the traces. -/
theorem closedTrace_tensorHom {X X' Z Z' : 𝒞} [ExactPairing X X'] [ExactPairing Z Z']
    (f : X ⟶ X) (g : Z ⟶ Z) :
    @closedTrace _ _ _ _ (X ⊗ Z) (Z' ⊗ X') (tensorPairing X X' Z Z') (f ⊗ₘ g) =
      closedTrace X X' f ≫ closedTrace Z Z' g := by
  change pairCoevaluation X X' Z Z' ≫ (f ⊗ₘ g) ▷ (Z' ⊗ X') ≫
    (β_ (X ⊗ Z) (Z' ⊗ X')).hom ≫ pairEvaluation X X' Z Z' = _
  rw [braiding_pairEvaluation, tensorHom_def]
  calc
    _ = η_ X X' ⊗≫ (X ◁ (η_ Z Z' ▷ X') ≫ f ▷ ((Z ⊗ Z') ⊗ X')) ⊗≫
          X ◁ ((g ▷ Z' ≫ (β_ Z Z').hom ≫ ε_ Z Z') ▷ X') ⊗≫ (β_ X X').hom ≫ ε_ X X' := by monoidal
    _ = η_ X X' ⊗≫ f ▷ X' ⊗≫ (X ◁ closedTrace Z Z' g) ▷ X' ⊗≫
          (β_ X X').hom ≫ ε_ X X' := by
      rw [whisker_exchange, closedTrace]
      monoidal
    _ = closedTrace X X' f ⊗≫ closedTrace Z Z' g := by
      rw [whiskerLeft_scalar]
      calc
        _ = η_ X X' ⊗≫ f ▷ X' ⊗≫ (closedTrace Z Z' g ▷ (X ⊗ X') ≫
              𝟙_ 𝒞 ◁ ((β_ X X').hom ≫ ε_ X X')) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [← whisker_exchange, closedTrace, closedTrace]
          monoidal
    _ = _ := by monoidal

/-- A loop of the braiding after two endomorphisms is their composite. -/
theorem partialTrace_braiding {X X' : 𝒞} [ExactPairing X X'] (f g : X ⟶ X) :
    (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ ((β_ X X).hom ≫ (f ⊗ₘ g)) ▷ X' ≫
      (α_ X X X').hom ≫ X ◁ ((β_ X X').hom ≫ ε_ X X') ≫ (ρ_ X).hom = g ≫ f := by
  have h₁ : (β_ X X).hom ▷ X' =
      (α_ X X X').hom ≫ (β_ X (X ⊗ X')).hom ≫ (α_ X X' X).hom ≫
        X ◁ (β_ X' X).hom ≫ (α_ X X X').inv := by
    rw [BraidedCategory.hexagon_forward_assoc]
    simp [← whiskerLeft_comp_assoc]
  calc
    _ = (ρ_ X).inv ≫ (X ◁ η_ X X' ≫ (β_ X (X ⊗ X')).hom) ≫ (α_ X X' X).hom ≫
          X ◁ (β_ X' X).hom ⊗≫ f ▷ (X ⊗ X') ⊗≫
            X ◁ (g ▷ X' ≫ (β_ X X').hom ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [tensorHom_def, comp_whiskerRight, h₁]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X ⊗≫
          (X ◁ (β_ X' X).hom ≫ f ▷ (X ⊗ X')) ≫
            X ◁ ((β_ X X').hom ≫ X' ◁ g ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
        ← BraidedCategory.braiding_naturality_left_assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X ⊗≫ f ▷ (X' ⊗ X) ≫
          (X ◁ ((β_ X' X).hom ≫ (β_ X X').hom) ≫ (X ◁ X' ◁ g)) ≫ X ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X ≫ (X ⊗ X') ◁ g) ⊗≫
          (f ▷ (X' ⊗ X) ≫ X ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, ← whisker_exchange_assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ X X' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X X') ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

/-- The trace of the braiding after two endomorphisms is that of their composite. -/
theorem closedTrace_braiding_tensorHom {X X' : 𝒞} [ExactPairing X X'] (f g : X ⟶ X) :
    @closedTrace _ _ _ _ (X ⊗ X) (X' ⊗ X') (tensorPairing X X' X X')
      ((β_ X X).hom ≫ (f ⊗ₘ g)) = closedTrace X X' (g ≫ f) := by
  change pairCoevaluation X X' X X' ≫ ((β_ X X).hom ≫ (f ⊗ₘ g)) ▷ (X' ⊗ X') ≫
    (β_ (X ⊗ X) (X' ⊗ X')).hom ≫ pairEvaluation X X' X X' = _
  rw [braiding_pairEvaluation, closedTrace, ← partialTrace_braiding (X' := X') f g]
  monoidal

end Canon.SpinTQFT

end
