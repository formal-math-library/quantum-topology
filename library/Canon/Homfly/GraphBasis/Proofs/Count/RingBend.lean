/-
A linked pair of loops read as a double braiding.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.PairingExpression
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# A loop through a loop, bent

Bending the upper loop straight turns the link of two loops into the double braiding of the strand
with one side of the lower loop, closed by the evaluation.

## Main definitions

* `SkeinStructure.GraphBasis.encircledEval l W`: the double braiding closed by the evaluation.

## Main results

* `SkeinStructure.GraphBasis.ringMap_bend`: the bent link is this map.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- A strand `W` twice braided with `l`, next to the dual of `l`, and the evaluation of `l`. -/
def encircledEval (l W : C) : ((lᘁ : C) ⊗ l) ⊗ W ⟶ W :=
  (α_ lᘁ l W).hom ≫ lᘁ ◁ ((β_ l W).hom ≫ (β_ W l).hom) ≫ (α_ lᘁ l W).inv ≫ ε_ l lᘁ ▷ W ≫
    (λ_ W).hom

omit [RightRigidCategory C] in
/-- The link of a loop with another, bent, for any duals of the two strands. -/
private theorem link_bend (l l' W W' : C) [ExactPairing l l'] [ExactPairing W W'] :
    (l' ◁ ((λ_ l).inv ≫ η_ W W' ▷ l ≫ (α_ W W' l).hom) ≫ (α_ l' W (W' ⊗ l)).inv ≫
        ((β_ W l').inv ⊗ₘ (β_ l W').inv) ≫ (α_ W l' (l ⊗ W')).hom ≫
        W ◁ ((α_ l' l W').inv ≫ ε_ l l' ▷ W' ≫ (λ_ W').hom)) ▷ W ≫
        (α_ W W' W).hom ≫ W ◁ ε_ W W' ≫ (ρ_ W).hom =
      (α_ l' l W).hom ≫ l' ◁ ((β_ l W).hom ≫ (β_ W l).hom) ≫ (α_ l' l W).inv ≫ ε_ l l' ▷ W ≫
        (λ_ W).hom := by
  -- the upper evaluation passes through the lower crossings
  have h1 : (β_ l W').inv ▷ W ≫ (α_ l W' W).hom ≫ l ◁ ε_ W W' ≫ (ρ_ l).hom =
      (α_ W' l W).hom ≫ W' ◁ (β_ l W).hom ≫ (α_ W' W l).inv ≫ ε_ W W' ▷ l ≫ (λ_ l).hom := by
    have h := BraidedCategory.braiding_naturality_right l (ε_ W W')
    rw [BraidedCategory.braiding_tensor_right_hom] at h
    rw [← cancel_epi ((β_ l W').hom ▷ W), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
    simp only [Category.assoc, braiding_tensorUnit_right] at h
    rw [← cancel_epi (α_ l W' W).inv]
    simp only [Iso.inv_hom_id_assoc]
    have h' := congrArg (fun f => f ≫ (λ_ l).hom) h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'
  have h2 : (β_ W l').inv ▷ l ≫ (α_ W l' l).hom ≫ W ◁ ε_ l l' ≫ (ρ_ W).hom =
      (α_ l' W l).hom ≫ l' ◁ (β_ W l).hom ≫ (α_ l' l W).inv ≫ ε_ l l' ▷ W ≫ (λ_ W).hom := by
    have h := BraidedCategory.braiding_naturality_right W (ε_ l l')
    rw [BraidedCategory.braiding_tensor_right_hom] at h
    rw [← cancel_epi ((β_ W l').hom ▷ l), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
    simp only [Category.assoc, braiding_tensorUnit_right] at h
    rw [← cancel_epi (α_ W l' l).inv]
    simp only [Iso.inv_hom_id_assoc]
    have h' := congrArg (fun f => f ≫ (λ_ W).hom) h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'
  calc _
      = 𝟙 _ ⊗≫ l' ◁ η_ W W' ▷ (l ⊗ W) ⊗≫
          (β_ W l').inv ▷ ((W' ⊗ l) ⊗ W) ⊗≫
          W ◁ l' ◁ ((β_ l W').inv ▷ W) ⊗≫ (W ◁ ε_ l l' ▷ (W' ⊗ W) ≫ W ◁ 𝟙_ C ◁ ε_ W W') ⊗≫
          𝟙 W := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ l' ◁ η_ W W' ▷ (l ⊗ W) ⊗≫
          ((β_ W l').inv ▷ ((W' ⊗ l) ⊗ W) ≫
            (W ⊗ l') ◁ ((β_ l W').inv ▷ W ≫ (α_ l W' W).hom ≫ l ◁ ε_ W W' ≫ (ρ_ l).hom)) ⊗≫
          W ◁ ε_ l l' ⊗≫ 𝟙 W := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ l' ◁ η_ W W' ▷ (l ⊗ W) ⊗≫
          ((l' ⊗ W) ◁ ((α_ W' l W).hom ≫ W' ◁ (β_ l W).hom ≫ (α_ W' W l).inv ≫
              ε_ W W' ▷ l ≫ (λ_ l).hom) ≫
            (β_ W l').inv ▷ l) ⊗≫ W ◁ ε_ l l' ⊗≫ 𝟙 W := by
        rw [h1, ← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (l' ◁ η_ W W' ▷ (l ⊗ W) ≫ l' ◁ (W ⊗ W') ◁ (β_ l W).hom) ⊗≫
          l' ◁ W ◁ ε_ W W' ▷ l ⊗≫
          ((β_ W l').inv ▷ l ≫ (α_ W l' l).hom ≫ W ◁ ε_ l l' ≫ (ρ_ W).hom) := by
        monoidal
    _ = 𝟙 _ ⊗≫ l' ◁ (β_ l W).hom ⊗≫
          l' ◁ (η_ W W' ▷ W ⊗≫ W ◁ ε_ W W') ▷ l ⊗≫
          ((β_ W l').inv ▷ l ≫ (α_ W l' l).hom ≫ W ◁ ε_ l l' ≫ (ρ_ W).hom) := by
        rw [← MonoidalCategory.whiskerLeft_comp l', ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ l' ◁ (β_ l W).hom ⊗≫
          ((β_ W l').inv ▷ l ≫ (α_ W l' l).hom ≫ W ◁ ε_ l l' ≫ (ρ_ W).hom) := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal
    _ = _ := by
        rw [h2]
        monoidal

/-- The bent link is a double braiding closed by the evaluation. -/
theorem ringMap_bend (l W : C) :
    ringMap l W ▷ W ≫ (α_ W Wᘁ W).hom ≫ W ◁ ε_ W Wᘁ ≫ (ρ_ W).hom = encircledEval l W :=
  link_bend l lᘁ W Wᘁ

end SkeinStructure.GraphBasis
