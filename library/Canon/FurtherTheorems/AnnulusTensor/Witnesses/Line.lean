/-
Loops on the braided line.
-/
import Canon.Lemmas.TensorCat.BraidLineAction

/-!
# Loops on the braided line

The braided line acts on itself from the left.  Automorphisms of the values of this action are given
by their labels, and so are the two laws of a disc that is carried round an annulus.

* `Supplements.AnnulusTensor.id_tensor_iff_lab`, `Supplements.AnnulusTensor.tensor_iff_lab`:
  the laws in terms of the labels.
* `Supplements.AnnulusTensor.natural_braidLine`: automorphisms are natural.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.BraidLine

namespace Supplements.AnnulusTensor

variable {ν : ∀ a m : BraidLine, a ⊙ₗ m ≅ a ⊙ₗ m}

/-- The law of a disc beside another one, in terms of the labels. -/
theorem id_tensor_iff_lab (a b m : BraidLine) : a ⊴ₗ (ν b m).hom =
    (αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom ≫ (ν b (a ⊙ₗ m)).hom ≫
      (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom ↔
    lab (ν b (a ⊙ₗ m)).hom = lab (ν b m).hom + 2 * a.val * b.val := by
  have hv (a b : BraidLine) : (a ⊙ₗ b).val = a.val + b.val := rfl
  have h : lab ((αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom ≫ (ν b (a ⊙ₗ m)).hom ≫
      (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom) =
        0 + (-(b.val * a.val) + (0 + (lab (ν b (a ⊙ₗ m)).hom + (0 + (-(a.val * b.val) + 0))))) := by
    iterate 6 rw [lab_comp_of_eq _ _ (by simp only [hv, tensorObj_val, add_comm, add_left_comm])]
    rfl
  have h' : lab (a ⊴ₗ (ν b m).hom) = lab (ν b m).hom := rfl
  refine ⟨fun e => ?_, fun e => hom_ext ?_⟩
  · linarith [h'.symm.trans ((congrArg lab e).trans h)]
  · rw [h, h', e]
    ring

/-- The law of two discs, in terms of the labels. -/
theorem tensor_iff_lab (a b m : BraidLine) : (ν (a ⊗ b) m).hom =
    (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (ν b m).hom ≫
      (ν a (b ⊙ₗ m)).hom ≫ (αₗ a b m).inv ↔
    lab (ν (a ⊗ b) m).hom = 2 * a.val * b.val + lab (ν b m).hom + lab (ν a (b ⊙ₗ m)).hom := by
  have hv (a b : BraidLine) : (a ⊙ₗ b).val = a.val + b.val := rfl
  have h : lab ((β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (ν b m).hom ≫
      (ν a (b ⊙ₗ m)).hom ≫ (αₗ a b m).inv) =
        a.val * b.val + (b.val * a.val + (0 + (lab (ν b m).hom +
          (lab (ν a (b ⊙ₗ m)).hom + 0)))) := by
    iterate 5 rw [lab_comp_of_eq _ _ (by simp only [hv, tensorObj_val, add_comm, add_left_comm])]
    rfl
  refine ⟨fun e => ?_, fun e => hom_ext ?_⟩
  · rw [e, h]
    ring
  · rw [h, e]
    ring

/-- Automorphisms of the values of the action of the braided line on itself are natural. -/
theorem natural_braidLine {a b m n : BraidLine} (f : a ⟶ b) (g : m ⟶ n) :
    (f ⊙ₗₘ g) ≫ (ν b n).hom = (ν a m).hom ≫ (f ⊙ₗₘ g) := by
  have hv (a b : BraidLine) : (a ⊙ₗ b).val = a.val + b.val := rfl
  refine hom_ext ?_
  rw [lab_comp, lab_comp]
  split_ifs with e
  · rw [hv, hv] at e
    obtain rfl : a = b := BraidLine.ext (by linarith [lab_le f, lab_le g])
    obtain rfl : m = n := BraidLine.ext (by linarith)
    exact add_comm _ _
  · rfl

end Supplements.AnnulusTensor
