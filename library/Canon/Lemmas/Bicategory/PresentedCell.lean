/-
Linear combinations and powers of classes of diagrams in a presented 2-category.
-/
import Canon.Bicategory.Presented
import Mathlib.CategoryTheory.Endomorphism

/-!
# Linear combinations and powers of classes of diagrams

In a 2-category given by generators and relations, `PresentedBicategory.cell f g m hm` is the
2-morphism from `f` to `g` given by a span `m` of diagrams between the words of `f` and `g`.

* `PresentedBicategory.sum_smul_cell`: a linear combination of classes is the class of the
  linear combination.
* `PresentedBicategory.cell_pow`: a power of a class in the ring of endomorphisms of a
  1-morphism is the class of the power.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {a b : PresentedBicategory k act reg dom cod R}

/-- A linear combination of classes is the class of the linear combination. -/
theorem sum_smul_cell {ι : Type*} (s : Finset ι) (c : ι → k) {f g : a ⟶ b}
    (p : ι → PreCell k L G) (hp : ∀ i, p i ∈ cells k act reg dom cod a.as f.1 g.1) :
    ∑ i ∈ s, c i • cell f g (p i) (hp i) =
      cell f g (∑ i ∈ s, c i • p i)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← cell_smul, ← cell_add]
    refine cell_congr ?_
    exact (Finset.sum_insert (f := fun i => c i • p i) hi).symm

/-- A power of the class of a span of diagrams from a word to itself, in the ring of
endomorphisms of the 1-morphism, is the class of the power. -/
theorem cell_pow {f : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) (n : ℕ) :
    End.of (cell f f m hm) ^ n = cell f f (m ^ n) (pow_mem_cells hm n) := by
  induction n with
  | zero => exact cell_congr (pow_zero m).symm
  | succ n ih =>
    rw [pow_succ, End.mul_def, ih]
    erw [cell_comp_cell]
    exact cell_congr (pow_succ' m n).symm

end PresentedBicategory
