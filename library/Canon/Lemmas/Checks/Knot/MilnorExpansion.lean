import Canon.Knot.MilnorMu
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# The Magnus expansion of a word in Milnor's numbers

The numbers `μ(i₁ ⋯ i_p j)` of a family of words are the coefficients of the whole Magnus expansion
of the word `w j`, which is `1 + ∑ μ(i₁ ⋯ i_p j) X_{i₁} ⋯ X_{i_p}`. So they determine the words.

## Main results

* `Checks.MilnorExpansion.magnus_eq_one_add`
* `Checks.MilnorExpansion.eq_iff_milnorMu_eq`
-/

open FreeAlgebra

noncomputable section

namespace Checks.MilnorExpansion

variable {ι : Type*} [Fintype ι]

/-- The Magnus expansion of the word `w j` is `1 + ∑ μ(i₁ ⋯ i_p j) X_{i₁} ⋯ X_{i_p}`. -/
theorem magnus_eq_one_add (w : ι → FreeGroup ι) (j : ι) :
    (FreeGroup.magnus ℤ ι (w j) : GradedCompletion (gradedPart ℤ ι)) =
      1 + ofWordCoeff ℤ fun v => Knot.milnorMu w (FreeMonoid.toList v ++ [j]) := by
  classical
  refine ext_wordCoeffL fun v => ?_
  rw [map_add, wordCoeffL_ofWordCoeff, wordCoeffL_one]
  split_ifs with h
  · subst h
    have h1 := FreeGroup.component_zero_magnusAlg ℤ ι (MonoidAlgebra.single (w j) 1)
    rw [FreeGroup.magnusAlg_single, map_smul, one_smul, GroupAlgebra.aug_single, map_one] at h1
    have h2 : Knot.milnorMu w (FreeMonoid.toList 1 ++ [j]) = 0 := by simp [Knot.milnorMu]
    rw [h2, add_zero, wordCoeffL_apply, FreeMonoid.length_one, h1]
    exact repr_one_nil ℤ
  · have h2 : 2 ≤ (FreeMonoid.toList v ++ [j]).length := by
      have := List.length_pos_iff.2 (fun h' => h (FreeMonoid.toList.injective h'))
      simp only [List.length_append, List.length_singleton]
      omega
    rw [zero_add, Knot.milnorMu, dif_pos h2, wordCoeffL_eq_wordCoeff, wordCoeff]
    simp

/-- Milnor's numbers determine the family of words. -/
theorem eq_iff_milnorMu_eq (w w' : ι → FreeGroup ι) :
    w = w' ↔ ∀ I, Knot.milnorMu w I = Knot.milnorMu w' I := by
  refine ⟨fun h I => h ▸ rfl, fun h => funext fun j => FreeGroup.magnus_injective ℤ ι ?_⟩
  exact Units.ext ((magnus_eq_one_add w j).trans
    ((congrArg _ (congrArg _ (funext fun v => h _))).trans (magnus_eq_one_add w' j).symm))

end Checks.MilnorExpansion

end
