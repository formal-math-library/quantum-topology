/-
A matrix and its pivot have a common realisation.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BlowDown.Standard
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PivotWords
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass

/-!
# The realisation of a pivot

Route: the pivot is blowing down a circle twisted once round one strand of each component linked
with it; the words of the two tangles differ by this twisted circle, so they present one class.

## Main results

* `FiniteTypeFoundations.exists_common_realisation`.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- **A matrix and its pivot have a common realisation.** -/
theorem exists_common_realisation
    (Q : Matrix (ArcIndex g f ⊕ Fin (k + 1)) (ArcIndex g f ⊕ Fin (k + 1)) ℤ) (j : Fin (k + 1))
    (hQ : Q.IsSymm) (hj : IsUnit (Q (.inr j) (.inr j)))
    (hrow : ∀ x, (Q x (.inr j)).natAbs ≤ 1) :
    ∃ x : CobordismClass g f,
      (∃ S : FramedTangleB (g + f) (k + 1), HasWrithe S Q ∧ IsPresentedClass S x) ∧
        ∃ S' : FramedTangleB (g + f) k, HasWrithe S' (pivotElim Q j) ∧ IsPresentedClass S' x := by
  have hε := Int.isUnit_iff.1 hj
  obtain ⟨v, u, w, p, L, U, S, S', hS, hS', hcl, hcl'⟩ :=
    exists_hasWrithe_twistedCircle hQ j hε rfl hrow
  obtain ⟨T, x, hT, hx, hiso⟩ := hS.exists_isPresentedClass
  obtain ⟨T', y, hT', hy, hiso'⟩ := hS'.exists_isPresentedClass
  obtain rfl : x = y := BlowDown.isPresentedClass_eq_of_twistedCircle hε L U hx hy
    (hcl.of_freeEndIsotopic hiso) (hcl'.of_freeEndIsotopic hiso')
  exact ⟨x, ⟨T, hT, hx⟩, T', hT', hy⟩

end FiniteTypeFoundations

end
