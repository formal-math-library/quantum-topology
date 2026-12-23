import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.InfinityCat.Proofs.BarCells

/-!
# The two halves of a circle made from a double

The circle made from the double of `[n]` has the cells `0, …, n` of its first half and the cells
`n + 1, …, 2 n + 1` of its second half.  The cells that the folding does not put at an end come from
the same half.

## Main results

* `InfinityCat.DeltaN.half`, `InfinityCat.DeltaN.half_cutIndex`: the halves.
* `InfinityCat.DeltaN.foldCell_eq_zero_iff`, `InfinityCat.DeltaN.foldCell_eq_last_iff`,
  `InfinityCat.DeltaN.foldCell_eq_iff`: the cells that are put together.
-/

universe u

open CategoryTheory SSet Simplicial Opposite FurtherTheory HigherCat SimplexCategory.Circle

namespace InfinityCat.DeltaN

/-- The cell is in the first half of the circle. -/
def half (n : ℕ) (c : Fin (2 * n + 1 + 1)) : Bool :=
  decide ((c : ℕ) ≤ n)

variable {a b : SimplexCategory}

/-- The folding puts only the closing cell at the first end. -/
theorem foldCell_eq_zero_iff {n : ℕ} {c : Fin (2 * n + 1 + 1)} :
    foldCell n c = 0 ↔ (c : ℕ) = 0 := by
  rw [Fin.ext_iff]
  change min (c : ℕ) (2 * n + 2 - c) = 0 ↔ _
  omega

/-- The folding puts only the middle cell at the last end. -/
theorem foldCell_eq_last_iff {n : ℕ} {c : Fin (2 * n + 1 + 1)} :
    foldCell n c = Fin.last (n + 1) ↔ (c : ℕ) = n + 1 := by
  rw [Fin.ext_iff]
  change min (c : ℕ) (2 * n + 2 - c) = n + 1 ↔ _
  omega

/-- The folding puts mirrored cells together. -/
theorem foldCell_eq_iff {n : ℕ} {c : Fin (2 * n + 1 + 1)} {i : Fin (n + 2)} :
    foldCell n c = i ↔ (c : ℕ) = i ∨ ((c : ℕ) = 2 * n + 2 - i ∧ (i : ℕ) ≠ 0) := by
  rw [Fin.ext_iff]
  change min (c : ℕ) (2 * n + 2 - c) = (i : ℕ) ↔ _
  omega

/-- **Cells that are not put at an end come from the same half.** -/
theorem half_cutIndex (f : a ⟶ b) (c : Fin (2 * b.len + 1 + 1))
    (h₀ : (cutIndex (doubleMap f).toOrderHom c : ℕ) ≠ 0)
    (h₁ : (cutIndex (doubleMap f).toOrderHom c : ℕ) ≠ a.len + 1) :
    half b.len c = half a.len (cutIndex (doubleMap f).toOrderHom c) := by
  have hle := valFn_le f
  have hlen : (⦋2 * a.len + 1⦌ : SimplexCategory).len = 2 * a.len + 1 := rfl
  have hx : ∀ x, x < 2 * a.len + 1 + 1 →
      ((if x ≤ a.len then valFn f x else 2 * b.len + 1 - valFn f (2 * a.len + 1 - x)) < c ↔
        x < (Finset.univ.filter fun i => (doubleMap f).toOrderHom i < c).card) :=
    fun x h => (iff_of_eq (congrArg (· < (c : ℕ)) (doubleMap_val f ⟨x, h⟩).symm)).trans
      (lt_iff_val_lt_card (doubleMap f).toOrderHom c ⟨x, h⟩)
  rcases val_cutIndex (doubleMap f).toOrderHom c with ⟨ht, hd⟩ | ⟨-, hd⟩
  · rw [half, half, decide_eq_decide, hd]
    rw [hd] at h₀ h₁
    generalize (Finset.univ.filter fun i => (doubleMap f).toOrderHom i < c).card = t at *
    rcases lt_or_gt_of_ne h₁ with h | h
    · have := hle t
      have := hx t (by omega)
      rw [if_pos (by omega)] at this
      omega
    · have := hle (2 * a.len + 1 - (t - 1))
      have := hx (t - 1) (by omega)
      rw [if_neg (by omega)] at this
      omega
  · exact absurd hd h₀

end InfinityCat.DeltaN
