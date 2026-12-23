/-
Normal forms of the rows without positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Finite
import Canon.Bridge.Proofs.Montesinos.Small.Types

/-!
# Normal forms

A small type is either one of the finitely many families `Canon.RowBracket.finiteForms` or has
two halves and a third fraction.

## Main results

* `Montesinos.mem_finiteForms_or_dihedral`
-/

namespace Montesinos

open Canon.RowBracket (finiteForms)

/-- A small type is one of the families or has two halves and a third fraction. -/
theorem mem_finiteForms_or_dihedral {r : List ℚ} (h : IsSmallType r) :
    r ∈ finiteForms ∨
      ∃ n b : ℕ, 2 ≤ n ∧ b.Coprime n ∧ r = [1 / 2, 1 / 2, (b : ℚ) / n] := by
  cases h with
  | @dihedral n b hn _ _ hcop => exact .inr ⟨n, b, hn, hcop, rfl⟩
  | tetrahedral ha hb hab =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [finiteForms] at hab ⊢
  | octahedral ha hb =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [finiteForms]
  | icosahedral ha hb =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp [finiteForms]
  | hexagonal ha hb =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [finiteForms]
  | triangular ha hb hc hab hbc =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp [finiteForms] at hab hbc ⊢
  | square ha hb hab =>
    left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [finiteForms] at hab ⊢
  | pillow => exact .inl (by simp [finiteForms])

end Montesinos
