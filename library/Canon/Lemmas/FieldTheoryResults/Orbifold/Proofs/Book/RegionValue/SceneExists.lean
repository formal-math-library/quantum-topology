/-
Every word has a screen of its book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookPlans
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Screens exist

The open book of every word has shears, parameters and a screen, as every word has a closed braid.

## Main results

* `FieldTheoryResults.Orbifold.exists_scene`: the screen.
-/

open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene exists_bookChoices
  exists_bookScene)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The book of every word has a screen.** -/
theorem exists_scene {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ (s : BookShears w) (slack : ℝ) (C : BookChoices s slack), Nonempty (BookScene C) := by
  obtain ⟨s, -, -, hC⟩ := exists_bookChoices w
  obtain ⟨C⟩ := hC 1 one_pos
  obtain ⟨L, f, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  obtain ⟨E, -⟩ := exists_bookScene C hL
  exact ⟨s, 1, C, ⟨E⟩⟩

end FieldTheoryResults.Orbifold

end
