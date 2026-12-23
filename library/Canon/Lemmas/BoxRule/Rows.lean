/-
Young diagrams that differ by one box in terms of their rows.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.BMW.FusionGraph
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Tilting.Vector.Coordinates

/-!
# Diagrams that differ by one box

* `TubaWenzl.adjacent_iff_exists_dotProduct`: two diagrams with at most `N` rows differ by one box
  when their rows, as vectors of the lattice `ℤ ^ N`, differ by a unit vector.
-/

open Matrix

namespace TubaWenzl

open BWMAlgebra

variable {N : ℕ}

/-- Two diagrams differ by one box when their rows differ by a unit vector. -/
theorem adjacent_iff_exists_dotProduct {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (hν : ν.colLen 0 ≤ N) : Adjacent μ ν ↔ ∃ v : Fin N → ℤ, v ⬝ᵥ v = 1 ∧
      (fun l : Fin N => (ν.rowLen l : ℤ)) = (fun l : Fin N => (μ.rowLen l : ℤ)) + v := by
  have key : ∀ {μ ν : YoungDiagram}, μ.colLen 0 ≤ N → ν.colLen 0 ≤ N →
      ((μ ≤ ν ∧ ν.card = μ.card + 1) ↔ ∃ i : Fin N,
        (fun l : Fin N => (ν.rowLen l : ℤ)) =
          (fun l : Fin N => (μ.rowLen l : ℤ)) + Pi.single i 1) := by
    intro μ ν hμ hν
    have hf : Antitone fun l : Fin N => μ.rowLen l := fun i j hij => μ.rowLen_anti i j hij
    have hg : Antitone fun l : Fin N => ν.rowLen l := fun i j hij => ν.rowLen_anti i j hij
    have h : (μ ≤ ν ∧ ν.card = μ.card + 1) ↔
        ∃ i, (fun l : Fin N => ν.rowLen l) = BMW.addBox (fun l : Fin N => μ.rowLen l) i := by
      rw [← le_and_size_iff, ← rowsDiagram_le hf hg, ← card_rowsDiagram hf, ← card_rowsDiagram hg,
        rowsDiagram_rowLen μ hμ, rowsDiagram_rowLen ν hν]
    rw [h]
    refine exists_congr fun i => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun l => ?_
    rw [Pi.add_apply]
    rcases eq_or_ne l i with rfl | hl
    · rw [BMW.addBox_same, Pi.single_eq_same]
      exact_mod_cast Iff.rfl
    · rw [BMW.addBox_of_ne _ hl, Pi.single_eq_of_ne hl, add_zero]
      exact_mod_cast Iff.rfl
  rw [Adjacent, key hμ hν, key hν hμ]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨Pi.single i 1, dotProduct_self_eq_one_iff.2 ⟨i, 1, rfl⟩, h⟩
    · refine ⟨-Pi.single i 1, dotProduct_self_eq_one_iff.2 ⟨i, -1, ?_⟩, ?_⟩
      · rw [← Pi.single_neg]
        rfl
      · rw [h, add_neg_cancel_right]
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, u, rfl⟩ := dotProduct_self_eq_one_iff.1 hv
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl ⟨i, h⟩
    · refine Or.inr ⟨i, ?_⟩
      rw [h, add_assoc, ← Pi.single_add]
      simp

/-- The rows of the diagram with one box. -/
theorem rowLen_oneBox (j : ℕ) :
    (YoungDiagram.ofRowLens [1] (by decide)).rowLen j = if j = 0 then 1 else 0 := by
  rw [← YoungDiagram.hrow_one]
  rcases j with _ | j
  · exact YoungDiagram.rowLen_hrow 1
  · exact YoungDiagram.rowLen_eq_zero fun h => by simpa using (YoungDiagram.mem_hrow.1 h).1

end TubaWenzl
