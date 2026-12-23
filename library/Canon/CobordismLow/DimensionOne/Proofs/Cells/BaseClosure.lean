import Canon.CobordismLow.DimensionOne.Proofs.Cells.BaseFamilies

/-!
# The images of a pairing among straight components and caps

The hypotheses of the closure lemma for the images of a pairing inside the straight components and
caps: membership of a family with more than one component ignores labels.

## Main results

* `CobordismLow.DimensionOne.Cells.baseClass_of_merge`, `pairClass_of_merge`: membership ignores
  the labels.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {m m' k : ℕ} {F : Family m k} {φ : Fin m → Option (Fin m')}

/-- A component after merging labels is a component before. -/
theorem exists_mem_of_mem_merge {i : Fin m'} {l : List (Pt k)}
    (hl : l ∈ (F.pull φ OrderHom.id).lists i) : ∃ j, φ j = some i ∧ l ∈ F.lists j := by
  obtain ⟨j, hj, c, hc, hlc⟩ := Family.mem_lists_pull.1 hl
  rw [pieces_id (F.isList j c hc), List.mem_singleton] at hlc
  exact ⟨j, hj, hlc ▸ hc⟩

/-- A component is one after merging labels. -/
theorem exists_mem_merge (hφ : ∀ i, φ i ≠ none) {j : Fin m} {l : List (Pt k)}
    (hl : l ∈ F.lists j) : ∃ i, l ∈ (F.pull φ OrderHom.id).lists i := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hφ j)
  exact ⟨i, Family.mem_lists_pull.2
    ⟨j, hi, l, hl, by rw [pieces_id (F.isList j l hl)]; exact List.mem_singleton_self l⟩⟩

/-- Straight components and caps stay so when labels are merged, and only then. -/
theorem baseClass_of_merge (hφ : ∀ i, φ i ≠ none)
    (h : baseClass.Mem (F.pull φ OrderHom.id)) : baseClass.Mem F := fun _ _ hl ↦ by
  obtain ⟨i, hi⟩ := exists_mem_merge hφ hl
  exact h i _ hi

/-- A family with two or more components is an image of a pairing if it is one after merging
labels. -/
theorem pairClass_of_merge (h₂ : 2 ≤ F.size) (hφ : ∀ i, φ i ≠ none)
    (h : pairClass.Mem (F.pull φ OrderHom.id)) : pairClass.Mem F := by
  obtain ⟨hsize, ⟨i, l, hl, hls⟩, ⟨i', c, hc, hcs⟩⟩ :=
    shapes_of_mem_pairClass h ((Family.size_pull_labels hφ).symm ▸ h₂)
  obtain ⟨j, -, hlj⟩ := exists_mem_of_mem_merge hl
  obtain ⟨j', -, hcj⟩ := exists_mem_of_mem_merge hc
  exact mem_pairClass_of_shapes ((Family.size_pull_labels hφ).symm.trans hsize)
    ⟨l, hlj, hls⟩ ⟨c, hcj, hcs⟩

end CobordismLow.DimensionOne.Cells
