/-
A chord diagram on circles has a standard code.
-/
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The standard codes of a chord diagram

A chord diagram on circles is stored as the finite set of its standard codes. This set is not
empty (`ChordDiagram.OnCircles.val_nonempty`), and each of its members is a Gauss code of the
diagram (`ChordDiagram.OnCircles.exists_mk_of_mem`, imported here from
`Canon.Lemmas.ChordDiagram.Splice`). This allows one to pick a code of a diagram without any
choice, for instance the least one.
-/

namespace ChordDiagram

variable {k : ℕ}

/-- A chord diagram has a standard code. -/
theorem OnCircles.val_nonempty (D : OnCircles k) : D.1.Nonempty := by
  obtain ⟨T, w, hw, rfl⟩ := D
  exact ⟨_, standardize_mem_codes w⟩

end ChordDiagram
