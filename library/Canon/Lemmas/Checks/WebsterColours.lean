/-
The colours of a diagram of a coloured tangle are those of its rows.
-/
import Canon.FoamCategories.Webster.Diagram

/-!
# The colours of a diagram are those of its rows

A diagram of a coloured framed tangle whose rows have colours in a set is a diagram with colours
in this set: every crossing, cup and cap stands between two rows, so no strand has a colour that
the rows do not show.

## Main definitions

* `Checks.WebsterColours.recolour`: the colours of a diagram read through a map of colours.

## Main results

* `Checks.WebsterColours.isColouredBy_iff`: a diagram is coloured by a set exactly when it is a
  diagram with colours in this set.
-/

namespace Checks.WebsterColours

open FoamCat.Webster

universe u v

variable {P : Type u} {Q : Type v} {n m : ℕ}

/-- The colours of the ends of a row, read through a map of colours. -/
abbrev recolourRow (f : Q → P) (r : Fin n → Q × Bool) : Fin n → P × Bool :=
  fun a => (f (r a).1, (r a).2)

/-- The diagram with the colours of its strands read through a map of colours. -/
def recolour (f : Q → P) : {n m : ℕ} → {r : Fin n → Q × Bool} → {s : Fin m → Q × Bool} →
    Diagram r s → Diagram (recolourRow f r) (recolourRow f s)
  | _, _, _, _, .nil r => .nil (recolourRow f r)
  | _, _, _, _, .positive r i T => .positive (recolourRow f r) i (recolour f T)
  | _, _, _, _, .negative r i T => .negative (recolourRow f r) i (recolour f T)
  | _, _, _, _, .cup r j h T => .cup (recolourRow f r) j (by simp [h]) (recolour f T)
  | _, _, _, _, .cap r j h T => .cap (recolourRow f r) j (by simp [h]) (recolour f T)

/-- The rows of a recoloured diagram have colours in the range of the map. -/
theorem isColouredBy_recolour (S : Set P) {r : Fin n → S × Bool} {s : Fin m → S × Bool}
    (T : Diagram r s) : (recolour (Subtype.val : S → P) T).IsColouredBy S := by
  induction T with
  | nil r => exact fun a => (r a).1.2
  | positive r i T ih => exact ⟨fun a => (r a).1.2, ih⟩
  | negative r i T ih => exact ⟨fun a => (r a).1.2, ih⟩
  | cup r j h T ih => exact ⟨fun a => (r a).1.2, ih⟩
  | cap r j h T ih => exact ⟨fun a => (r a).1.2, ih⟩

/-- A row with colours in a set, as a row of the colours of this set. -/
abbrev restrictRow {S : Set P} (r : Fin n → P × Bool) (h : ∀ a, (r a).1 ∈ S) : Fin n → S × Bool :=
  fun a => (⟨(r a).1, h a⟩, (r a).2)

/-- **The rows carry all colours.**  A diagram is coloured by a set exactly when it is a diagram
with colours in this set. -/
theorem isColouredBy_iff (S : Set P) {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : Diagram r s) : T.IsColouredBy S ↔ ∃ (hr : ∀ a, (r a).1 ∈ S) (hs : ∀ a, (s a).1 ∈ S)
      (T' : Diagram (restrictRow r hr) (restrictRow s hs)),
        recolour (Subtype.val : S → P) T' = T := by
  refine ⟨fun h => ?_, fun ⟨hr, hs, T', h⟩ => h ▸ isColouredBy_recolour S T'⟩
  induction T with
  | nil r => exact ⟨h, h, .nil _, rfl⟩
  | positive r i T ih =>
    obtain ⟨_, hs, T', rfl⟩ := ih h.2
    exact ⟨h.1, hs, .positive (restrictRow r h.1) i T', rfl⟩
  | negative r i T ih =>
    obtain ⟨_, hs, T', rfl⟩ := ih h.2
    exact ⟨fun a => h.1 _, hs, .negative (restrictRow r h.1) i T', rfl⟩
  | cup r j hj T ih =>
    obtain ⟨_, hs, T', rfl⟩ := ih h.2
    exact ⟨fun a => h.1 _, hs, .cup (restrictRow r h.1) j (by simp [hj]) T', rfl⟩
  | cap r j hj T ih =>
    obtain ⟨_, hs, T', rfl⟩ := ih h.2
    exact ⟨h.1, hs, .cap (restrictRow r h.1) j (by simp [hj]) T', rfl⟩

end Checks.WebsterColours
