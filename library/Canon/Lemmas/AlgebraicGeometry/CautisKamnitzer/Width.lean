/-
The width of tangle diagrams: the widest line, the ends, and stacks.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels

/-!
# The width of a tangle diagram

The width is the least number that bounds the lines between the pieces and the two lines of the
ends.  A stack is as wide as the wider of its two parts.

## Main results

* `CautisKamnitzer.TangleDiagram.width_le_iff`: which numbers bound the width.
* `CautisKamnitzer.TangleDiagram.length_le_width`: the two lines of the ends are no wider.
* `CautisKamnitzer.TangleDiagram.width_stack`: the width of a stack.
-/

namespace CautisKamnitzer.TangleDiagram

open Diagram.Layered

variable {u v m : List Bool} {N : ℕ}

/-- The width is at most `N` exactly when every line, from the bottom line on, has at most `N`
points. -/
theorem width_le_iff {D : TangleDiagram u v} :
    D.width ≤ N ↔ u.length ≤ N ∧ ∀ l ∈ D.1, (l.cod opposite PEmpty.elim).length ≤ N := by
  have key : ∀ L : List ℕ, L.foldr max 0 ≤ N ↔ ∀ n ∈ L, n ≤ N := fun L => by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih]
  rw [width, max_le_iff, key, List.forall_mem_map]

/-- The bottom line and the top line have at most as many points as the width says. -/
theorem length_le_width (D : TangleDiagram u v) : u.length ≤ D.width ∧ v.length ≤ D.width := by
  obtain ⟨hu, hD⟩ := width_le_iff.1 (le_refl D.width)
  refine ⟨hu, ?_⟩
  revert hu hD
  generalize D.width = n
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil => exact fun hu _ => (show u = v from h) ▸ hu
  | cons l ls ih => exact fun _ hD => ih h.2 (hD l (by simp)) fun l' hl' => hD l' (by simp [hl'])

/-- A stack is as wide as the wider of its two parts. -/
theorem width_stack (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    (T.stack T').width = max T.width T'.width := by
  refine eq_of_forall_ge_iff fun N => ?_
  rw [max_le_iff]
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨hu, hD⟩ := width_le_iff.1 h
    have hT : T.width ≤ N := width_le_iff.2 ⟨hu, fun l hl => hD l (List.mem_append_left _ hl)⟩
    exact ⟨hT, width_le_iff.2 ⟨(length_le_width T).2.trans hT, fun l hl =>
      hD l (List.mem_append_right _ hl)⟩⟩
  · exact width_le_iff.2 ⟨(width_le_iff.1 h).1, fun l hl => (List.mem_append.1 hl).elim
      ((width_le_iff.1 h).2 l) ((width_le_iff.1 h').2 l)⟩

end CautisKamnitzer.TangleDiagram
