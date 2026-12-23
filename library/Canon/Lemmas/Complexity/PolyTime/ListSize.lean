import Canon.Lemmas.Complexity.PolyTime.List

/-!
# Sizes of tables

Bounds on the sizes (`Complexity.PCode.size`) of lists that the algorithms on tables, lists of
rows of numbers below a fixed bound, need in order to bound the values of a loop
(`Complexity.PolyTime.iterate`): a list of numbers below `n` has twice as many letters as
members, a list does not grow when its first member is removed, or when each member is replaced
by one that is not larger.
-/

namespace Complexity

open PCode

variable {α β : Type} [PCode α] [PCode β]

/-- The size of a list of numbers below `n` is twice its length. -/
theorem size_list_fin {n : ℕ} (l : List (Fin n)) : size l = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [size_cons, ih, List.length_cons]
    change 1 + 2 * l.length + 1 = _
    omega

/-- A list without its first member is at most as large as the list. -/
theorem size_tail_le (l : List α) : size l.tail ≤ size l := by
  have h := size_drop_le l 1
  rwa [List.drop_one] at h

/-- The image of a list under a function that makes no member larger is at most as large as
the list. -/
theorem size_map_le (g : α → β) (l : List α) (h : ∀ a ∈ l, size (g a) ≤ size a) :
    size (l.map g) ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons, size_cons, size_cons]
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    omega

end Complexity
