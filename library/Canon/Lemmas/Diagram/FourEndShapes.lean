/-
Shapes in which several parts with four ends are joined to a part of a diagram.
-/
import Mathlib.Data.Nat.Notation

/-!
# Shapes made of parts with four ends

Where a largest part of a prime diagram does not grow by single parts with four ends, several of
them have to be added at the same time.  `RefinedNotions.IsShape` says what the lists mean.

## Main definition

* `RefinedNotions.shapes`: the shapes that are needed.
-/

namespace RefinedNotions

/-- The ways in which parts are joined that have to be added to a largest part with six ends at the
same time. -/
def shapes : List (List (List ℕ × ℕ)) :=
  [[([0], 1), ([0, 1], 1), ([0], 1), ([1, 3], 1), ([1, 4], 1), ([3, 4, 5], 1)],
    [([0], 1), ([0, 1], 1), ([1], 1), ([1, 3], 1), ([2, 3], 1), ([3, 4, 5], 1)],
    [([0], 1), ([0, 1], 1), ([1, 2], 1), ([0], 1), ([1, 4], 1), ([3, 5], 1), ([4, 5, 6], 1)],
    [([0], 1), ([0, 1], 1), ([0, 1], 1), ([1], 1), ([2, 4], 1), ([3, 4], 1), ([4, 5, 6], 1)],
    [([0], 1), ([0], 2), ([1, 2], 1), ([1, 3], 1), ([2, 3, 4], 1)],
    [([0], 1), ([0, 1], 1), ([0, 1], 1), ([1, 2], 1), ([3, 4], 2)],
    [([0], 1), ([0], 1), ([1, 2], 1), ([1, 3], 1), ([2, 3, 4], 2)],
    [([0], 1), ([0, 1], 1), ([1, 2], 1), ([1, 3], 1), ([0, 4], 2)],
    [([0], 1), ([0, 1], 1), ([0, 1], 1), ([1, 2], 1), ([3, 4], 1), ([3, 5], 2)],
    [([0], 1), ([0, 1], 1), ([0, 1], 1), ([1, 2], 1), ([3], 1), ([3, 5], 1), ([4, 5], 1),
      ([5, 6, 7], 1)],
    [([0], 1), ([0, 1], 2), ([0], 1), ([1, 3], 1), ([1, 4], 1), ([3, 4, 5], 1)],
    [([0], 1), ([0, 1], 1), ([1, 2], 1), ([1, 3], 1), ([0, 4], 1), ([0, 5], 2)],
    [([0], 2), ([0, 1], 1), ([1, 2], 1), ([0], 1), ([1, 4], 1), ([3, 5], 1), ([4, 5, 6], 1)],
    [([0], 1), ([0, 1], 2), ([1, 2], 1), ([0], 1), ([1, 4], 1), ([3, 5], 1), ([4, 5, 6], 1)],
    [([0], 1), ([0, 1], 1), ([1, 2], 1), ([1, 3], 1), ([0, 4], 3)],
    [([0], 1), ([0, 1], 1), ([0, 1], 1), ([1, 2], 1), ([3, 4], 1), ([3, 5], 3)],
    [([0], 1), ([0, 1], 1), ([1, 2], 1), ([1, 3], 3)], [([0], 3)],
    [([0], 3), ([0, 1], 3)]]

end RefinedNotions
