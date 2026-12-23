/-
Families that satisfy the relations of Arnold's algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fin.Basic

/-!
# Families satisfying Arnold's relations

* `BraidArnold.IsArnoldFamily`: elements `g a b` of a ring, indexed by two of `n` points,
  symmetric, zero on the diagonal, with square zero, anticommuting, and with the three-term
  relation.
-/

namespace BraidArnold

variable {A : Type*} [Ring A]

/-- Elements indexed by pairs of points that satisfy Arnold's relations. -/
structure IsArnoldFamily {n : ℕ} (g : Fin n → Fin n → A) : Prop where
  /-- The order of the two points does not matter. -/
  symm : ∀ a b, g a b = g b a
  /-- A point with itself gives zero. -/
  self : ∀ a, g a a = 0
  /-- The squares vanish. -/
  sq : ∀ a b, g a b * g a b = 0
  /-- The elements anticommute. -/
  comm : ∀ a b c d, g a b * g c d + g c d * g a b = 0
  /-- The three-term relation. -/
  arnold : ∀ a b c, g a b * g b c + g b c * g c a + g c a * g a b = 0

end BraidArnold
