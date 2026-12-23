/-
Tests of the crossing relation: the diagonals and the sides of a square, pairs of integers, the
geodesics between rational cusps, and the elementary properties.
-/
import Canon.FareySet.Basic
import Canon.Lemmas.FareySet.Circular
import Canon.Lemmas.FareySet.ModularCrossing
import Mathlib.Order.Circular.ZMod
import Mathlib.Tactic.FinCases

namespace FareySet

/-! ### Crossing pairs -/

section Crossing

/-- The two diagonals of a square cross. -/
theorem crosses_diagonals_fin_four : Crosses s((0 : Fin 4), 2) s(1, 3) := by
  rw [crosses_iff]
  simp [Fin.sbtw_iff]

/-- Two opposite sides of a square do not cross. -/
theorem not_crosses_opposite_sides_fin_four : ¬ Crosses s((0 : Fin 4), 1) s(2, 3) := by
  rw [crosses_iff]
  simp [Fin.sbtw_iff]

/-- A diagonal of a square does not cross a side: they have a common end. -/
theorem not_crosses_diagonal_side_fin_four : ¬ Crosses s((0 : Fin 4), 2) s(2, 3) := by
  rw [crosses_iff]
  simp [Fin.sbtw_iff]

/-- On the integers, closed up to a circle, two intervals cross exactly when they overlap without
one containing the other: each contains exactly one end of the other in its interior. -/
theorem crosses_int_iff (a b c d : ℤ) (hab : a < b) (hcd : c < d) :
    Crosses s(a, b) s(c, d) ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  rw [crosses_iff]
  simp only [Int.sbtw_iff]
  omega

/-- In the rational cusps of the upper half plane, in the order of its boundary circle, the geodesic
from `0` to `∞` crosses the one from `-1` to `1`. -/
theorem crosses_zero_infty_neg_one_one :
    Crosses s(Modular.ofRat 0, Modular.infty) s(Modular.ofRat (-1), Modular.ofRat 1) :=
  (Modular.crosses_infty_iff (by norm_num)).2 (by norm_num)

/-- Crossing is a symmetric relation. -/
theorem crosses_symm_iff {C : Type*} [CircularOrder C] (s t : Sym2 C) :
    Crosses s t ↔ Crosses t s :=
  crosses_comm

/-- No pair crosses itself. -/
theorem not_crosses_same {C : Type*} [CircularOrder C] (s : Sym2 C) : ¬ Crosses s s :=
  not_crosses_self s

/-- Two pairs with a common point do not cross. -/
theorem not_crosses_of_common_point {C : Type*} [CircularOrder C] (a b c : C) :
    ¬ Crosses s(a, b) s(a, c) :=
  not_crosses_of_mem (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a c)

/-- A degenerate pair crosses nothing. -/
theorem not_crosses_diag {C : Type*} [CircularOrder C] (a : C) (t : Sym2 C) :
    ¬ Crosses s(a, a) t :=
  fun h => h.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)

/-- Nothing crosses a degenerate pair. -/
theorem not_crosses_diag_right {C : Type*} [CircularOrder C] (s : Sym2 C) (a : C) :
    ¬ Crosses s s(a, a) :=
  fun h => h.not_isDiag_right (Sym2.mk_isDiag_iff.mpr rfl)

/-- The pair `{a, b}` crosses the pair `{c, d}` exactly when `c` and `d` lie on different sides of
it: one strictly between `a` and `b`, the other strictly between `b` and `a`. -/
theorem crosses_mk_iff {C : Type*} [CircularOrder C] (a b c d : C) :
    Crosses s(a, b) s(c, d) ↔ (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a) :=
  crosses_iff

/-- Four distinct points of a circle can be paired up in three ways, and at least one of the
pairings consists of two crossing pairs. -/
theorem crosses_or_crosses_or_crosses {C : Type*} [CircularOrder C] {a b c d : C} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Crosses s(a, b) s(c, d) ∨ Crosses s(a, c) s(b, d) ∨ Crosses s(a, d) s(b, c) := by
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
  simp only [crosses_iff, hL]
  grind

/-- Of the three ways of pairing up four points of a circle, at most one consists of two crossing
pairs. -/
theorem not_crosses_of_crosses {C : Type*} [CircularOrder C] {a b c d : C}
    (h : Crosses s(a, b) s(c, d)) : ¬ Crosses s(a, c) s(b, d) ∧ ¬ Crosses s(a, d) s(b, c) := by
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
  simp only [crosses_iff, hL] at h ⊢
  grind

end Crossing

end FareySet
