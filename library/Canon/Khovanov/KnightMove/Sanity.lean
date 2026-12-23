/-
Tests for knight-move decompositions.
-/
import Canon.Khovanov.KnightMove
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for knight-move decompositions

A table of dimensions `d` is carried by the spaces `Fin (d h q) → ℚ`.  The tables of the unknot and
of the two trefoils are decomposable; the table with one line, the table of the two lines of a
knight move without a pawn move, and tables with a move of the wrong length or direction, or with
a pawn move outside homological degree zero, are not.
-/

namespace KhovanovB

namespace KnightMoveSanity

/-- The dimensions of the table of a list of bidegrees. -/
def table (l : List (ℤ × ℤ)) (h q : ℤ) : ℕ := Multiset.count (h, q) (l : Multiset (ℤ × ℤ))

/-- The spaces with the dimensions of a list of bidegrees. -/
abbrev space (l : List (ℤ × ℤ)) (h q : ℤ) : Type := Fin (table l h q) → ℚ

/-- The number of lines of a decomposition in a bidegree. -/
def lines {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) (h q : ℤ) : ℕ :=
  Fintype.card {x // knightMoveBidegree s a x = (h, q)}

/-- Decomposability of a table is an equality of dimensions. -/
theorem isKnightMoveDecomposable_space_iff (l : List (ℤ × ℤ)) (s : ℤ) :
    IsKnightMoveDecomposable ℚ s (space l) ↔
      ∃ (n : ℕ) (a : Fin n → ℤ × ℤ), ∀ h q, table l h q = lines s a h q := by
  refine exists_congr fun n => exists_congr fun a =>
    forall_congr' fun h => forall_congr' fun q => ?_
  constructor
  · rintro ⟨e⟩
    simpa [lines] using e.finrank_eq
  · intro e
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by simpa [lines] using e)⟩

/-- The lines of a decomposition as a multiset of bidegrees. -/
def allLines {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) : Multiset (ℤ × ℤ) :=
  Finset.univ.val.map (knightMoveBidegree s a)

theorem count_allLines {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) (h q : ℤ) :
    (allLines s a).count (h, q) = lines s a h q := by
  rw [allLines, Multiset.count_map, lines, Fintype.card_subtype]
  simp only [eq_comm (a := (h, q))]
  rfl

/-- Decomposability of a table is an equality of multisets of bidegrees. -/
theorem isKnightMoveDecomposable_space_iff_multiset (l : List (ℤ × ℤ)) (s : ℤ) :
    IsKnightMoveDecomposable ℚ s (space l) ↔
      ∃ (n : ℕ) (a : Fin n → ℤ × ℤ), (l : Multiset (ℤ × ℤ)) = allLines s a := by
  rw [isKnightMoveDecomposable_space_iff]
  refine exists_congr fun n => exists_congr fun a => ⟨fun e => ?_, ?_⟩
  · refine Multiset.ext.2 fun p => ?_
    rw [count_allLines s a p.1 p.2, ← e]
    rfl
  · intro e h q
    rw [← count_allLines, ← e]
    rfl

/-- Value. The unknot: `Kh` is one pawn move at `s = 0`. -/
theorem unknot_decomposable : IsKnightMoveDecomposable ℚ 0 (space [(0, -1), (0, 1)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  exact ⟨0, ![], by decide +kernel⟩

/-- Value. The pawn move of the unknot sits at `s = 0` only. -/
theorem unknot_decomposable_iff (s : ℤ) :
    IsKnightMoveDecomposable ℚ s (space [(0, -1), (0, 1)]) ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ unknot_decomposable⟩
  obtain ⟨n, a, e⟩ := (isKnightMoveDecomposable_space_iff_multiset _ s).1 h
  have hmem : ∀ x : Fin 2, knightMoveBidegree s a (Sum.inl x) ∈
      ([(0, -1), (0, 1)] : List (ℤ × ℤ)) := fun x => by
    rw [← Multiset.mem_coe, e]
    exact Multiset.mem_map.2 ⟨Sum.inl x, Finset.mem_univ _, rfl⟩
  have h1 := hmem 0
  have h2 := hmem 1
  simp [knightMoveBidegree] at h1 h2
  omega

/-- The piece of a space with one line in each of `(0, -1)` and `(0, 1)` and infinitely many in
every other bidegree. -/
abbrev infinitePiece (h q : ℤ) : Type :=
  {n : ℕ // ((h, q) ≠ (0, -1) ∧ (h, q) ≠ (0, 1)) ∨ n = 0} → ℚ

/-- Non-example. A space with the two lines of the unknot and an infinite-dimensional piece
elsewhere is not decomposable: every piece of a decomposable space is finite-dimensional. -/
theorem infinite_not_decomposable (s : ℤ) : ¬ IsKnightMoveDecomposable ℚ s infinitePiece := by
  rintro ⟨n, a, h⟩
  obtain ⟨e⟩ := h 1 1
  have hfin : Module.Finite ℚ (infinitePiece 1 1) := Module.Finite.equiv e.symm
  let emb : ℕ → {n : ℕ // (((1 : ℤ), (1 : ℤ)) ≠ (0, -1) ∧ ((1 : ℤ), (1 : ℤ)) ≠ (0, 1)) ∨ n = 0} :=
    fun n => ⟨n, Or.inl ⟨by simp, by simp⟩⟩
  have : Module.Finite ℚ (ℕ → ℚ) :=
    Module.Finite.of_surjective (LinearMap.funLeft ℚ ℚ emb)
      (LinearMap.funLeft_surjective_of_injective _ _ _ fun x y e => congrArg Subtype.val e)
  have : Finite ℕ := Module.Finite.finite_basis (Module.Basis.span
    (Pi.linearIndependent_single_one ℕ ℚ))
  exact not_finite ℕ

/-- Value. The right-handed trefoil `q + q³ + t²q⁵ + t³q⁹`: a pawn move at `2` and a knight move
from `(2, 5)`. -/
theorem trefoilRight_decomposable :
    IsKnightMoveDecomposable ℚ 2 (space [(0, 1), (0, 3), (2, 5), (3, 9)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  exact ⟨1, ![(2, 5)], by decide +kernel⟩

/-- Value. The left-handed trefoil `q⁻¹ + q⁻³ + t⁻²q⁻⁵ + t⁻³q⁻⁹`. -/
theorem trefoilLeft_decomposable :
    IsKnightMoveDecomposable ℚ (-2) (space [(-3, -9), (-2, -5), (0, -3), (0, -1)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  exact ⟨1, ![(-3, -9)], by decide +kernel⟩

/-- Value. A repeated knight move is allowed. -/
theorem repeated_decomposable :
    IsKnightMoveDecomposable ℚ 0 (space [(0, -1), (0, 1), (1, 3), (1, 3), (2, 7), (2, 7)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  exact ⟨2, ![(1, 3), (1, 3)], by decide +kernel⟩

/-- Values. The lines of the pawn move at `2` and of the knight move from `(2, 5)`. -/
theorem knightMoveBidegree_values :
    knightMoveBidegree 2 ![(2, 5)] (Sum.inl 0) = (0, 1) ∧
      knightMoveBidegree 2 ![(2, 5)] (Sum.inl 1) = (0, 3) ∧
      knightMoveBidegree 2 ![(2, 5)] (Sum.inr (0, 0)) = (2, 5) ∧
      knightMoveBidegree 2 ![(2, 5)] (Sum.inr (0, 1)) = (3, 9) := by
  decide +kernel

/-- The number of lines is two for the pawn move and two for each knight move. -/
theorem card_allLines {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) :
    (allLines s a).card = 2 + 2 * n := by
  simp [allLines, mul_comm]

theorem pawn_mem {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) :
    ((0, s - 1) : ℤ × ℤ) ∈ allLines s a ∧ ((0, s + 1) : ℤ × ℤ) ∈ allLines s a :=
  ⟨Multiset.mem_map.2 ⟨Sum.inl 0, Finset.mem_univ _, rfl⟩,
    Multiset.mem_map.2 ⟨Sum.inl 1, Finset.mem_univ _, rfl⟩⟩

theorem knight_mem {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) (k : Fin n) :
    a k ∈ allLines s a ∧ a k + (1, 4) ∈ allLines s a :=
  ⟨Multiset.mem_map.2 ⟨Sum.inr (k, 0), Finset.mem_univ _, by simp [knightMoveBidegree]⟩,
    Multiset.mem_map.2 ⟨Sum.inr (k, 1), Finset.mem_univ _, by simp [knightMoveBidegree]⟩⟩

/-- Four lines of which none is followed by one at distance `(1, 4)` are not decomposable. -/
theorem not_decomposable_of_no_step (s : ℤ) (l : List (ℤ × ℤ)) (hl : l.length = 4)
    (h : ∀ p ∈ l, p + (1, 4) ∉ l) : ¬ IsKnightMoveDecomposable ℚ s (space l) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  rintro ⟨n, a, e⟩
  have hc := congrArg Multiset.card e
  rw [card_allLines, Multiset.coe_card, hl] at hc
  obtain rfl : n = 1 := by omega
  obtain ⟨h1, h2⟩ := knight_mem s a 0
  rw [← e, Multiset.mem_coe] at h1 h2
  exact h _ h1 h2

/-- Non-example. A move of length eight in the quantum degree is not a knight move. -/
theorem long_move_not_decomposable (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (space [(0, -1), (0, 1), (1, 1), (2, 9)]) :=
  not_decomposable_of_no_step s _ rfl (by decide +kernel)

/-- Non-example. A move downwards in the homological degree is not a knight move. -/
theorem backward_move_not_decomposable (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (space [(0, -1), (0, 1), (3, 1), (2, 5)]) :=
  not_decomposable_of_no_step s _ rfl (by decide +kernel)

/-- Non-example. A pawn move in homological degree one. -/
theorem pawn_in_degree_one_not_decomposable (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (space [(1, -1), (1, 1)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  rintro ⟨n, a, e⟩
  have h := (pawn_mem s a).1
  rw [← e] at h
  simp at h

/-- Non-example. The two lines of a pawn move are two apart. -/
theorem wide_pawn_not_decomposable (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (space [(0, -2), (0, 2)]) := by
  rw [isKnightMoveDecomposable_space_iff_multiset]
  rintro ⟨n, a, e⟩
  obtain ⟨h1, h2⟩ := pawn_mem s a
  rw [← e] at h1 h2
  simp at h1 h2
  omega

/-- Non-example. Zero, a single line, and a knight move without a pawn move. -/
theorem no_pawn_not_decomposable (s : ℤ) :
    ¬ IsKnightMoveDecomposable ℚ s (space []) ∧
      ¬ IsKnightMoveDecomposable ℚ s (space [(0, 1)]) ∧
      ¬ IsKnightMoveDecomposable ℚ s (space [(0, 1), (1, 5)]) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isKnightMoveDecomposable_space_iff_multiset] <;>
    rintro ⟨n, a, e⟩ <;> obtain ⟨h1, h2⟩ := pawn_mem s a <;> rw [← e] at h1 h2
  · simp at h1
  · simp at h1 h2
    omega
  · simp at h1 h2
    omega

end KnightMoveSanity

end KhovanovB
