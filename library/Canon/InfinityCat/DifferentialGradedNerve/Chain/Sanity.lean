import Canon.InfinityCat.DifferentialGradedNerve.Chain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Tuple

/-!
# Tests for chains with two ends

A chain is weakly (strictly) increasing exactly when the tuple made of the first end, the interior
entries and the last end is monotone (strictly monotone).
-/

namespace InfinityCat

namespace DGNerveChainSanity

open DGNerve

variable {n m : ℕ} {i j : Fin (n + 1)} {c : Fin m → Fin (n + 1)}

/-- The chain `0 < 1 < 2 < 3` is strict, hence also a chain. -/
theorem tetrahedron : IsChain (0 : Fin 4) 3 ![1, 2] ∧ IsStrictChain (0 : Fin 4) 3 ![1, 2] :=
  ⟨⟨by decide, by intro a b h; revert a b; decide, by decide, by decide⟩,
    ⟨by decide, by intro a b h; revert a b; decide, by decide, by decide⟩⟩

/-- A chain may consist of one vertex repeated; such a chain is not strict. -/
theorem repeated : IsChain (0 : Fin 2) 0 ![0] ∧ ¬ IsStrictChain (0 : Fin 2) 0 ![0] :=
  ⟨⟨by decide, by intro a b h; revert a b; decide, by decide, by decide⟩,
    fun h => lt_irrefl _ h.lt⟩

/-- An edge pointing downwards is no chain. -/
theorem not_isChain_down : ¬ IsChain (1 : Fin 2) 0 Fin.elim0 := fun h => absurd h.le (by decide)

/-- An interior entry below the first end gives no chain. -/
theorem not_isChain_below : ¬ IsChain (1 : Fin 3) 2 ![0] := fun h =>
  absurd (h.left_le 0) (by decide)

/-- An interior entry above the last end gives no chain. -/
theorem not_isChain_above : ¬ IsChain (0 : Fin 3) 1 ![2] := fun h =>
  absurd (h.le_right 0) (by decide)

/-- Interior entries in the wrong order give no chain. -/
theorem not_isChain_unsorted : ¬ IsChain (0 : Fin 4) 3 ![2, 1] := fun h =>
  absurd (h.mono (show (0 : Fin 2) ≤ 1 by decide)) (by decide)

/-- An edge pointing downwards is no strict chain. -/
theorem not_isStrictChain_down : ¬ IsStrictChain (1 : Fin 2) 0 Fin.elim0 := fun h =>
  absurd h.lt (by decide)

/-- A loop without interior entries is a chain that is not strict. -/
theorem loop : IsChain (0 : Fin 2) 0 Fin.elim0 ∧ ¬ IsStrictChain (0 : Fin 2) 0 Fin.elim0 :=
  ⟨⟨le_rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩, fun h => lt_irrefl _ h.lt⟩

/-- An interior entry equal to the first end breaks strictness. -/
theorem not_isStrictChain_left : ¬ IsStrictChain (0 : Fin 3) 2 ![0] := fun h =>
  absurd (h.left_lt 0) (by decide)

/-- An interior entry equal to the last end breaks strictness. -/
theorem not_isStrictChain_right : ¬ IsStrictChain (0 : Fin 3) 2 ![2] := fun h =>
  absurd (h.lt_right 0) (by decide)

/-- A repeated interior entry breaks strictness. -/
theorem not_isStrictChain_inner : ¬ IsStrictChain (0 : Fin 3) 2 ![1, 1] := fun h =>
  absurd (h.strictMono (show (0 : Fin 2) < 1 by decide)) (by decide)

/-- A chain is the same as a monotone tuple with the given ends. -/
theorem isChain_iff_monotone :
    IsChain i j c ↔ Monotone (Fin.cons i (Fin.snoc c j) : Fin (m + 2) → Fin (n + 1)) := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro h a
    induction a using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      induction (0 : Fin (m + 1)) using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact h.le
      | cast b => rw [Fin.snoc_castSucc]; exact h.left_le b
    | succ b =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
      by_cases hb : (b : ℕ) + 1 = m
      · rw [show b.succ = Fin.last m from Fin.ext hb, Fin.snoc_last]
        exact h.le_right b
      · rw [show b.succ = Fin.castSucc ⟨b + 1, by omega⟩ from rfl, Fin.snoc_castSucc]
        exact h.mono (Fin.le_def.2 (Nat.le_succ _))
  · intro h
    have h' : Monotone (Fin.cons i (Fin.snoc c j) : Fin (m + 2) → Fin (n + 1)) :=
      Fin.monotone_iff_le_succ.2 h
    refine ⟨?_, fun a b hab => ?_, fun t => ?_, fun t => ?_⟩
    · simpa using h' (Fin.zero_le (Fin.last m).succ)
    · simpa using h' (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 hab))
    · simpa using h' (Fin.zero_le t.castSucc.succ)
    · simpa using h' (Fin.succ_le_succ_iff.2 (Fin.le_last t.castSucc))

/-- A strict chain is the same as a strictly monotone tuple with the given ends. -/
theorem isStrictChain_iff_strictMono :
    IsStrictChain i j c ↔ StrictMono (Fin.cons i (Fin.snoc c j) : Fin (m + 2) → Fin (n + 1)) := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h a
    induction a using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      induction (0 : Fin (m + 1)) using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact h.lt
      | cast b => rw [Fin.snoc_castSucc]; exact h.left_lt b
    | succ b =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
      by_cases hb : (b : ℕ) + 1 = m
      · rw [show b.succ = Fin.last m from Fin.ext hb, Fin.snoc_last]
        exact h.lt_right b
      · rw [show b.succ = Fin.castSucc ⟨b + 1, by omega⟩ from rfl, Fin.snoc_castSucc]
        exact h.strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
  · intro h
    have h' : StrictMono (Fin.cons i (Fin.snoc c j) : Fin (m + 2) → Fin (n + 1)) :=
      Fin.strictMono_iff_lt_succ.2 h
    refine ⟨?_, fun a b hab => ?_, fun t => ?_, fun t => ?_⟩
    · simpa using h' (Fin.succ_pos (Fin.last m))
    · simpa using h' (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 hab))
    · simpa using h' (Fin.succ_pos t.castSucc)
    · simpa using h' (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_last t))

end DGNerveChainSanity

end InfinityCat
