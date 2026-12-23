/-
The boundary of the column at a cut along an interval between two module lines.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape

/-!
# The two lines across the column

A cut along an interval meets the boundary in two points, so that two module lines cross the
column: one down at a quarter, one up at three quarters of it.

## Main definitions

* `DefectTQFT.FRS.stripEnds M N`: the boundary with `M` down and `N` up.
-/

open Set RibbonGraphB

universe u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u}

/-- The places of the two lines across the column. -/
def stripPlaces : Fin 2 → ℝ :=
  ![1 / 4, 3 / 4]

theorem strictMono_stripPlaces : StrictMono stripPlaces := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  norm_num [stripPlaces]

theorem stripPlaces_mem (i : Fin 2) : stripPlaces i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [stripPlaces]

/-- The boundary with `M` down at a quarter and `N` up at three quarters. -/
def stripEnds (M N : C) : Boundary C :=
  placeBoundary strictMono_stripPlaces.injective stripPlaces_mem ![M, N] ![false, true]

theorem isCentred_stripEnds (M N : C) : (stripEnds M N).IsCentred :=
  isCentred_placeBoundary _ _ _ _

theorem mem_stripEnds_iff {M N : C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (stripEnds M N).pts ↔
      a = ((1 / 2, 1 / 4), (1, 0), M, false) ∨ a = ((1 / 2, 3 / 4), (1, 0), N, true) := by
  simp only [stripEnds, placeBoundary, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem colWord_stripEnds (M N : C) : (stripEnds M N).colWord = [(M, false), (N, true)] := by
  rw [stripEnds, colWord_placeBoundary _ _ _ _ strictMono_stripPlaces]
  rfl

end DefectTQFT.FRS

end
