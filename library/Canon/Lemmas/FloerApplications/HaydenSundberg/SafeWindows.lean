/-
A quick test that a triangle is safe for the sheet of the pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SafeBoxes
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Triangles off the heights of the windows

Most triangles of the runs beside the sheet of the pair stay out of the heights of its four
windows, which a few comparisons of integers show without rounding to hundredths.

## Main results

* `FarFloer.HaydenSundberg.safeTriangle_of_safeQuickB`: the quick test of a triangle is enough.
-/

open Knot.PolygonChain (Point ltB andCase orCase)

namespace FarFloer.HaydenSundberg

/-- For each window, in units of `1/200000`, the heights to which the sheet rises over it and the
range of the sheet there, with the margins. -/
def windowRanges : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [((159398000, 162602000), 29600000, 70400000), ((599398000, 602602000), 109600000, 150400000),
    ((648798000, 651202000), 66200000, 94400000), ((708798000, 711202000), -10400000, 110400000)]

/-- All three values are below the first bound, or none is below the second. -/
def outOfRangeB (a b c lo hi : ℤ) : Bool :=
  orCase (andCase (ltB a lo) (andCase (ltB b lo) (ltB c lo)))
    (andCase (!ltB a hi) (andCase (!ltB b hi) (!ltB c hi)))

/-- The intervals within the windows. -/
def windowPieces : List (((ℤ × ℤ) × ℤ × ℤ) × List SheetPiece) :=
  windowRanges.zip [sheetPieces.take 3, (sheetPieces.drop 3).take 3, (sheetPieces.drop 6).take 3,
    sheetPieces.drop 9]

/-- In each window the triangle is out of the heights or out of the range of the sheet, or else
it passes the test of the intervals within that window. -/
def outsideB (A B C : Point) : List (((ℤ × ℤ) × ℤ × ℤ) × List SheetPiece) → Bool
  | [] => true
  | w :: ws => andCase
      (orCase (outOfRangeB A.2.1 B.2.1 C.2.1 w.1.1.1 w.1.1.2)
        (orCase (outOfRangeB A.1 B.1 C.1 w.1.2.1 w.1.2.2)
          (w.2.all fun P =>
            decide (P.Misses (lowCorner A B C) (highCorner A B C) ∨ P.Slanted A B C))))
      (outsideB A B C ws)

/-- The triangle is safe; the heights and ranges of the windows are tried first. -/
def safeQuickB (A B C : Point) : Bool :=
  orCase
    (andCase (andCase (!ltB A.2.2 (-1400000)) (andCase (!ltB B.2.2 (-1400000))
      (!ltB C.2.2 (-1400000)))) (outsideB A B C windowPieces))
    (decide (SafeTriangle A B C))

/-- A triangle that passes in a window passes at the intervals within it. -/
theorem misses_or_slanted_of_outsideB {A B C : Point} {P : SheetPiece} :
    ∀ {ws : List (((ℤ × ℤ) × ℤ × ℤ) × List SheetPiece)}, outsideB A B C ws = true →
      (∀ w ∈ ws, ∀ P ∈ w.2, w.1.1.1 ≤ 2000 * (P.lo - 1) ∧ 2000 * (P.hi + 1) ≤ w.1.1.2 ∧
        w.1.2.1 ≤ 2000 * (P.below - 200) ∧ 2000 * (P.above + 200) ≤ w.1.2.2) →
      P ∈ ws.flatMap Prod.snd →
      P.Misses (lowCorner A B C) (highCorner A B C) ∨ P.Slanted A B C
  | [], _, _, h => by simp at h
  | v :: ws, h, hb, hP => by
    simp only [outsideB, outOfRangeB, Knot.PolygonChain.orCase_eq, Knot.PolygonChain.andCase_eq,
      Knot.PolygonChain.ltB_eq_decide, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt, List.all_eq_true] at h
    rw [List.flatMap_cons, List.mem_append] at hP
    rcases hP with hP | hP
    · obtain ⟨hy₀, hy₁, hx₀, hx₁⟩ := hb v List.mem_cons_self P hP
      rcases h.1 with (⟨a, b, c⟩ | ⟨a, b, c⟩) | (⟨a, b, c⟩ | ⟨a, b, c⟩) | h₁
      · exact Or.inl (Or.inl (by simp only [highCorner]; omega))
      · exact Or.inl (Or.inr (Or.inl (by simp only [lowCorner]; omega)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [highCorner]; omega)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (by simp only [lowCorner]; omega))))
      · exact h₁ P hP
    · exact misses_or_slanted_of_outsideB h.2 (fun w hw => hb w (List.mem_cons_of_mem _ hw)) hP

/-- **A triangle that passes the quick test is safe.** -/
theorem safeTriangle_of_safeQuickB {A B C : Point} (h : safeQuickB A B C = true) :
    SafeTriangle A B C := by
  have within : ∀ w ∈ windowPieces, ∀ P ∈ w.2, w.1.1.1 ≤ 2000 * (P.lo - 1) ∧
      2000 * (P.hi + 1) ≤ w.1.1.2 ∧ w.1.2.1 ≤ 2000 * (P.below - 200) ∧
      2000 * (P.above + 200) ≤ w.1.2.2 := by
    decide
  have cover : windowPieces.flatMap Prod.snd = sheetPieces := rfl
  simp only [safeQuickB, Knot.PolygonChain.orCase_eq, Knot.PolygonChain.andCase_eq,
    Knot.PolygonChain.ltB_eq_decide, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at h
  rcases h with ⟨⟨za, zb, zc⟩, ho⟩ | h
  · exact Or.inr ⟨by simp only [lowCorner]; omega,
      fun P hP => misses_or_slanted_of_outsideB ho within (cover ▸ hP)⟩
  · exact h

end FarFloer.HaydenSundberg
