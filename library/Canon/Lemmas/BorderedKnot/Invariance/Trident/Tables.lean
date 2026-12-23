/-
The finite computations for a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Frame

/-!
# The tables of a trident

The defect of the corrected bijection is even in the window, and a few facts hold about the data
of the generators.  All of them are finite computations.

## Main results

* `BorderedKnot.TridentWindow.isEven_defectNone`, `BorderedKnot.TridentWindow.isEven_defectLetter`:
  the defect in the window.
-/

namespace BorderedKnot.TridentWindow

open DDWindow

/-- The defect without input is even. -/
theorem isEven_defectNone : ∀ p u s : Bool, ∀ g ∈ codes false, ∀ g' ∈ codes false,
    isEven (defectNone p u s g g') = true := by
  decide +kernel

/-- The defect on a letter of the strand is even. -/
theorem isEven_defectLetter : ∀ p u s : Bool, ∀ vb ∈ [(1, false), (2, false), (2, true)],
    ∀ g ∈ codes false, ∀ g' ∈ codes false, isEven (defectLetter p u s vb.1 vb.2 g g') = true := by
  decide +kernel

/-- The data of the correction fit. -/
theorem fitsData_perturb : ∀ p u s : Bool, ∀ g ∈ codes false, ∀ g' ∈ codes false,
    g.1 = sourceCorner p u → g'.1 = targetCorner p u →
      aboveBits false g.2 = aboveBits false g'.2 →
        fitsData 3 (upOut u s) (bottom false g) (bottom false g') (hWeights u) (hGens u) =
          true := by
  decide +kernel

/-- The corner and the state above determine the data. -/
theorem eq_of_corner_of_above : ∀ g ∈ codes false, ∀ g' ∈ codes false,
    g.1 = g'.1 → aboveBits false g.2 = aboveBits false g'.2 → g = g' := by
  decide +kernel

/-- A state above has a corner over it unless north or west lacks its interval. -/
theorem exists_code : ∀ y ∈ allBits 2, ∀ q ∈ [Corner.north, .south, .west, .east],
    (q = .north → bit y 1 = true) → (q = .west → bit y 0 = true) →
      ∃ d ∈ codes false, d.1 = q ∧ aboveBits false d.2 = y := by
  decide +kernel

/-- A state between the rows has one interval more than the state above. -/
theorem count_above : ∀ g ∈ codes false, count 3 g.2 0 = count 1 (aboveBits false g.2) 0 + 1 := by
  decide +kernel

/-- Below equal corners the intervals of the window depend on the ones above alike. -/
theorem count_bottom : ∀ g ∈ codes false, ∀ g' ∈ codes false, g.1 = g'.1 →
    ∀ r ∈ [1, 2, 3], count 3 (bottom false g) r + count 1 (aboveBits false g'.2) 1 =
      count 3 (bottom false g') r + count 1 (aboveBits false g.2) 1 := by
  decide +kernel

/-- North and west need their intervals above. -/
theorem corner_bits : ∀ g ∈ codes false, (g.1 = .north → bit (aboveBits false g.2) 1 = true) ∧
    (g.1 = .west → bit (aboveBits false g.2) 0 = true) := by
  decide +kernel

/-- The ends of the window below the corners of a correction. -/
theorem bit_bottom : ∀ g ∈ codes false,
    ((g.1 = .north ∨ g.1 = .east ∧ bit (aboveBits false g.2) 1 = false) →
      bit (bottom false g) 3 = false) ∧
    ((g.1 = .west ∨ g.1 = .south ∧ bit (aboveBits false g.2) 0 = false) →
      bit (bottom false g) 0 = false) := by
  decide +kernel

/-- The two pairs of corners of a correction. -/
theorem correction_corners : ∀ p u : Bool,
    if u then (sourceCorner p u = .north ∧ targetCorner p u = .east ∨
        sourceCorner p u = .east ∧ targetCorner p u = .north)
      else (sourceCorner p u = .south ∧ targetCorner p u = .west ∨
        sourceCorner p u = .west ∧ targetCorner p u = .south) := by
  decide +kernel

end BorderedKnot.TridentWindow
