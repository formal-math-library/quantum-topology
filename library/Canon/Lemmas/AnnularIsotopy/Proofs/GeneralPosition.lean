/-
Every annular Temperley–Lieb tangle is isotopic to one that is read as a word of cups and caps.
-/
import Canon.Lemmas.AnnularIsotopy.Proofs.WordReading

/-!
# Annular Temperley–Lieb tangles in general position

An isotopy of the annulus that fixes both rectangles brings every annular Temperley–Lieb tangle into
general position, in which it is read from top to bottom as a word of cups and caps.  So the words,
up to their moves, are the annular Temperley–Lieb tangles up to isotopy.

All isotopies move the points of the tangle on vertical lines.  The first one makes the strings
beside the hole steep, the second one the other horizontal points of the tangle non-degenerate, and
the third one moves them to different heights.

## Main result

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_isIsotopic_realizes`
-/

open PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

/-- **Every annular Temperley–Lieb tangle is isotopic to one that realizes a word.** -/
theorem GeometricTangle.exists_isIsotopic_realizes {a b : AnnularTL.ShadedObj}
    (T : GeometricTangle a b) :
    ∃ (T' : GeometricTangle a b) (w : AnnularTLTangle a b), T.IsIsotopic T' ∧ T'.Realizes w := by
  obtain ⟨T₁, h₁, hT₁⟩ := T.exists_isIsotopic_steep_beside
  obtain ⟨T₂, h₂, hT₂, hturn₂⟩ := exists_isIsotopic_turning hT₁
  obtain ⟨T₃, h₃, hT₃, hturn₃, hinj⟩ := exists_isIsotopic_heights hT₂ hturn₂
  obtain ⟨w, hw⟩ := T₃.exists_realizes_of_isTurningAt hT₃ hturn₃ hinj
  exact ⟨T₃, w, Examples.isIsotopic_trans (Examples.isIsotopic_trans h₁ h₂) h₃, hw⟩

end ComparisonTheorems.AnnularIsotopy
