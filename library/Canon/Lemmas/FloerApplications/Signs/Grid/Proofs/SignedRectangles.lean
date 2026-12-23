/-
Lemmas only: the torus diagram of a grid counts signed rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.TorusSquare
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEndDiagram
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible

/-!
# Signed rectangles

The torus diagram of a grid is admissible and graded by the Maslov grading of states, so on
generic paths the signed broken pairs between different generators cancel, and it counts signed
rectangles.

## Main results

* `FarFloer.Signs.hasRectangleCounts`: the signed rectangles.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open scoped Manifold ContDiff ENNReal

namespace FarFloer.Signs

/-- **Signed rectangles.**  The torus diagram of every grid counts signed rectangles. -/
theorem hasRectangleCounts {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    HasRectangleCounts G hn :=
  hasRectangleCounts_of_square G hn fun A => by
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hgen := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    have hadm := isAdmissible_torusDiagram G hn
    have hM := maslov_gridGenerators_sub_eq G hn
    exact ⟨hgen.choose, hgen.choose_spec.1, hgen.choose_spec.2.1, fun J hJ o x z χ hxz hμ =>
      ⟨MinusDifferential.finite_brokenPair (A.finite_indexOneDiscs_of_sum (p := 3) (by norm_num)
          ENNReal.ofNat_ne_top (hgen.choose_spec.2.2 J hJ).1 (hgen.choose_spec.2.2 J hJ).2 hadm hM)
          χ,
        finsum_diskSign_mul_eq_zero_of_ne (p := 3) A (fun _ h => h) o (by norm_num)
          ENNReal.ofNat_ne_top (hgen.choose_spec.2.2 J hJ).1 (hgen.choose_spec.2.2 J hJ).2 hadm hM
          hμ hxz⟩⟩

end FarFloer.Signs

end
