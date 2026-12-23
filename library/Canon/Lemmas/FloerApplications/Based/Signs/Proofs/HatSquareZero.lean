/-
Lemmas only: the signed hat differential squares to zero at generic paths.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquare
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.EndDirections

/-!
# The square of the signed hat differential on admissible diagrams

The discs of a path regular for the hat complex have the end directions, so for every system of
orientations the signed hat differential of an admissible based diagram squares to zero there;
such paths are generic.

## Main results

* `FarFloer.Based.hasHatSquareZero`: generic paths square to zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Based

/-- **The signed hat differential of an admissible based diagram squares to zero** at generic
paths, for every system of orientations. -/
theorem hasHatSquareZero {D : BasedDiagram} (hD : D.IsAdmissible) : HasHatSquareZero D := by
  intro A
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (A.holdsForGenericPath_isHatRegular Orientation.two_lt_four
      Orientation.four_ne_top).and_isPath fun J hJ o => ?_
  exact hatSigned_comp_self_eq_zero A T Orientation.two_lt_four Orientation.four_ne_top hJ.2 hJ.1
    hD o fun x v χ => Signs.hasEndDirections D A 4 J Orientation.two_lt_four
      Orientation.four_ne_top hJ.2 hJ.1 N e T _ (fun _ hK => hK) o x v χ

end FarFloer.Based

end
