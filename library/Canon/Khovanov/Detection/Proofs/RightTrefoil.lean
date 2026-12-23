/-
Proof of the detection of the right-handed trefoil by Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.FromKnotFloer
import Canon.Khovanov.Detection.Statements

/-!
# Khovanov homology detects the right-handed trefoil

A knot with the Khovanov homology of a trefoil has the rank and the Conway coefficient of one of the
three fibred knots of genus one; the Jones polynomial and one bidegree single out this trefoil.

## Main results

* `KhovanovB.isotopic_rightTrefoil_of_homology_proved`
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram

/-- **Khovanov homology detects the right-handed trefoil.**

Route: a departure from the published proof. There a spectral sequence of Kronheimer and Mrowka
bounds the rank of instanton homology by that of reduced Khovanov homology, instanton knot homology
detects the genus and fibred knots, and it does not vanish in the degree next to the top (by contact
invariants and a bypass triangle), which forces genus one; none of this is used. Here:
* over two elements homology has twice the dimension of reduced homology
  (`KhovanovB.finrank_directSum_homology_eq_two_mul`), so universal coefficients are not needed;
* the rank inequality is that with hat grid homology
  (`FarFloer.KhovanovRank.finrank_hat_le_finrank_reducedHomology`);
* a level from the genus on carries classes
  (`FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology`), and as the Jones polynomial
  gives the Conway coefficient `1` (`KhovanovB.conway_coeff_two_eq`), this level is one and has rank
  one (`KnotFloer.eq_one_and_levelRank_eq_one`), in place of the degree next to the top;
* so the knot is fibred of genus one
  (`FarFloer.FibredDetection.isFibreSurface_of_levelRank_le_one`), a trefoil or the figure-eight
  knot (`Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight`), and the Jones polynomial and one
  bidegree (`KhovanovB.false_of_right_left`) decide. -/
theorem isotopic_rightTrefoil_of_homology_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere) ∧
      ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere →
        (∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.rightTrefoil.toSphere :=
  ⟨PD.exists_isDiagramOfSphere_link K, PD.exists_isDiagramOfSphere_link _,
    fun _ _ _ _ hD hD' h => isotopic_rightTrefoil_of_knotFloer hD hD' h⟩

end KhovanovB
