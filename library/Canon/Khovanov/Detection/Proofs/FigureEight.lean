/-
Proof of the detection of the figure-eight knot by Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.FigureEightFromKnotFloer
import Canon.Khovanov.Detection.Statements

/-!
# Khovanov homology detects the figure-eight knot

A knot with the Khovanov homology of the figure-eight knot has the rank and the Conway coefficient
of one of the three fibred knots of genus one, and the Jones polynomial singles out the figure-eight
knot.

## Main results

* `KhovanovB.isotopic_figureEight_of_homology_proved`
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram

/-- **Khovanov homology detects the figure-eight knot.**

Route: in place of the spectral sequence of the published proof, from reduced Khovanov to knot Floer
homology over the rationals, there is the inequality of ranks over two elements
(`FarFloer.KhovanovRank.finrank_hat_le_finrank_reducedHomology`), built on grid diagrams.  The Euler
characteristic of knot Floer homology is `KnotFloer.exists_classes`, its symmetry
`FloerAnalysis.Grid.levelRank_neg_of_isHatKnotComplex`.  In place of the detection of the genus
there is a level from the genus on that carries classes
(`FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology`), which by
`KnotFloer.eq_one_and_levelRank_eq_one` is one, of rank one.  Fibredness:
`FarFloer.FibredDetection.isFibreSurface_of_levelRank_le_one`; the classification of fibred knots
of genus one: `Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight`.

Departures: Khovanov homology gives the Jones polynomial (`KhovanovB.jones_eq_of_homology`), hence
the `z ^ 2` coefficient of the Conway polynomial (`KhovanovB.conway_coeff_two_eq`).  It leaves genus
one alone and excludes the unknot and the trefoils, so that the detection of these knots, the level
below the genus (Baldwin and Vela-Vick) and the part of the published proof on strongly
quasipositive knots of genus two, with `τ` and `s`, are not used. -/
theorem isotopic_figureEight_of_homology_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.figureEight.toSphere) ∧
      ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.figureEight.toSphere →
        (∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
          Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.figureEight.toSphere :=
  ⟨PD.exists_isDiagramOfSphere_link K, PD.exists_isDiagramOfSphere_link _,
    fun _ _ _ _ hD hD' h => isotopic_figureEight_of_knotFloer hD hD' h⟩

end KhovanovB
