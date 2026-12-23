/-
Proof of the detection of the left-handed trefoil by Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.FromKnotFloer
import Canon.Khovanov.Detection.Statements
import Canon.Lemmas.Khovanov.LeftTrefoilTable

/-!
# Khovanov homology detects the left-handed trefoil

A knot with the Khovanov homology of a trefoil has the rank and the Conway coefficient of one of the
three fibred knots of genus one; the Jones polynomial and one bidegree single out this trefoil.

## Main results

* `KhovanovB.isotopic_leftTrefoil_of_homology_proved`
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram

/-- **Khovanov homology detects the left-handed trefoil.**

Route: a departure from the instanton Floer homology, the contact invariants and the bypass triangle
of the published proof.  Over two elements homology has twice the dimension of reduced homology
(`KhovanovB.finrank_directSum_homology_eq_two_mul`), and universal coefficients are not needed.  For
the spectral sequence to instanton homology there is the rank inequality with hat grid homology
(`FarFloer.KhovanovRank.finrank_hat_le_finrank_reducedHomology`), for the detection of the genus a
level from the genus on that carries classes
(`FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology`), for that of fibred knots
`FarFloer.FibredDetection.isFibreSurface_of_levelRank_le_one`.  The genus is one not because of
classes just below the top level, but by the Conway polynomial, whose coefficient the Jones
polynomial gives (`KhovanovB.conway_coeff_two_eq`, `KnotFloer.eq_one_and_levelRank_eq_one`).  This
leaves a trefoil or the figure-eight knot
(`Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight`), which the same coefficient excludes; one
bidegree tells the trefoils apart (`KhovanovB.false_of_right_left`).  The table is
`KhovanovB.finrank_homology_of_isDiagramOfSphere_leftTrefoil`. -/
theorem isotopic_leftTrefoil_of_homology_proved :
    (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere) ∧
    (∀ (D' : PD) (o' : D'.Orientation),
      D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere → ∀ i j : ℤ,
        Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) =
          if (i, j) ∈ ({(0, -1), (0, -3), (-2, -5), (-2, -7), (-3, -7), (-3, -9)} :
            Finset (ℤ × ℤ)) then 1 else 0) ∧
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧ ∀
        (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere →
        (∀ i j : ℤ,
          Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.leftTrefoil.toSphere :=
  ⟨PD.exists_isDiagramOfSphere_link _, finrank_homology_of_isDiagramOfSphere_leftTrefoil, fun K =>
    ⟨PD.exists_isDiagramOfSphere_link K, fun _ _ _ _ hD hD' h =>
      isotopic_leftTrefoil_of_knotFloer hD hD' h⟩⟩

end KhovanovB
