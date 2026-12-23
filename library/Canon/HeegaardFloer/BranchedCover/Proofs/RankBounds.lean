/-
Proof of the bounds on the Heegaard Floer rank of a branched double cover.
-/
import Canon.HeegaardFloer.BranchedCover.Proofs.StateCube
import Canon.HeegaardFloer.BranchedCover.Statements

/-!
# The determinant and reduced Khovanov homology bound the Floer rank, proved

The Euler characteristic of the hat homology of the branched double cover is the determinant, and
the rank of the second page of the spectral sequence bounds the rank of the hat homology.

## Main results

* `HeegaardFloer.determinant_le_finrank_isHatHomology_le_finrank_reducedHomology_proved`.
-/

open Set Metric Manifold3 Diagram HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

universe u v

/-- **The determinant and the reduced Khovanov rank bound the Floer rank**, proved.

Route: Ozsváth and Szabó, Corollary 1.2: the determinant is the order of the first homology of the
cover (`BDC.natCard_abelianization_eq_of_isDeterminant`), which is the Euler characteristic of the
hat homology (`BDC.exists_endOrientation_natCard_eq`) and so bounds its rank from below
(`BDC.le_finrank_of_isHatHomology`).  The spectral sequence of Theorem 6.3, which comes from the
complex over all states of the mirror (`hasStateCube_mirror`), and the inequality between the ranks
of its last and its second page (both in `BDC.exists_spectralSequence_of_hasStateCube`) bound it
from above by the reduced Khovanov homology of the mirror, whose rank is that of the diagram
(`BDC.finrank_reducedHomology_mirror`).  Departure: the hat homology is a relation, so its rank is
made well defined by `BDC.finrank_eq_of_isHatHomology_of_isDoubleBranchedCover`. -/
theorem determinant_le_finrank_isHatHomology_le_finrank_reducedHomology_proved {k : ℕ}
    (hk : 1 ≤ k) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (p : D.Edge) :
    (∃ n, Knot.IsDeterminant L n) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.toSphere.carrier) ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.toSphere.carrier →
          (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
          ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module (ZMod 2) V],
            Knot.IsDeterminant L n → IsHatHomology Y V →
              n ≤ Module.finrank (ZMod 2) V ∧
              Module.finrank (ZMod 2) V ≤
                Module.finrank (ZMod 2)
                  (DirectSum (ℤ × ℤ) fun ij =>
                    KhovanovB.reducedHomology (ZMod 2) D o p ij.1 ij.2) :=
  BDC.determinant_le_finrank_le_of_stateCube BDC.moveInputs BDC.countsPolygons_of_nice
    BDC.areJoinedByAdmissibleMoves (fun L D o h p => hasStateCube_mirror L D o h p) hk L D o hD p

end HeegaardFloer

end
