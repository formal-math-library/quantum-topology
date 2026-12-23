/-
The cube of resolutions of the mirror of a diagram of a link.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeAssembly
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeSystemExists
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.Exists
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs

/-!
# State cubes of mirrors

One nice admissible Heegaard code with a strip at every crossing of a larger diagram carries the
double covers of all its resolutions, so the mirror of every marked diagram has a state cube.

## Main results

* `HeegaardFloer.hasStateCube_mirror`.
-/

open Set Metric Manifold3 Diagram HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

universe u

/-- The mirror of every marked diagram of a link has a complex over states for the link. -/
theorem hasStateCube_mirror {n : ℕ}
    (L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L₀) (p : D.mirror.Edge) :
    BDC.HasStateCube.{u} D.mirror p L₀.carrier :=
  BDC.hasStateCube_mirror_of_carriesResolutions BDC.moveInputs BDC.countsPolygons_of_nice
    BDC.areJoinedByAdmissibleMoves
    (fun E hl _ hpos => by
      have : Nonempty E.Crossing := ⟨⟨0, hpos⟩⟩
      obtain ⟨C⟩ := BDC.exists_cubeSystem hl E.isPlanar
      exact BDC.exists_carriesResolutions_of_cubeSystem C)
    L₀ D o hD p

end HeegaardFloer

end
