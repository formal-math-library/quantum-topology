import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassOrbits
import Canon.CobordismSingularities.Structured.Proofs.Collar.OrbitInvariance
import Canon.CobordismSingularities.Structured.Proofs.Descent.Orbits

/-!
# The collar square on orbits

The orbits of configurations and the simplices of a space with rotations, and those of the
configurations without wall, which include into them, are the sources of the collar square.

## Main definitions

* `CobordismSingularities.Collar.configOrbitsWith`, `lowerOrbitsWith`: the orbits with a space
  with rotations, and `lowerOrbitsIncl` between them.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)} (hX : IsRotationStable X)
  (S : SSet.{0}) [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]

/-- The orbits of configurations and simplices of `S`. -/
abbrev configOrbitsWith : Local.Diagram n :=
  letI := configModObj hX
  haveI := configIsModHom hX
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (configSub X).toDiagram S

/-- The orbits of configurations without wall and simplices of `S`. -/
abbrev lowerOrbitsWith : Local.Diagram n :=
  letI := lowerModObj hX
  haveI := lowerIsModHom hX
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (lowerSub (X := X)).toDiagram S

/-- The configurations without wall are configurations. -/
theorem lowerSub_le_configSub : lowerSub X ≤ configSub X := fun _ _ _ h => h.1

/-- The orbits without wall, in all orbits. -/
def lowerOrbitsIncl : lowerOrbitsWith hX S ⟶ configOrbitsWith hX S :=
  letI := lowerModObj hX
  letI := configModObj hX
  haveI := lowerIsModHom hX
  haveI := configIsModHom hX
  haveI := lowerInclusionIsModHom hX lowerSub_le_configSub
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (𝟙 S) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (Local.Sub.homOfLE lowerSub_le_configSub) (𝟙 S)

end CobordismSingularities.Collar
