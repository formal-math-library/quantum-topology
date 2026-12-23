/-
The tensor data of the triangulation family of a decoration.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Renumbered

/-!
# The tensor data of the triangulation family of a decoration

* `DefectTQFT.OrbifoldLabels.Decoration.tensorData`: disjoint union and the empty triangulation.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT.OrbifoldLabels.Decoration

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D} (Δ : A.Decoration)

/-- Disjoint union of triangulations and the empty triangulation, for the family of a
decoration. -/
def tensorData : Δ.family.TensorData where
  unit := unitState
  tensor t u := t.sum u
  εIso := Δ.unitIso
  μIso := Δ.unionIso
  triangulates_unit := Δ.triangulates_unit
  triangulates_tensor := Δ.triangulates_tensor
  triangulates_associator := Δ.triangulates_associator
  triangulates_leftUnitor := Δ.triangulates_leftUnitor
  triangulates_rightUnitor := Δ.triangulates_rightUnitor

end DefectTQFT.OrbifoldLabels.Decoration

end
