import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapOrbits
import Canon.HigherCat.SingularCompHom
import Canon.Topology.RotationGroup

/-!
# The rotations of the plane, in short names

The orthogonal group of the plane and its subgroup of rotations, the matrices of determinant one,
in short names for the proofs about oriented surfaces.

## Main definitions

* `CobordismProgram.Oriented.O₂`, `CobordismProgram.Oriented.SO₂`: the two groups.
-/

namespace CobordismProgram.Oriented

/-- The orthogonal group of the plane, in a short name for the proofs about oriented caps. -/
abbrev O₂ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.orthogonalGroup (Fin 2) ℝ

/-- The rotation group of the plane, in a short name for the proofs about oriented caps. -/
abbrev SO₂ : Subgroup O₂ := Matrix.rotationGroup 2

end CobordismProgram.Oriented
