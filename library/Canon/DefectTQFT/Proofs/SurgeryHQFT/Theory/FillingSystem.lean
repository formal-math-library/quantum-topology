/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.Lemmas.HQFT.StateSum.Filling

/-!
# The system of tetrahedra of a filling

## Main definitions

* `DefectTQFT.SurgeryHQFT.fillingSystem`: the tetrahedra of a triangulated filling, glued along
  their faces.
* `DefectTQFT.SurgeryHQFT.fillingTet`: the simplices of the triangulation that they are.
-/

open AlgebraicTopology HQFT HQFT.StateSum
open scoped Manifold

universe v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}
  {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀}
  {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

/-- The system of a filling. -/
def fillingSystem : TetraSystem W.W ((𝓡∂ 3).boundary W.W) :=
  TetraSystem.ofTriangulation F.T F.sign F.isFundamentalCycle.2.1

/-- The tetrahedra of the system of a filling. -/
def fillingTet (t : Fin (fillingSystem F).card) : F.T.Simplex 3 :=
  (Fintype.equivFin (F.T.Simplex 3)).symm t

end DefectTQFT.SurgeryHQFT

end
