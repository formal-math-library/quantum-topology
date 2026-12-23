import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Deformation
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ExcisionOver
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Exhaust
import Canon.Lemmas.CobordismLow.CW.Induction

/-!
# Classes of labelled bordisms given at points, with structure

For a principal bundle of the orthogonal group over a Hausdorff CW complex and a condition on
labelled frames which rotations keep and which is open at points, the orbits of the labelled
bordisms satisfying it and the points map locally to the bordisms with classes satisfying it.

## Main results

* `CobordismProgram.isLocal_classWholeMap`: the general statement.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismGeneral
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n : ℕ} {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] {π : C(P, X)}
  {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))

/-- The comparison is local over every finite subcomplex. -/
theorem isLocal_classOverMap_cellUnion
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    {S : Finset (Σ m, cell (univ : Set X) m)} (hS : IsClosedCells S) :
    Local.IsLocal (classOverMap h.map_smul hR hF hC (cellUnion S)) := by
  refine cellUnion_induction
    (Q := fun T ↦ Local.IsLocal (classOverMap h.map_smul hR hF hC T)) h ?_ ?_ ?_ ?_ hS
  · exact isLocal_classOverMap_empty hR hF hC h.map_smul
  · exact fun T hT hsec ↦ isLocal_classOverMap_of_contractible hR hF hC T h hT hsec
  · intro T U V hU hV hT hTU hTV hTUV
    rw [inter_comm] at hTU hTV hTUV
    exact isLocal_classOverMap_cover h.map_smul hR hF hC h hU hV hT hTU hTV hTUV
      (isLocal_classesOverSub_cover_le hC h.map_smul hU hV hT)
  · intro A V hAV H hHc hH hV h₀ h₁ hA hl
    exact isLocal_classOverMap_of_deformation hR hF hC h hAV hHc hH hV h₀ h₁ hA hl

/-- **A class given at points, with structure.** For a principal bundle over a CW complex the
orbits of the labelled bordisms satisfying a stable open condition and the points map locally to
the bordisms with classes satisfying it. -/
theorem isLocal_classWholeMap (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) :
    Local.IsLocal (classWholeMap (P := P) hR hF hC) :=
  isLocal_classWholeMap_of_cellUnion h.map_smul hR hF hC h fun _ hS ↦
    isLocal_classOverMap_cellUnion hR hF hC h hS

end CobordismProgram
