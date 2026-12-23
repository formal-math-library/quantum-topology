import Canon.CobordismLow.Structured.Proofs.Assembly.BaseCases
import Canon.CobordismLow.Structured.Proofs.Assembly.CellularBase
import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.Lemmas.CobordismLow.CW.Induction

/-!
# Locality of the comparison of frames and fields over a CW complex

For a principal bundle over a Hausdorff CW complex, the map from the orbits of framed bordisms and
points to the bordisms with fields of classes is local, as soon as the bordisms over two open
parts of a subset include locally in those over the subset.  Over a finite subcomplex this is an
induction over its cells from the empty set and the contractible sets with a section.

## Main results

* `CobordismLow.isLocal_overMap_cellUnion`: the comparison over a finite subcomplex.
* `CobordismLow.isLocal_frameFieldMap_of_excision`: the comparison over the complex.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set Canon.Bordism Topology

open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
  (hex : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
    Local.IsLocal (Local.Sub.homOfLE
      (valuesOver_cover_le (π := π) (hπ := h.map_smul) U V T)))

include hex in
/-- The comparison is local over every finite subcomplex. -/
theorem isLocal_overMap_cellUnion {S : Finset (Σ m, cell (univ : Set X) m)}
    (hS : IsClosedCells S) : Local.IsLocal (overMap π h.map_smul (cellUnion S)) := by
  refine cellUnion_induction (Q := fun T => Local.IsLocal (overMap π h.map_smul T)) h ?_ ?_ ?_ ?_ hS
  · exact isLocal_overMap_empty h.map_smul
  · exact fun T hT hsec => isLocal_overMap_of_contractible h hT hsec
  · intro T U V hU hV hT hTU hTV hTUV
    rw [inter_comm] at hTU hTV hTUV
    exact isLocal_overMap_cover h hU hV hT hTU hTV hTUV (hex T U V hU hV hT)
  · intro A V hAV L hLc hL hV h₀ h₁ hA hl
    exact isLocal_overMap_of_deformation h hAV hLc hL hV h₀ h₁ hA hl

include hex in
/-- **Locality over a CW complex.** The map from the orbits of framed bordisms and points to the
bordisms with fields of classes is local when excision holds over the base. -/
theorem isLocal_frameFieldMap_of_excision : Local.IsLocal (frameFieldMap (n := n) P) :=
  isLocal_frameFieldMap_of_cellUnion h fun _ hS => isLocal_overMap_cellUnion h hex hS

end CobordismLow
