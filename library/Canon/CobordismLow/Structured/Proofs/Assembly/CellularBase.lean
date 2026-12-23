import Canon.CobordismLow.Structured.Proofs.Assembly.Exhaust
import Canon.CobordismLow.Structured.Proofs.Assembly.OverBase

/-!
# The comparison over a CW complex, from its finite subcomplexes

Over a Hausdorff CW complex every compact set lies in a finite subcomplex, and the bordisms with
base points in finite subcomplexes model all bordisms.  So the comparison of orbits of frames and
bordisms with fields of classes is local as soon as it is over every finite subcomplex.

## Main results

* `CobordismLow.isLocal_frameFieldMap_of_cellUnion`: locality over the whole of a CW complex.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon Canon.Bordism Topology

open Topology.RelCWComplex (cell)

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}
  {hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p}

/-- **Exhaustion by finite subcomplexes.** The comparison is local when it is local over every
finite subcomplex. -/
theorem isLocal_frameFieldMap_of_cellUnion
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    (hloc : ∀ S : Finset (Σ m, cell (Set.univ : Set X) m), IsClosedCells S →
      Local.IsLocal (overMap π hπ (cellUnion S))) :
    Local.IsLocal (frameFieldMap (n := n) P) := by
  classical
  let _ : SemilatticeInf {S : Finset (Σ m, cell (Set.univ : Set X) m) // IsClosedCells S} :=
    Subtype.semilatticeInf fun {_ _} hS hT => hS.inter hT
  have : Nonempty {S : Finset (Σ m, cell (Set.univ : Set X) m) // IsClosedCells S} :=
    ⟨⟨∅, fun _ he => absurd he (Finset.notMem_empty _)⟩⟩
  refine isLocal_frameFieldMap_of_family h
    (fun S : {S : Finset (Σ m, cell (Set.univ : Set X) m) // IsClosedCells S} => cellUnion S.1)
    (fun S T hST => cellUnion_mono hST) (fun S T => (cellUnion_inter S.1 T.1).symm.subset)
    (fun S T => ?_) (fun K hK => ?_) (fun S => hloc S.1 S.2)
    (Tower.isLocal_finiteSubι (classBase π hπ))
  · obtain ⟨R, hR, hsub⟩ := exists_isClosedCells_superset (S.1 ∪ T.1)
    exact ⟨⟨R, hR⟩, (cellUnion_mono Finset.subset_union_left).trans hsub,
      (cellUnion_mono Finset.subset_union_right).trans hsub⟩
  · obtain ⟨S, hS, hKS⟩ := exists_isClosedCells_of_isCompact hK (Set.subset_univ K)
    exact ⟨⟨S, hS⟩, hKS⟩

end CobordismLow
