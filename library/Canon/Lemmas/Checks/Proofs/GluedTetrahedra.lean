/-
Closed 3-manifolds are triangulated by glued tetrahedra.
-/
import Canon.Lemmas.TuraevViro.ComplexStateSum
import Canon.QuantumHyperbolic.StateSum.Proofs.Hamiltonian

/-!
# Triangulations of closed 3-manifolds

The state sums of Detcherry, Kalfagianni and Yang are computed from a triangulation, and by Moise's
theorem no 3-manifold is without one.  The triangulations of the library, by glued tetrahedra, do
exist on every closed 3-manifold, orientable or not.

## Main results

* `Checks.GluedTetrahedra.exists_isQuasiRegular`: a triangulation without ideal vertices by embedded
  tetrahedra.
-/

namespace Checks.GluedTetrahedra

open _root_.TuraevViro QuantumHyperbolic SpineCalculus

/-- **Every closed 3-manifold is glued from tetrahedra.**  No vertex is ideal, and each tetrahedron
is embedded. -/
theorem exists_isQuasiRegular {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) : ∃ T : GluedTetrahedra M, T.IsQuasiRegular := by
  classical
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨{ emptyTriangulation with homeo := emptyTriangulation.homeo.trans .empty },
      fun t => Empty.elim t, fun t => Empty.elim t⟩
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  have hL : IsTameLink (∅ : Set M) := ⟨0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
  obtain ⟨W, P, -, hfin, -⟩ := hL.exists_isLinkEdges fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  have hT : ∀ t, t ∈ hfin.toFinset.filter (fun t => t.card = 4) ↔ t ∈ W.faces ∧ t.card = 4 :=
    fun t => by simp
  obtain ⟨htri, hconn, hfan, -⟩ := exists_tetrahedronLinks hT hfin
  obtain ⟨G, hG, v, -, -, -, -, -, hpt, -⟩ := exists_gluedTetrahedra P hT htri hconn hfan
  exact ⟨G, isQuasiRegular_of_weight hG hpt⟩

end Checks.GluedTetrahedra
