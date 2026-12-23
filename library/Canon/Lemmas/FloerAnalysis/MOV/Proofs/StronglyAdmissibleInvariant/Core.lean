/-
Strong admissibility for one Spin^c structure follows bends, so it is an invariant property.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.Topology.CircleLog

/-!
# Strong admissibility under bends

A map to the circle which is dual to a periodic domain of the diagram at a bend is dual to a
periodic domain of the diagram at the side: the two surfaces agree off the core of the chart, a
ball, on which the map has a real lift, so the lifts on the one surface give lifts on the other,
and these extend over the centre.  The Chern pairings agree as the map is the same, and the
domains have the same values.  So strong admissibility for one class follows bends, and with
partners and carrying it is an invariant property of stages, through which stages are joined.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Manifold3 HeegaardFloer.HasChernPairing

/-- Duality does not depend on the names of the indices. -/
theorem isDual_reindex {M : Type} [TopologicalSpace M] {n m : ℕ} (h : n = m) {H₁ H₂ : Set M}
    {α β : Fin m → Circle → M} {φ : M → ℤ} {θ : M → ℂ}
    (hd : IsDual H₁ H₂ (fun i => α (Fin.cast h i)) (fun i => β (Fin.cast h i)) φ θ) :
    IsDual H₁ H₂ α β φ θ := by
  subst h
  exact hd

namespace Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}

/-- The surface of a stage is where the closure and the complement of its side meet. -/
theorem closure_inter_compl (A : Stage M) : closure A.side ∩ A.sideᶜ = range A.map := by
  rw [A.placed.range_eq, A.isOpen_side.frontier_eq]
  rfl

end Stage

end FloerAnalysis.MOV

end
