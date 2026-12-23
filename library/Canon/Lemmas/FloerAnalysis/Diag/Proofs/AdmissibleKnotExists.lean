/-
Every null-homologous knot has an admissible doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PositiveGenusKnotFlow
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SphereKnotDiagram

/-!
# Admissible doubly pointed diagrams exist

Every null-homologous knot in a closed connected oriented three-manifold is carried by a flow of
positive genus, whose nice diagram is an admissible doubly pointed diagram of the knot.  In the
three-sphere the diagram comes with the data from which τ is read.

## Main results

* `FloerAnalysis.Diag.exists_isKnotDiagramOf_isAdmissible`.
* `FloerAnalysis.Diag.exists_tauData`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon

/-- **Admissible doubly pointed diagrams exist.** A null-homologous knot in a closed connected
oriented three-manifold has a doubly pointed diagram, with at least one circle of each kind,
which is admissible. -/
theorem exists_isKnotDiagramOf_isAdmissible {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1)
    (hK : K.IsNullHomologous) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF, hg⟩ := exists_heegaardFlow_carriesKnot_genus_pos N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  obtain ⟨D, z, hk, -, hd, hA⟩ := exists_isKnotDiagramOf_of_carriesKnot o Φ K hK hF hg
  exact ⟨D, z, hk, hd, hA⟩

/-- Every knot in the three-sphere has an admissible doubly pointed diagram which is a diagram of
it for the knot-filtered complex and has analytic data. -/
theorem exists_tauData (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K ∧ D.IsAdmissible ∧
      (∀ i, HeegaardFloer.IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper)
        (D.w i) (z i) K) ∧ Nonempty (AnalyticData D) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph
    (Manifold.sphereOrientation 3)
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF, hg⟩ := exists_heegaardFlow_carriesKnot_genus_pos N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  obtain ⟨D, z, hk, -, hd, hA, hτ, hdata⟩ := exists_tauData_of_carriesKnot Φ K hF hg
  exact ⟨D, z, hk, hd, hA, hτ, hdata⟩

end FloerAnalysis.Diag

end
