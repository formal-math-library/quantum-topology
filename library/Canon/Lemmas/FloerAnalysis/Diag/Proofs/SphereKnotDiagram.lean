/-
Doubly pointed diagrams of knots in the three-sphere with their analytic data.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.TauData
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotDiagramExists
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The data of τ for knots in the three-sphere

Every knot in a simply connected manifold is null-homologous.  So a flow of positive genus on the
three-sphere which carries a knot gives the data that τ is read from: an admissible doubly pointed
diagram of the knot, which is one for the knot-filtered complex, with analytic data.

## Main results

* `FloerAnalysis.Diag.exists_tauData_of_carriesKnot`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon

/-- A knot in a simply connected manifold is null-homologous. -/
theorem isNullHomologous_of_simplyConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
    (K : Knot.Link I M 1) : K.IsNullHomologous := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop) = 1 :=
    Subsingleton.elim _ _
  rw [Knot.Link.IsNullHomologous, h, map_one]

/-- A flow of positive genus on the three-sphere which carries a knot gives an admissible doubly
pointed diagram of the knot, of the genus of the flow, which is a diagram of the knot for the
knot-filtered complex and has analytic data. -/
theorem exists_tauData_of_carriesKnot {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {F : HeegaardFlow N}
    (hF : F.toLinearZeroFlow.CarriesKnot ((K.mapDiffeo Φ.symm).toCircle 0))
    (hg : 0 < (F.zeros 1).card) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.genus = (F.zeros 1).card ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K ∧ D.IsAdmissible ∧
      (∀ i, HeegaardFloer.IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper)
        (D.w i) (z i) K) ∧ Nonempty (AnalyticData D) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨D, z, hk, hg', hd, hA⟩ := exists_isKnotDiagramOf_of_carriesKnot
    (Manifold.sphereOrientation 3) Φ K (isNullHomologous_of_simplyConnectedSpace K) hF hg
  exact ⟨D, z, hk, hg', hd, hA, isKnotFilteredDiagram_of_isKnotDiagramOf D hk hd,
    nonempty_analyticData D⟩

end FloerAnalysis.Diag

end
