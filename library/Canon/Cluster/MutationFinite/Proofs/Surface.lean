import Canon.Cluster.MutationFinite.Statements
import Canon.Lemmas.Cluster.MutationFinite.SideLabelling
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic

/-!
# Quivers of triangulated surfaces have finite mutation class: proof

The signed adjacency matrix of a triangulation has a block decomposition, block decompositions
survive mutations, and they bound the entries by two.  The number of arcs is the number of edges
less the number of boundary edges, and both are invariants of the surface.
-/

namespace Cluster

universe u v

/-- The ideal triangulations of a bordered surface with marked points have equally many arcs,
their signed adjacency matrices are skew-symmetric, and each of these has a finite mutation class.

Route: Fomin, Shapiro and Thurston deduce Corollary 12.2 from the bound two on the entries of all
matrices of the class, which rests on their Proposition 12.3 (flips realise the mutations). Such a
bound makes a class finite, `Cluster.Quiv.BoundedTwo.isMutationFinite`. Here it comes from Theorem
13.3, first half, as `Surface.IdealTriangulation.decomposable_signedAdjacency`: block decompositions
survive mutations, `Cluster.Quiv.Decomposable.mutate`, and bound the entries,
`Cluster.Quiv.Decomposable.boundedTwo`. The arcs are counted by the Euler characteristic and the
boundary components, `Surface.IdealTriangulation.card_edges_eq_card_edges`.

Departures: the closure under mutation is a check of the finitely many ways in which blocks meet at
a vertex, `Cluster.Quiv.singleOK_eq_true` and `Cluster.Quiv.pairOK_eq_true`, so no flips and no
tagged triangulations are used. -/
theorem isMutationFinite_signedAdjacency_proved {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
    [Fact (Module.finrank ℝ E = 2)] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold 𝓜 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (o : Manifold.Orientation 𝓜 S) (M : Finset S) (_hM : MarkedSurface.IsBordered o M)
    {F : Type u} {A : Type v} [Fintype F] [DecidableEq A]
    (T : Surface.PuncturedIdealTriangulation S (M : Set S) F A) :
    Finite T.Arc ∧
      (∀ {F' : Type u} {A' : Type v}
          (T' : Surface.PuncturedIdealTriangulation S (M : Set S) F' A'),
        Nat.card T'.Arc = Nat.card T.Arc) ∧
      T.signedAdjacency.transpose = -T.signedAdjacency ∧
      IsMutationFinite T.signedAdjacency := by
  have : Finite A := Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨(f, k), h⟩
  have : Finite T.Arc := inferInstanceAs (Finite {e : A // ¬ _})
  have hd := T.toIdealTriangulation.decomposable_signedAdjacency
  refine ⟨inferInstance, fun {F' A'} T' => ?_, Matrix.ext fun i j => hd.skew i j,
    (Quiv.Decomposable.boundedTwo hd).isMutationFinite⟩
  have h := T.toIdealTriangulation.card_edges_eq_add
  have h' := T'.toIdealTriangulation.card_edges_eq_add
  have hb := T.toIdealTriangulation.card_connectedComponents_boundary
  have hb' := T'.toIdealTriangulation.card_connectedComponents_boundary
  have he := T.toIdealTriangulation.card_edges_eq_card_edges T'.toIdealTriangulation
  change Nat.card {e : A' // ¬ T'.toIdealTriangulation.IsBoundaryEdge e} =
    Nat.card {e : A // ¬ T.toIdealTriangulation.IsBoundaryEdge e}
  omega

end Cluster
