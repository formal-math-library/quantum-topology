/-
Existence of admissible diagrams of knots and three-manifolds, and the moves that connect them.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.Manifold3.KnotDiagram

/-!
# Moves connect pointed diagrams

Admissible doubly pointed diagrams of a null-homologous knot exist, and any two are joined by
admissible moves; so are admissible singly pointed diagrams of a three-manifold.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- Let `Y` be a closed connected oriented smooth three-manifold.  An oriented null-homologous
smooth knot `K` in `Y` has a doubly pointed diagram that is admissible, every non-zero periodic
domain which vanishes at `w` taking both signs, and any two of them are related, up to
orientation-preserving diffeomorphisms of pointed diagrams, by a finite sequence of isotopies and
handleslides avoiding `w` and `z`, stabilisations and destabilisations, all through admissible
diagrams.  The same holds for the singly pointed diagrams of `Y`,
with moves that avoid `w`.

Catalogue: qt-thm-w-step-floer-moves-connect-pointed-diagrams
Convention: diagrams have at least one circle in each family, so genus zero is excluded (HD p.33: g > 0; KI p.8: μ is a circle); the knot is parametrised and leaves the handlebody of the lower circles at `w`; diffeomorphisms may also occur between the moves. -/
theorem moves_connect_pointed_diagrams {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ K : Knot.Link (𝓡 3) Y 1, K.IsNullHomologous →
      (∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
        D.k = 1 ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible) ∧
      ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
        D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf o z K → D'.IsKnotDiagramOf o z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (Set.range z) D' (Set.range z')) ∧
    (∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible) ∧
    ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅ := sorry

end FloerAnalysis
