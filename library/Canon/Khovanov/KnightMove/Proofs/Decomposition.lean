/-
Our formalisation of the Knight Move Conjecture fails in Lean: proof.
-/
import Canon.Khovanov.KnightMove.Statements
import Canon.Lemmas.Khovanov.KnightMoveObstruction
import Canon.Lemmas.Knot.KnightMoveScan.Homology

/-!
# The failure of the Knight Move Conjecture

The homology of the diagram with 38 crossings `Knot.knightMoveDiagram` has no decomposition into
one pawn move and knight moves.
-/

open scoped Manifold

namespace KhovanovB

/-- **Our formalisation of the Knight Move Conjecture fails in Lean** (Manolescu and Marengon): some knot in the 3-sphere has a
diagram, and on none of its diagrams is the rational Khovanov homology, with homological and
quantum grading, isomorphic to the sum of one pawn move and finitely many knight moves.

Route: as in the source, the homology in bidegree `(1, 1)` is not zero
(`Knot.nontrivial_homology_knightMoveDiagram`) while that in `(0, -3)` and `(2, 5)` is zero
(`Knot.subsingleton_homology_knightMoveDiagram`), so the class in `(1, 1)` has no partner
(`KhovanovB.not_isKnightMoveDecomposable_of_isDiagramOfSphere`, which also carries this to every
diagram of the knot by the invariance of Khovanov homology).  Departures: the picture of the
knot is replaced by a code of a diagram with the same crossing number and writhe
(`Knot.knightMoveDiagram`), and the three entries of the table computed with JavaKh-v2 are
proved by a checked scan of Lee's complex one crossing at a time
(`Knot.exists_isSplit_knightMoveLastStage`); no other entry is used. -/
theorem exists_knot_not_isKnightMoveDecomposable_proved :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
          ∀ s : ℤ, ¬ IsKnightMoveDecomposable ℚ s (fun i j => homology ℚ D o i j) := by
  obtain ⟨K, hK⟩ := Knot.exists_isDiagramOfSphere_knightMoveDiagram
  obtain ⟨h0, h2⟩ :=
    Knot.subsingleton_homology_knightMoveDiagram Knot.knightMoveOrientation
  exact ⟨K, ⟨_, _, hK⟩, fun D o hD => not_isKnightMoveDecomposable_of_isDiagramOfSphere hK h0 h2
    (Knot.nontrivial_homology_knightMoveDiagram _) D o hD⟩

end KhovanovB

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
