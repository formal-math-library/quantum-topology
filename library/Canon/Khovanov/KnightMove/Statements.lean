/-
The Knight Move Conjecture is false: statements.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.KnightMove
import Canon.Khovanov.LeeSpectralSequence

/-!
# The counterexample of Manolescu and Marengon

There is a knot in the 3-sphere whose rational Khovanov homology has no knight-move decomposition,
and one whose Lee spectral sequence has a nonzero second differential.
-/

open scoped Manifold

namespace KhovanovB

/-- **A nonzero second Lee differential** (Manolescu and Marengon): some knot in the 3-sphere has,
on a diagram, a nonzero differential `d₂ : E_2^{i,j} → E_2^{i+1,j+8}` in the Lee spectral
sequence with rational coefficients.

Catalogue: qt-thm-w-manolescumarengon-a-knot-with-nonzero-second-lee
First proved or stated (we believe): Manolescu–Marengon (2018), The Knight Move Conjecture is false. -/
theorem exists_knot_leePageDifferential_two_ne_zero :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K ∧ ∃ i j : ℤ, leePageDifferential D o 2 i j ≠ 0 :=
  sorry

/-- **The Knight Move Conjecture fails** (Manolescu and Marengon): some knot in the 3-sphere has a
diagram, and on none of its diagrams is the rational Khovanov homology, with homological and
quantum grading, isomorphic to the sum of one pawn move and finitely many knight moves.

Catalogue: qt-thm-w-the-knight-move-conjecture-fails
First proved or stated (we believe): Manolescu–Marengon (2018), The Knight Move Conjecture is false. -/
theorem exists_knot_not_isKnightMoveDecomposable :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
          ∀ s : ℤ, ¬ IsKnightMoveDecomposable ℚ s (fun i j => homology ℚ D o i j) :=
  sorry

end KhovanovB
