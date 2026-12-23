/-
A nonzero second Lee differential: proof.
-/
import Canon.Khovanov.KnightMove.Statements
import Canon.Lemmas.Knot.KnightMoveScan.Homology

/-!
# Lee's second differential on the counterexample of Manolescu and Marengon

The nonzero differential on the diagram with 38 crossings `Knot.knightMoveDiagram`; that the same
knot refutes the Knight Move Conjecture is proved in
`Canon.Khovanov.KnightMove.Proofs.Decomposition`.
-/

open scoped Manifold

namespace KhovanovB

/-- **A nonzero second Lee differential** (Manolescu and Marengon): some knot in the 3-sphere has,
on a diagram, a nonzero differential `d₂ : E_2^{i,j} → E_2^{i+1,j+8}` in the Lee spectral
sequence with rational coefficients.

Route: the source reads the Khovanov homology of its knot off a computation with JavaKh-v2,
finds that the class in bidegree `(1, 1)` cannot be cancelled by `d₁` and infers from the
convergence of the spectral sequence that `d₂` does not vanish on it; for the full pages it
quotes the program UniversalKh.  Departures: the picture of the knot is replaced by a code of a
diagram with the same crossing number and writhe (`Knot.knightMoveDiagram`, which
`Knot.exists_isDiagramOfSphere_knightMoveDiagram` presents as a knot of the sphere); the
computation is replaced by a scan of Lee's complex one crossing at a time, each step of which is
a checked splitting (`Knot.exists_isSplit_knightMoveLastStage`); and the differential is read
off the last stage directly, as a chain in bidegree `(1, 1)` whose boundary starts in quantum
degree `9` and is there no boundary of a later filtration
(`Knot.leePageDifferential_knightMoveDiagram_ne_zero`), in place of the argument by
convergence. -/
theorem exists_knot_leePageDifferential_two_ne_zero_proved :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K ∧ ∃ i j : ℤ, leePageDifferential D o 2 i j ≠ 0 := by
  obtain ⟨K, hK⟩ := Knot.exists_isDiagramOfSphere_knightMoveDiagram
  exact ⟨K, _, _, hK, 1, 1, Knot.leePageDifferential_knightMoveDiagram_ne_zero _⟩

end KhovanovB
