/-
The normalised decorated bracket of a link does not depend on the diagram.
-/
import Canon.Bridge.Proofs.ColoredJones.DiagramIndependence
import Canon.Lemmas.ColoredJones.Tail.TailBracket

/-!
# The normalised decorated bracket of a link

The decorated brackets of two diagrams of a link differ by a sign and a power of `A`, so they have
the same normalisation at the top (`LinkPoly.topNormalised_decoratedBracket_eq`).
-/

open scoped Manifold

namespace LinkPoly

/-- **The normalised decorated bracket does not depend on the diagram.** -/
theorem topNormalised_decoratedBracket_eq {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L) (N : ℕ) :
    topNormalised (decoratedBracket D N) = topNormalised (decoratedBracket D' N) := by
  obtain ⟨ε, j, hj⟩ := exists_multiBracket_chebyshevS_eq_unit_mul h h' N
  rw [decoratedBracket, decoratedBracket, hj, topNormalised_C_mul_T_mul]

end LinkPoly
