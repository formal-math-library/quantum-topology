import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle

/-!
# Double twist knots in the two parts of the library

A double twist knot of the sphere is the image of a knot in space that is the double twist knot of
the same two numbers in period one.

## Main results

* `Knot.IsDoubleTwist.exists_knot_isotopicB_toSphere`
-/

open scoped Manifold

namespace Knot

/-- A double twist knot of the sphere comes from a double twist knot in space. -/
theorem IsDoubleTwist.exists_knot_isotopicB_toSphere {k l : ℤ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDoubleTwist k l K) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ L.toPeriodOneKnot.1.IsDoubleTwist k l := by
  obtain ⟨L, h₁, h₂⟩ :=
    h.exists_isotopicB_toSphere (isIso_doubleTwistDiagram_toUnoriented k l)
  exact ⟨L, h₁.symm, h₂⟩

end Knot
