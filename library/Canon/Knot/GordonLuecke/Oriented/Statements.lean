/-
The knot complement theorem of Gordon and Luecke, oriented form: statement.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Topology.OrientationPreserving

/-!
# Knots in the 3-sphere are determined by their oriented complements

Two piecewise linear knots in the 3-sphere whose complements are homeomorphic by a homeomorphism
that preserves orientation are ambient isotopic.  The 3-sphere is the unit sphere of Euclidean
4-space, a knot is a subset of it, and the complement of a knot carries the subspace topology.
-/

open Metric

namespace Knot

/-- The knot complement theorem, oriented form.  Let `K₁` and `K₂` be piecewise linear knots in
the 3-sphere, and suppose that there is a homeomorphism of the complement of `K₁` onto the
complement of `K₂` that preserves orientation.  Then `K₁` and `K₂` are ambient isotopic: a
piecewise linear family of homeomorphisms of the 3-sphere, parametrised by the unit interval,
maps `K₁` onto itself at time `0` and onto `K₂` at time `1`.

Catalogue: qt-thm-gordon-luecke-oriented-complement-theorem
First proved or stated (we believe): Gordon, Luecke (1989), Knots are determined by their complements. -/
theorem plAmbientIsotopic_of_orientationPreserving_homeomorph_compl
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂)
    (h : ∃ f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ, Sphere.IsOrientationPreserving f) :
    PLAmbientIsotopic K₁ K₂ :=
  sorry

end Knot
