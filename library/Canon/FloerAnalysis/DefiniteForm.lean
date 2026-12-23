/-
Four-manifolds with negative definite intersection form.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.FloerAnalysis.SpinCFour

/-!
# Negative definite four-manifolds

The intersection form of a compact oriented four-manifold `X` with boundary lives on the image `V`
of `H²(X, ∂X; ℚ)` in `H²(X; ℚ)`: the square of a class of `V` is the value of the cup square of a
relative lift on the fundamental class.  The form has no radical, and when the boundary consists
of rational homology spheres `V` is all of `H²(X; ℚ)`.

## Main definition

* `FurtherTheory.HasNegativeDefiniteForm oX`: the form of `X` is negative definite.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The compact oriented four-manifold `X`, possibly with boundary, is *negative definite*: in the
image `V` of `H²(X, ∂X; ℚ) → H²(X; ℚ)`, on which its intersection form is defined, every class
`c ≠ 0` has a negative square.

See more: ozsvath-szabo-absolutely-graded-floer p.58 ; kmos-monopoles-lens-space-surgeries p.8 ; ozsvath-szabo-absolutely-graded-floer p.56
Convention: rational classes take the place of integral classes modulo torsion, which changes nothing; `V` may be smaller than `H²(X, ∂X; ℚ)` and than `H²(X; ℚ)`, and for `V = 0` the condition is empty; on a manifold that is not compact no class has a square, so there the condition says `V = 0`. -/
def HasNegativeDefiniteForm (oX : Manifold.Orientation (𝓡∂ 4) X) : Prop :=
  ∀ c ∈ Set.range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2), c ≠ 0 →
    ∃ q < 0, FloerAnalysis.IsCupSquare oX c q

end FurtherTheory
