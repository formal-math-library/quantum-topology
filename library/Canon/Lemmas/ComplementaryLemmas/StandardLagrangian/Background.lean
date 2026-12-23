/-
The background of the branes in the cotangent bundle of the line.
-/
import Canon.Geometry.Manifold.CotangentBundle.BraneBackground
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Compatible

/-!
# The background of the branes in the cotangent bundle of the line

## Main definition

* `ComplementaryLemmas.LineBrane.background`: the square of the form `dx - i dξ` and the pin structure of
  the line.
-/

open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The background of the branes in the cotangent bundle of the line: the square of the form
`dx - i dξ` and the pin structure of the line. -/
def background : BraneBackground 𝓘(ℝ, ℝ) ℝ 1 where
  coordinates := lineEquiv.symm
  η := etaSq
  compatible := compatible_mulI
  squaredPhase_zeroSection _ := squaredPhase_line
    ((congrArg (· ^ 2) complexEquiv_one).trans (one_pow 2))
  w := one
  pin := linePin

end ComplementaryLemmas.LineBrane
