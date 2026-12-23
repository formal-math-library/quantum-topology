/-
The second function of the spectral curve of a torus-knot brane.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve

/-!
# The function `Y` on the mirror curve of a torus-knot brane

The spectral curve of Fang and Zong is `1 + U + V + q U V = 0` with two functions
`X = U^Q V^P` and `Y = U^γ V^δ`, where `Q δ - P γ = 1`.  The first is
`GromovWitten.TorusKnotBrane.mirrorX`; the second is defined here.

## Main definition

* `StatementNotions.TorusKnotMirror.mirrorY`: the function `Y`, as a function of `U`.
-/

noncomputable section

namespace StatementNotions.TorusKnotMirror

open GromovWitten.TorusKnotBrane

/-- The function `Y = U^γ V^δ` on the curve, as a function of `U`, for integers `γ` and `δ`.

See more: fang-zong-topological-recursion-conifold p.23
Convention: defined for any two integers, the relation `Q δ - P γ = 1` being assumed where it is used; Lean's value `0` where a negative power of `0` occurs. -/
def mirrorY (γ δ : ℤ) (q U : ℂ) : ℂ :=
  U ^ γ * mirrorV q U ^ δ

end StatementNotions.TorusKnotMirror
