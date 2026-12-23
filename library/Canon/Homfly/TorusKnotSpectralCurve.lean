/-
The curve of Brini, Eynard and Mariño as a spectral curve.
-/
import Canon.Homfly.TorusKnotCurve
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve

/-!
# The mirror curve of a torus knot

On the mirror curve of the resolved conifold, with `U = l s` and `V = (1 - λ s) / (1 - s)`, a matrix
of determinant one gives the functions `X = U^P V^Q`, up to a constant, and `Y = U^γ V^δ`, and
`x = log X`, `y = log Y` make it the spectral curve of the torus knot `T(P, Q)`.

## Main definitions

* `Homfly.TorusKnot.spectralY`: the function `Y`.
* `Homfly.TorusKnot.IsSpectralCurve`: the spectral curve.
-/

noncomputable section

namespace Homfly.TorusKnot

open FurtherNotions.TopologicalRecursion

/-- The function `Y = U^γ V^δ` at the point with `U = l s` and `V = (1 - λ s) / (1 - s)`, `λ = l²`,
of the mirror curve of the resolved conifold.

See more: bem-torus-knots-mirror p.9
Convention: the page's `c` is `l`; at the zeros and poles of `U` and `V` the value is Lean's. -/
def spectralY (γ δ : ℤ) (l : ℂˣ) (s : ℂ) : ℂ :=
  ((l : ℂ) * s) ^ γ * conifoldV l s ^ δ

/-- The spectral curve `S` is the one of the torus knot `T(P, Q)`, in the coordinate `s` of the
projective line: its functions are `X` and `Y`, with the entries of a matrix of determinant one as
exponents.

See more: bem-torus-knots-mirror p.10
See more: bem-torus-knots-mirror p.13
See more: bem-torus-knots-mirror p.9
Convention: the page's labels `P`, `Q` are exchanged: its matrix of determinant one has the rows `(P, Q)` and `(γ, δ)`. -/
structure IsSpectralCurve (P Q γ δ : ℤ) (l : ℂˣ) (S : GenusZeroCurve) : Prop where
  /-- The exponents are the entries of a matrix of determinant one. -/
  det_eq : P * δ - Q * γ = 1
  /-- The first function is `X`. -/
  X_eq : S.X = spectralX P Q l
  /-- The second function is `Y`. -/
  Y_eq : S.Y = spectralY γ δ l

end Homfly.TorusKnot
