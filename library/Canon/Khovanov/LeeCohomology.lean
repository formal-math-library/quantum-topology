/-
The Lee cohomology groups of an oriented link diagram, degree by degree.
-/
import Canon.Khovanov.Lee

/-!
# Lee cohomology of an oriented link diagram

Lee's coboundary on the chain groups of the Khovanov complex of a link diagram is the sum
`Φ + d` of the Khovanov differential `d` and of a map `Φ` that is built, edge by edge of the cube
of resolutions, like `d`.  With this coboundary the unshifted complex `C̄(D)` and the shifted
complex `C(D)` of an oriented diagram `D` have cohomology groups `H̄(D)` and `H(D)`, with rational
coefficients.  The two complexes have the same chains and the same coboundary, and differ by
the numbering of their degrees.

## Main definition

* `KhovanovB.leeCohomology D o i`: the pair `(H̄^i(D), H^i(D))` of the Lee cohomology groups of
  the oriented diagram `(D, o)` in the degree `i`.
-/

namespace KhovanovB

open Diagram

/-- The Lee cohomology groups of an oriented link diagram `(D, o)` in the degree `i`, with
rational coefficients, as the pair `(H̄^i(D), H^i(D))` of subspaces of the cohomology
`KhovanovB.LeeHomology D` of Lee's coboundary `Φ + d`, the map `KhovanovB.leeDifferential D`, on
the Khovanov chain groups of all degrees together.

The first space, `H̄^i(D)`, is the cohomology in the degree `i` of the unshifted complex
`C̄(D)`, whose degree is the height in the cube of resolutions: the classes of the cocycles that
are combinations of generators at the vertices where `i` crossings carry the 1-resolution.  The
second space, `H^i(D)`, is the cohomology in the degree `i` of the shifted complex
`C(D) = C̄(D)[x(D)]{2x(D) - y(D)}`, where `x(D)` is the number of negative crossings and `y(D)`
the number of positive crossings: the chains of degree `i` of `C(D)` are the chains of height
`i + x(D)` of `C̄(D)`, so `H^i(D) = H̄^{i + x(D)}(D)`.  It is `KhovanovB.leeHomologyDegree D o i`.

See more: standard textbooks
Convention: the groups are given degree by degree, as subspaces of the cohomology of the whole complex, which is their direct sum; the shift [s] is the one with C[s]^i = C^(i + s); the shift {2x(D) - y(D)} moves the quantum degrees of the generators, for which Φ + d is not homogeneous, and leaves the groups as they are. -/
def leeCohomology (D : PD) (o : D.Orientation) (i : ℤ) :
    Submodule ℚ (LeeHomology D) × Submodule ℚ (LeeHomology D) :=
  (((Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {x | x.height = i})).submoduleOf
      (LinearMap.ker (leeDifferential D))).map (Submodule.mkQ _),
    leeHomologyDegree D o i)

end KhovanovB
