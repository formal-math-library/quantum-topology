/-
Lee's map `Φ` on the Khovanov chains of a link diagram.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lee's map `Φ`

Lee's endomorphism `Φ` of the Khovanov chains of a link diagram is built from the cube of
smoothings in the way the Khovanov differential is, with the maps `m^Φ` and `Δ^Φ` on the algebra
`A = ℚ[x]/(x²)` in the places of the multiplication and the comultiplication.

## Main definitions

* `KhovanovB.phiMulCoeff`, `KhovanovB.phiComulCoeff`: the structure constants of `m^Φ` and `Δ^Φ`;
* `KhovanovB.leePhi`: Lee's map `Φ` with rational coefficients.
-/

namespace KhovanovB

open Diagram

/-- The structure constants of Lee's map `m^Φ : A ⊗ A → A` in the basis `1`, `x` (`false`, `true`)
of `A`: `phiMulCoeff a b c` is the coefficient of `c` in `m^Φ(a ⊗ b)`, so that `m^Φ(x ⊗ x) = 1`
and `m^Φ` vanishes on `1 ⊗ 1`, `1 ⊗ x` and `x ⊗ 1`. -/
def phiMulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (true, true, false) then 1 else 0

/-- The structure constants of Lee's map `Δ^Φ : A → A ⊗ A` in the basis `1`, `x` (`false`, `true`)
of `A`: `phiComulCoeff a b c` is the coefficient of `b ⊗ c` in `Δ^Φ(a)`, so that `Δ^Φ(x) = 1 ⊗ 1`
and `Δ^Φ(1) = 0`. -/
def phiComulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (true, false, false) then 1 else 0

/-- Lee's map `Φ` on the Khovanov chains of a link diagram `D`, with rational coefficients: the
endomorphism of the vector space over `ℚ` with a basis indexed by the enhanced states of `D` (the
chains of all heights and degrees together) that is assembled from `m^Φ` and `Δ^Φ` as the Khovanov
differential is assembled from `m` and `Δ`.  The basis vector of an enhanced state `x` is sent to
the sum, over the edges of the cube of smoothings that leave the state of `x`, of the images of
`x` under the edge maps, each with the sign that the edge has in the Khovanov differential: along
an edge that merges two circles the labels of the two circles are sent to their image under
`m^Φ`, which is `1` on `x ⊗ x` and zero on the other basis tensors; along an edge that splits a
circle its label is sent to its image under `Δ^Φ`, which is `1 ⊗ 1` on `x` and zero on `1`; the
labels of the other circles are kept.

See more: standard textbooks
Convention: the label true stands for x and false for 1; the sign of the edge changing the crossing c counts the crossings before c with the 1-smoothing; the orientation of the diagram, which only shifts the two gradings of the complex, is not part of the data; an edge of the cube that neither merges two circles nor splits one gets the zero map, a case that does not occur in a link diagram. -/
def leePhi (D : PD) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  Matrix.vecMulLinear
    (Matrix.of fun x y => (cubeIncidence phiMulCoeff phiComulCoeff D x y : ℚ))

end KhovanovB
