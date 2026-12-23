import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Mathlib.Algebra.Homology.DerivedCategory.Basic

universe w u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The dualizing object `Ω_{X/R}[1]` of a curve `f : X ⟶ Spec R`: the sheaf of relative
differentials `Ω_{X/R}` placed in degree `0` of the derived category of `O_X`-modules and shifted
by `[1]`, so that it sits in cohomological degree `-1`. For a smooth curve over a field `Ω_{X/R}`
is the canonical line bundle `ω_X`, and this is the dualizing sheaf of `X`, the `[1]` shift of
`ω_X`. Not claimed: smoothness of `f` is the caller's (for `f = 𝟙 (Spec R)` the object is `0`,
which is not the dualizing complex `O[0]` of the identity), and no comparison with `p^!` of the
base is made (Mathlib has no upper-shriek functor).
See more: glc-v-multiplicity-one, §7.4.1, Warning.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
noncomputable def curveDualizingComplex [HasDerivedCategory.{w} X.Modules] {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) : DerivedCategory X.Modules :=
  curveDualizingObject ((DerivedCategory.singleFunctor X.Modules 0).obj (relativeDifferentials f))

end AlgebraicGeometry.Scheme
