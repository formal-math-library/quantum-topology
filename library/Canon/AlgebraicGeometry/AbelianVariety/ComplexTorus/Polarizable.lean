/-
Abelian varieties over `ℂ`, considered up to isogeny, that have complex multiplication.
-/
import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Canon.AlgebraicGeometry.AbelianVariety.Polarization

/-!
# Complex multiplication up to isogeny

Let `X` be an abelian variety over `ℂ`, regarded as an object of the isogeny category. We say that
`X` has complex multiplication if there is a CM-algebra `E` acting on `X` for which `H₁(X, ℚ)`
becomes a free `E`-module of rank one.

## Main definitions

* `AlgebraicGeometry.IsogenyCategory.CMStructure`: a choice of CM-algebra together with its action
  on `X`.
* `AlgebraicGeometry.IsogenyCategory.IsCM`: the property that such a choice can be made.

## Implementation notes

We do not construct `H₁(X, ℚ)` out of `X`. It is supplied by an argument `V`, the rational Hodge
structure of `X`, which also records how endomorphisms up to isogeny act on it.
-/

open CategoryTheory

namespace AlgebraicGeometry

namespace IsogenyCategory

variable (X : IsogenyCategory ℂ ℚ)
variable (V : X.HodgeStructureH1)

/-- Complex multiplication data on `X`, an abelian variety over `ℂ` up to isogeny whose first
homology carries the rational Hodge structure `V`. The data are a CM-algebra `E` over `ℚ` and a
`ℚ`-algebra homomorphism from `E` to the endomorphism algebra of `X` in the isogeny category. They
are required to make `H₁(X, ℚ)` free of rank one over `E`; we express this by asking for a
homology class `v` such that every class is `x • v` for exactly one `x` in `E`. -/
structure CMStructure where
  /-- The underlying type of the CM-algebra. -/
  E : Type
  /-- The commutative ring structure on `E`. -/
  [commRing : CommRing E]
  /-- The `ℚ`-algebra structure on `E`. -/
  [algebra : Algebra ℚ E]
  /-- `E` is a CM-algebra, that is, a product of finitely many CM fields. -/
  isCMAlgebra :
    NumberField.IsCMAlgebra E
  /-- The homomorphism through which `E` acts on `X` up to isogeny. -/
  toEnd : E →ₐ[ℚ] End X
  /-- Some homology class is a basis of `H₁(X, ℚ)` over `E`. -/
  exists_bijective :
    ∃ v : V.H1, Function.Bijective fun x : E => V.endAction (toEnd x) v

attribute [instance] CMStructure.commRing
attribute [instance] CMStructure.algebra

/-- The property that `X`, an abelian variety over `ℂ` up to isogeny with rational Hodge structure
`V`, has complex multiplication: at least one `CMStructure` exists on it. -/
def IsCM : Prop := Nonempty (CMStructure X V)

end IsogenyCategory

end AlgebraicGeometry
