/-
The framed Homfly polynomial at the parameters of the quantum group of `sl_N`.
-/
import Canon.Homfly.ClosedSkein
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The specialisation `X_N` of the framed Homfly polynomial

* `Homfly.IsSpecialisedFramedHomfly x v s N a y`: the coefficient of `a` on the empty link is a
  rational function of the indeterminates `x`, `v`, `s` that is regular at
  `x = s^(-1/N)`, `v = s^(-N)` and takes the value `y` there.
-/

noncomputable section

namespace Homfly

open MvPolynomial Set

/-- The substitution `x ↦ t⁻¹`, `v ↦ t^(-N²)`, `s ↦ t^N` on polynomials, for the indeterminate
`t` of `ℚ(t)`. -/
def rankSubstitution (N : ℕ) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] RatFunc ℚ :=
  aeval ![RatFunc.X⁻¹, (RatFunc.X ^ (N * N))⁻¹, RatFunc.X ^ N]

/-- The specialisation `X_N` of the framed Homfly polynomial `X`, as a relation: `y = X_N(a)`.
The parameters `x`, `v`, `s` of the skein of three-space are indeterminates, `a` is `c` times the
empty link, `c` can be written `p(x, v, s) / q(x, v, s)` with a denominator that does not vanish
at `x = s^(-1/N)`, `v = s^(-N)`, and `y` is the value of the fraction there, in `ℚ(s^(1/N))`.
An element whose coefficient has a pole there has no value.

See more: aiston-morton-idempotents-hecke p.25
Convention: `s^(1/N)` is the indeterminate `t` of `ℚ(t)`, so `s` becomes `t^N`; the source has `N ≥ 2`, and for `N ≤ 1` the same formulas are used. -/
def IsSpecialisedFramedHomfly {F : Type*} [Field F] (x v s : Fˣ) (N : ℕ)
    (a : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))) (y : RatFunc ℚ) : Prop :=
  AlgebraicIndependent ℤ ![(x : F), v, s] ∧
    ∃ (c : F) (p q : MvPolynomial (Fin 3) ℤ), rankSubstitution N q ≠ 0 ∧
      a = c • ClosedSkein.mk x v _ (ClosedLink.empty univ) ∧
      c * aeval ![(x : F), v, s] q = aeval ![(x : F), v, s] p ∧
      rankSubstitution N p / rankSubstitution N q = y

end Homfly
