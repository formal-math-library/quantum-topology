/-
The HOMFLY polynomial of an oriented link of the 3-sphere, in the variables `l` and `m`.
-/
import Canon.Homfly.Invariant
import Canon.Homfly.SkeinModule
import Canon.Lemmas.Homfly.PolynomialExists

/-!
# The HOMFLY polynomial of an oriented link

`Homfly.IsHomflyPolynomial a z P` says that a function `P` on the oriented links of the 3-sphere
with at least one component is a HOMFLY polynomial with parameters `a` and `z` in some ring.
This file takes the ring `ℤ[l, l⁻¹, m, m⁻¹]` and the parameters `a = l⁻¹`, `z = m`, for which the
skein relation reads `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`; there is exactly one such function, and
its value on a link is the HOMFLY polynomial of the link.

## Main definitions

* `Homfly.polynomial L`: the HOMFLY polynomial of the oriented link `L`, an element of
  `ℤ[l, l⁻¹, m, m⁻¹]`.

## Main results

* `Homfly.exists_isHomflyPolynomial_laurent`: there is a HOMFLY polynomial with values in
  `ℤ[l, l⁻¹, m, m⁻¹]` and the parameters `l⁻¹` and `m`.

## Implementation notes

The ring `ℤ[l, l⁻¹, m, m⁻¹]` is the ring of Laurent polynomials in `m` whose coefficients are
Laurent polynomials in `l` over the integers: `m` is `LaurentPolynomial.T 1` and `l` is the
constant `LaurentPolynomial.C (LaurentPolynomial.T 1)`, the value of the unit `Homfly.laurentV`.
There is a HOMFLY polynomial with these parameters, since `m` is invertible
(`Homfly.exists_isHomflyPolynomial_of_isUnit`), and the definition takes one by
`Classical.choose`; there is only one (`Homfly.IsHomflyPolynomial.ext`).
-/

open scoped Manifold

namespace Homfly

/-- There is a HOMFLY polynomial with values in `ℤ[l, l⁻¹, m, m⁻¹]` and the parameters `l⁻¹` and
`m`: a function `P` on the oriented links of the 3-sphere with at least one component that takes
the same value on equivalent oriented links, is `1` on the unknot and satisfies
`l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for every skein triple. -/
theorem exists_isHomflyPolynomial_laurent :
    ∃ P : (k : ℕ) →
        Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ →
          LaurentPolynomial (LaurentPolynomial ℤ),
      IsHomflyPolynomial laurentV⁻¹ (LaurentPolynomial.T 1) P :=
  exists_isHomflyPolynomial_of_isUnit laurentV⁻¹ (LaurentPolynomial.isUnit_T 1)

/-- The HOMFLY polynomial `P_L(l, m)` of an oriented link `L` of the 3-sphere with at least one
component, an element of the ring `ℤ[l, l⁻¹, m, m⁻¹]`: the value at `L` of the function `P` on
such links that takes the same value on equivalent oriented links, is `1` on the unknot and
satisfies `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for every skein triple, which is to say that `P` is a
HOMFLY polynomial with the parameters `l⁻¹` and `m`.  There is such a function
(`Homfly.exists_isHomflyPolynomial_laurent`), and only one (`Homfly.IsHomflyPolynomial.ext`).

See more: standard textbooks
See more: cdm-vassiliev-book p.57
Convention: links lie in the 3-sphere and have `n + 1` components; the ring is that of Laurent polynomials in `m` over the Laurent polynomials in `l` over `ℤ`, and `l` is the unit `Homfly.laurentV`; the function `P` is the one with the two properties, which exists and is unique. -/
noncomputable def polynomial {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  Classical.choose
    (p := fun P : (k : ℕ) →
        Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ →
          LaurentPolynomial (LaurentPolynomial ℤ) =>
      IsHomflyPolynomial laurentV⁻¹ (LaurentPolynomial.T 1) P)
    exists_isHomflyPolynomial_laurent n L

end Homfly
