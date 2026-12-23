/-
The trace map of the truncated polynomial algebra attached to an unmarked circle in
Khovanov–Rozansky homology.
-/
import Mathlib.RingTheory.AdjoinRoot

/-!
# The trace map `ε : A → ℚ` of Khovanov and Rozansky

The algebra `A = H^*(ℂP^{n-1}, ℚ) = ℚ[X]/(Xⁿ)`, Mathlib's `AdjoinRoot (X ^ n)` over `ℚ` and the
first component of `KhovanovRozansky.CohomologyRing n`, has the basis `1, X, …, X^{n-1}`.
Khovanov and Rozansky fix a rational number `ζ` and use the linear form `ε : A → ℚ` that reads off
`ζ` times the coordinate of the top power `X^{n-1}`.  With `ζ ≠ 0` the pairing `(a, b) ↦ ε (a b)`
is nondegenerate, which makes `A` a Frobenius algebra.

## Main definitions

* `KhovanovRozansky.CohomologyRing.trace n ζ`: the trace map `ε : A → ℚ`, with
  `ε (X^{n-1}) = ζ` and `ε (Xⁱ) = 0` for `i ≤ n - 2`.
-/

namespace KhovanovRozansky

open Polynomial

/-- The *trace map* `ε : A → ℚ` of the algebra `A = H^*(ℂP^{n-1}, ℚ) = ℚ[X]/(Xⁿ)` for a rational
number `ζ`: the `ℚ`-linear map that takes the class of a polynomial to `ζ` times the coefficient
of `X^{n-1}` in its remainder modulo `Xⁿ`.  On the basis `1, X, …, X^{n-1}` of `A` it is given by
`ε (X^{n-1}) = ζ` and `ε (Xⁱ) = 0` for `0 ≤ i ≤ n - 2`, and it is the only linear map with these
values.  The identification of the Milnor ring of `x^{n+1}` with `A` takes `xⁱ` to `Xⁱ`, so the
same rule gives `ε` on the Milnor ring.

See more: khovanov-rozansky-matrix-factorizations-i p.40
Convention: `ζ` is any rational number: the source's `ζ ≠ 0` is not asked, and for `ζ = 0` the map is zero; for `n = 0`, outside the source's range `n ≥ 1`, the algebra is zero and so is the map. -/
noncomputable def CohomologyRing.trace (n : ℕ) (ζ : ℚ) : AdjoinRoot (X ^ n : ℚ[X]) →ₗ[ℚ] ℚ :=
  ζ • (lcoeff ℚ (n - 1) ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow n))

end KhovanovRozansky
