/-
The even Kirby colouring of the solid torus.
-/
import Canon.WRT.KirbyColoring

/-!
# The even Kirby colouring

For an odd level `r = 2 m + 1` the invariants of 3-manifolds of type `SO(3)` use, in place of the
Kirby colouring, the sum of its terms of even index.

## Main definition

* `Export.evenKirbyColouring r`: `∑_{i < m} ⟨e_{2i}⟩ e_{2i}`.
-/

open Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace Export

/-- The even Kirby colouring `ω'_r = ∑_{i=0}^{m-1} ⟨e_{2i}⟩ e_{2i}` of an odd level `r = 2 m + 1`,
in the polynomial ring `ℤ[A, A⁻¹][z]` that stands for the Kauffman bracket skein module of the
solid torus. Here `e_j` is the Chebyshev polynomial with `e_0 = 1`, `e_1 = z` and
`z e_j = e_{j+1} + e_{j-1}`, and `⟨e_j⟩` is its value at `-A² - A⁻²`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: formed for every natural number `r`, with `m` the integer part of `(r - 1) / 2`; the source defines it for odd `r` only. -/
def evenKirbyColouring (r : ℕ) : (ℤ[T;T⁻¹])[X] :=
  ∑ i ∈ Finset.range ((r - 1) / 2),
    C ((Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)).eval
        (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2))) *
      Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)

end Export

end
