import Mathlib.RingTheory.Polynomial.Chebyshev

open Polynomial

namespace Polynomial.Chebyshev

/-- The Chebyshev polynomial of the first kind in the normalisation used for skein algebras:
`skeinT k` is the polynomial over `ℤ` with `skeinT 0 = 2`, `skeinT 1 = X` and
`skeinT n = X * skeinT (n - 1) - skeinT (n - 2)` for every integer `n`, negative indices included.
It is Mathlib's rescaled Chebyshev polynomial `Polynomial.Chebyshev.C` with integer coefficients.
See more: detcherry-kalfagianni-sikora-small-manifolds p.7
See more: korinman-unicity-reduced-stated p.6
See more: bonahon-wong-representations-I p.7 -/
noncomputable abbrev skeinT (k : ℤ) : ℤ[X] :=
  Polynomial.Chebyshev.C ℤ k

end Polynomial.Chebyshev
