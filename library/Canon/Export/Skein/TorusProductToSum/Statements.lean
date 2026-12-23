/-
The product-to-sum formula of Frohman and Gelca on the torus.
-/
import Canon.Skein.TorusThreaded

/-!
# Products of threaded curves on the torus

The statement of the product-to-sum formula in the skein algebra of the thickened torus.
-/

noncomputable section

namespace Export

/-- **The product-to-sum formula of Frohman and Gelca.**  In the Kauffman bracket skein algebra
of the thickened torus over a commutative ring `R` at a unit `A`, with `(p, q)_T` the Chebyshev
polynomial `T_d` of the curve of slope `(p / d, q / d)` for `d = gcd (p, q)`, and `(0, 0)_T = 2`:
for all integers,
`(p, q)_T (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (q r - p s) (p - r, q - s)_T`.

Catalogue: qt-thm-w-export-threaded-mul-threaded -/
theorem threaded_mul_threaded (R : Type*) [CommRing R] (A : Rˣ) (p q r s : ℤ) :
    Skein.torusThreaded R A (p, q) * Skein.torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • Skein.torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • Skein.torusThreaded R A (p - r, q - s) :=
  sorry

end Export
