import Canon.Export.Skein.TorusProductToSum.Statements
import Canon.Skein.TorusThreaded.Proofs

/-!
# Products of threaded curves on the torus: proof

The library proves the formula for the threaded curves of the torus.
-/

noncomputable section

namespace Export

/-- **The product-to-sum formula of Frohman and Gelca.**  In the Kauffman bracket skein algebra
of the thickened torus, for all integers,
`(p, q)_T (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (q r - p s) (p - r, q - s)_T`.

Route: Frohman and Gelca, Theorem 4.1, proved in the library as
`Skein.torusThreaded_mul_torusThreaded_proved`: induction on the determinant, from the products
of curves crossing once (`Skein.curveClass_torusCurve_mul_of_det_eq_one`) and twice
(`Skein.curveClass_torusCurve_add_mul_sub_of_det_eq_one`). -/
theorem threaded_mul_threaded_proved (R : Type*) [CommRing R] (A : Rˣ) (p q r s : ℤ) :
    Skein.torusThreaded R A (p, q) * Skein.torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • Skein.torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • Skein.torusThreaded R A (p - r, q - s) :=
  _root_.Skein.torusThreaded_mul_torusThreaded_proved R A p q r s

end Export
