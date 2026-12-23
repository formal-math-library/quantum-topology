/-
The HOMFLY polynomial expanded as a Laurent series in `q`.
-/
import Canon.Homfly.Polynomial
import Mathlib.RingTheory.LaurentSeries

/-!
# The HOMFLY polynomial as a series in `q`

With `m = q⁻¹ - q` and `l = a` the HOMFLY polynomial `P(l, m)` becomes a series in `q` with
coefficients in `ℤ[a, a⁻¹]`, since `1 / (q⁻¹ - q) = q + q³ + q⁵ + ⋯`.  This is the form in which
it is compared with the generating series of Hilbert schemes of plane curve singularities; there
the unreduced invariant is used, in which the unknot has the value `(a - a⁻¹) / (q - q⁻¹)`.

## Main definitions

* `Homfly.qInvSubQ`: the invertible series `q⁻¹ - q`, with inverse `q + q³ + q⁵ + ⋯`.
* `Homfly.reducedSeries L`: the invariant with value `1` on the unknot and
  `a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)`.
* `Homfly.unreducedSeries L`: the same multiplied by `(a⁻¹ - a) / (q⁻¹ - q)`.
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace Homfly

/-- The power series `1 + q² + q⁴ + ⋯`. -/
noncomputable def evenGeometric : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n => if Even n then 1 else 0

theorem one_sub_sq_mul_evenGeometric :
    (1 - PowerSeries.X ^ 2) * evenGeometric = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [evenGeometric, PowerSeries.coeff_mk]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Nat.even_add]

theorem single_sub_single_mul :
    (HahnSeries.single (-1) 1 - HahnSeries.single 1 1 : LaurentSeries (LaurentPolynomial ℤ)) *
      (HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) evenGeometric) =
        1 := by
  rw [← mul_assoc, sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)) one_sub_sq_mul_evenGeometric
  rw [map_mul, map_sub, map_one, HahnSeries.ofPowerSeries_X_pow] at h
  simpa using h

/-- The series `q⁻¹ - q` as a unit of the ring of Laurent series in `q` over `ℤ[a, a⁻¹]`; its
inverse is `q (1 + q² + q⁴ + ⋯)`. -/
noncomputable def qInvSubQ : (LaurentSeries (LaurentPolynomial ℤ))ˣ where
  val := HahnSeries.single (-1) 1 - HahnSeries.single 1 1
  inv := HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) evenGeometric
  val_inv := single_sub_single_mul
  inv_val := (mul_comm _ _).trans single_sub_single_mul

/-- The reduced HOMFLY invariant `R(L)` of an oriented link as a Laurent series in `q` over
`ℤ[a, a⁻¹]`: its HOMFLY polynomial with `l = a` and `m = q⁻¹ - q`, negative powers of `m`
expanded through `1 / (q⁻¹ - q) = q + q³ + ⋯`.  So it is `1` on the unknot and satisfies
`a⁻¹ R(L₊) - a R(L₋) = (q⁻¹ - q) R(L₀)`.  The unreduced invariant, in which the unknot has the value
`(a - a⁻¹) / (q - q⁻¹)`, is `Homfly.unreducedSeries`.

See more: ors-hilbert-scheme-plane p.2
Convention: reduced, with value `1` on the unknot, in the sources' variables; links have at least one component. -/
noncomputable def reducedSeries {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    LaurentSeries (LaurentPolynomial ℤ) :=
  LaurentPolynomial.eval₂ HahnSeries.C qInvSubQ (polynomial L)

/-- The unreduced HOMFLY invariant `P(L)` of an oriented link as an element of
`ℤ[a, a⁻¹]((q))`: the reduced one multiplied by the value `(a⁻¹ - a) / (q⁻¹ - q)` of the unknot,
which is `(a - a⁻¹) / (q - q⁻¹)`, expanded in positive powers of `q`.

See more: maulik-stable-pairs-homfly p.3
Convention: the page's variables `v`, `s` are `a`, `q`; in its crossing pictures the negative crossing carries the factor `a`, so that `a P(L₋) - a⁻¹ P(L₊) = (q - q⁻¹) P(L₀)`. -/
noncomputable def unreducedSeries {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.C (T (-1) - T 1) * (qInvSubQ⁻¹).val * reducedSeries L

end Homfly
