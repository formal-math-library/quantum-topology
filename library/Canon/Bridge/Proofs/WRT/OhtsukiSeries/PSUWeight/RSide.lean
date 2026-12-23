/-
The constants of the Gaussian moments of the traces for a diagonal link.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.PSUWeight.Integral

/-!
# The moments of the traces and the Århus integral of a diagonal link

The moments of the traces of a diagonal link are the weight of the prenormalised integral times a
constant for each colour, `n!` times a power of the negated inverse framing; over those of the
unknots framed by the signs they are the weight of the integral over the power of the absolute
framings.

## Main results

* `OhtsukiGauss.momentsConstant`
* `OhtsukiGauss.moments_quotient_eq_integral`
-/

noncomputable section

open Finset Jacobi

namespace OhtsukiGauss

variable {n m : ℕ}

/-- The constant of the moments against the square of the Weyl denominator, for one colour of
framing `g`. -/
def momentsConstant (n : ℕ) (g : ℂ) : ℂ :=
  (n.factorial : ℂ) * (-g⁻¹) ^ (n * (n - 1) / 2)

/-- The constant is not zero. -/
theorem momentsConstant_ne_zero {g : ℂ} (hg : g ≠ 0) : momentsConstant n g ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hg)))

/-- The constants of the colours are those of the signs over the power of the absolute values. -/
theorem prod_momentsConstant {g : Fin m → ℤ} (hg : ∀ i, g i ≠ 0) :
    ∏ i, momentsConstant n (g i : ℂ) =
      ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ (n * (n - 1) / 2))⁻¹ *
        ∏ i, momentsConstant n ((g i).sign : ℂ) := by
  rw [show (∏ i, g i).natAbs = ∏ i, (g i).natAbs from map_prod Int.natAbsHom g univ,
    Nat.cast_prod, ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : (g i : ℂ) = ((g i).natAbs : ℂ) * ((g i).sign : ℂ) := by
    rw [← Int.cast_natCast (g i).natAbs, ← Int.cast_mul, mul_comm, Int.sign_mul_natAbs]
  rw [momentsConstant, momentsConstant, h, mul_inv, ← mul_neg, mul_pow, inv_pow, mul_left_comm]

/-- **The moments of a diagonal link over those of the unknots framed by the signs.** With `u`
the factor of one colour, the weight of the prenormalised integral with its constants is the
product of those of the unknots times the weight of the integral over the power of the absolute
framings. -/
theorem moments_quotient_eq_integral (hn : n ≠ 0) {g : Fin m → ℤ} (hg : ∀ i, g i ≠ 0)
    {L : Knot.IntFramedLink (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) m}
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g) (T : TangleB m 0)
    (u : PowerSeries ℂ) :
    u ^ m * PowerSeries.C (∏ i, momentsConstant n (g i : ℂ)) *
        slWeightSeries ℂ n (Aarhus.preIntegral T L) =
      (∏ i, u * PowerSeries.C (momentsConstant n ((g i).sign : ℂ)) *
          slWeightSeries ℂ n (Aarhus.unknotIntegral (g i).sign)) *
        (PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ (n * (n - 1) / 2))⁻¹ *
          slWeightSeries ℂ n (Aarhus.integral T L)) := by
  rw [← slWeightSeries_integral_mul_prod_unknot hn hg hmat T, prod_momentsConstant hg,
    prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, map_mul, map_prod]
  ring

/-- The factor of an unknot is not zero. -/
theorem unknotMoments_ne_zero (hn : n ≠ 0) {u : PowerSeries ℂ} (hu : u ≠ 0) {ε : ℤ} (hε : ε ≠ 0) :
    u * PowerSeries.C (momentsConstant n (ε : ℂ)) *
      slWeightSeries ℂ n (Aarhus.unknotIntegral ε) ≠ 0 :=
  mul_ne_zero (mul_ne_zero hu fun h => momentsConstant_ne_zero (n := n)
    (Int.cast_ne_zero.2 hε) (PowerSeries.C_injective (h.trans (map_zero _).symm)))
    (slWeightSeries_unknotIntegral_ne_zero hn ε)

end OhtsukiGauss

end
