/-
The Århus integral of a diagonal link under the weight system of `sl_n`.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.RSide
import Canon.Lemmas.LieSuper.SlWeightSeriesMul

/-!
# The normalisation of the Århus integral under the weight system of `sl_n`

For a diagonal linking matrix the weight system carries the integral, times the values of the
unknots framed by the signs of the framings, to the value of the prenormalised integral.

## Main results

* `OhtsukiGauss.slWeightSeries_integral_mul_prod_unknot`
* `OhtsukiGauss.slWeightSeries_unknotIntegral_ne_zero`
-/

noncomputable section

open Finset Jacobi

namespace OhtsukiGauss

variable {n m : ℕ}

/-- The inverse of an unknot's integral has the inverse weight. -/
theorem slWeightSeries_inverse_unknotIntegral_mul (hn : n ≠ 0) (ε : ℤ) :
    slWeightSeries ℂ n (Ring.inverse (Aarhus.unknotIntegral ε)) *
      slWeightSeries ℂ n (Aarhus.unknotIntegral ε) = 1 := by
  rw [← slWeightSeries_mul hn, Ring.inverse_mul_cancel _ (isUnit_unknotIntegral ε),
    slWeightSeries_map_one hn]

/-- The weight of an unknot's integral is not zero. -/
theorem slWeightSeries_unknotIntegral_ne_zero (hn : n ≠ 0) (ε : ℤ) :
    slWeightSeries ℂ n (Aarhus.unknotIntegral ε) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (slWeightSeries_inverse_unknotIntegral_mul hn ε)

/-- **The weight of the integral times those of the unknots framed by the signs is the weight of
the prenormalised integral.** -/
theorem slWeightSeries_integral_mul_prod_unknot (hn : n ≠ 0) {g : Fin m → ℤ} (hg : ∀ i, g i ≠ 0)
    {L : Knot.IntFramedLink (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) m}
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g) (T : TangleB m 0) :
    slWeightSeries ℂ n (Aarhus.integral T L) *
        ∏ i, slWeightSeries ℂ n (Aarhus.unknotIntegral (g i).sign) =
      slWeightSeries ℂ n (Aarhus.preIntegral T L) := by
  classical
  set w : ℤ → PowerSeries ℂ := fun ε => slWeightSeries ℂ n (Aarhus.unknotIntegral ε)
  set v : ℤ → PowerSeries ℂ := fun ε =>
    slWeightSeries ℂ n (Ring.inverse (Aarhus.unknotIntegral ε))
  have hvw : ∀ ε, v ε * w ε = 1 := slWeightSeries_inverse_unknotIntegral_mul hn
  have hpow : ∀ (x : Space.Completed ℂ) (k : ℕ),
      slWeightSeries ℂ n (x ^ k) = slWeightSeries ℂ n x ^ k := fun x k => by
    simpa using slWeightSeries_prod hn (Finset.range k) fun _ => x
  have hp : ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia =
        #{i | 0 < g i} ∧
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia =
        #{i | ¬0 < g i} := by
    rw [hmat, Matrix.diagonal_map (by simp), Matrix.posInertia_diagonal,
      Matrix.negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
    constructor
    · congr 1
      ext i
      simp
    · congr 1
      ext i
      have := hg i
      simp only [mem_filter, mem_univ, true_and, Int.cast_lt_zero]
      omega
  rw [Aarhus.integral, slWeightSeries_mul hn, slWeightSeries_mul hn, hpow, hpow, hp.1, hp.2,
    ← prod_filter_mul_prod_filter_not univ fun i => 0 < g i,
    prod_congr rfl fun i hi => show w (g i).sign = w 1 by
      rw [Int.sign_eq_one_of_pos (mem_filter.1 hi).2],
    prod_congr rfl fun i hi => show w (g i).sign = w (-1) by
      rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 (mem_filter.1 hi).2) (hg i))],
    prod_const, prod_const]
  calc _ = (v 1 * w 1) ^ #{i | 0 < g i} * (v (-1) * w (-1)) ^ #{i | ¬0 < g i} *
        slWeightSeries ℂ n (Aarhus.preIntegral T L) := by rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [hvw, hvw, one_pow, one_pow, one_mul, one_mul]

end OhtsukiGauss

end
