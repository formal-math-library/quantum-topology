/-
The weight series of the final framed integral and the framings.
-/
import Canon.Lemmas.Jacobi.SO3Colours.DirectSum
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.LieSuper.SlTwoTrace.Casimir
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The weights of the framed integral in the representations of `sl_2`

With the spin matrices of dimension `n i` on the circle `i` the weight series of the final framed
integral is the exponential of the framings times the Casimir scalars, times the weight series
of the integral lifted with framings zero.

## Main results

* `Kontsevich.colouredSeries_expTheta`
* `Kontsevich.colouredSeries_finalFramedIntegral`
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Jacobi ChordDiagram SlTwoTrace

variable {m : ℕ} (n : Fin m → ℕ) (z : ℂ)

/-- The weight series of the exponential of the diagram with one chord. -/
theorem colouredSeries_expTheta {N : ℕ} (hN : N ≠ 0) (w : ℂ) :
    colouredSeries (isSpinFamily_spinMatrix fun _ : Fin 1 => N) z
        (framedIntegral.expTheta w) =
      PowerSeries.C (N : ℂ) *
        PowerSeries.rescale (w * z * (-((N : ℂ) ^ 2 - 1) / 4)) (PowerSeries.exp ℂ) := by
  ext d
  rw [coeff_colouredSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, ChordDiagram.Space.Completed.term, framedIntegral.expTheta, map_smul,
    colouredChordWeight_theta_pow _ (Nat.cast_ne_zero.2 hN) (sum_spinMatrix_mul_self N)
      (exists_eq_smul_one_of_forall_commute N)]
  simp only [smul_eq_mul, map_div₀, map_one, map_natCast, mul_pow]
  ring

/-- The framings enter the weight series of the final framed integral through an exponential. -/
theorem colouredSeries_finalFramedIntegral (hn : ∀ i, n i ≠ 0)
    (D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (f : Fin m → ℤ) :
    colouredSeries (isSpinFamily_spinMatrix n) z (finalFramedIntegral D f) =
      PowerSeries.rescale (∑ i, (f i : ℂ) * (z * (-((n i : ℂ) ^ 2 - 1) / 4) / 2))
          (PowerSeries.exp ℂ) *
        colouredSeries (isSpinFamily_spinMatrix n) z
          (framedIntegral.toFramed (finalIntegral.ofMorse D)) := by
  rw [finalFramedIntegral_eq_foldr_toFramed,
    colouredSeries_foldr_connectedSum _ _ (fun i => Nat.cast_ne_zero.2 (hn i))
      (fun i => exists_eq_smul_one_of_forall_commute (n i))]
  refine congrArg (· * _) ?_
  have e : ∀ i, PowerSeries.C (n i : ℂ)⁻¹ * colouredSeries
      ((isSpinFamily_spinMatrix n).single i) z (framedIntegral.expTheta ((f i : ℂ) / 2)) =
      PowerSeries.rescale ((f i : ℂ) * (z * (-((n i : ℂ) ^ 2 - 1) / 4) / 2))
        (PowerSeries.exp ℂ) := fun i => by
    change PowerSeries.C (n i : ℂ)⁻¹ * colouredSeries
      (isSpinFamily_spinMatrix fun _ : Fin 1 => n i) z _ = _
    rw [colouredSeries_expTheta z (hn i), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hn i)), map_one, one_mul]
    congr 2
    ring
  simp only [e]
  rw [← Fin.prod_univ_def]
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, ih,
      PowerSeries.exp_mul_exp_eq_exp_add]

end Kontsevich

end
