/-
The colours are separated by the framings.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.FramingTwist
import Canon.Lemmas.WRT.OhtsukiSeries.ExpCharacters

/-!
# Separation of the colours by the framings

The weight in a sum of irreducible representations of different dimensions is a sum over the
colourings of the components.  As the framings act on each summand by a different exponential,
equality of the sums for all framings gives equality for every colouring.

## Main results

* `Kontsevich.colouredSeries_finalFramedIntegral_eq_of_forall_sum_eq`
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Jacobi ChordDiagram SlTwoTrace

variable {m J : ℕ}

/-- If, for all framings, the sums over the colourings agree with series that change with the
framings as the coloured brackets do, then the weight series agree for every colouring.  The
scalar `-1 / 2` is that of the Killing form. -/
theorem colouredSeries_finalFramedIntegral_eq_of_forall_sum_eq
    (D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    {n : Fin J → ℕ} (hn : ∀ j, n j ≠ 0) (hinj : Function.Injective n)
    (f₀ : Fin m → ℤ) (B : (Fin m → Fin J) → PowerSeries ℂ)
    (h : ∀ f : Fin m → ℤ,
      ∑ κ : Fin m → Fin J, colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
          (finalFramedIntegral D f) =
        ∑ κ : Fin m → Fin J,
          PowerSeries.rescale (∑ i, ((f i : ℂ) - f₀ i) * (((n (κ i) : ℂ) ^ 2 - 1) / 16))
            (PowerSeries.exp ℂ) * B κ)
    (κ : Fin m → Fin J) :
    colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
      (finalFramedIntegral D f₀) = B κ := by
  set q : (Fin m → Fin J) → Fin m → ℂ := fun κ i => ((n (κ i) : ℂ) ^ 2 - 1) / 16
  set W : (Fin m → Fin J) → PowerSeries ℂ := fun κ =>
    colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
      (framedIntegral.toFramed (finalIntegral.ofMorse D))
  set E : (Fin m → ℂ) → (Fin m → Fin J) → PowerSeries ℂ := fun f κ =>
    PowerSeries.rescale (∑ i, f i * q κ i) (PowerSeries.exp ℂ)
  have hS : ∀ (f : Fin m → ℤ) (κ : Fin m → Fin J),
      colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
        (finalFramedIntegral D f) = E (fun i => (f i : ℂ)) κ * W κ := fun f κ => by
    rw [colouredSeries_finalFramedIntegral _ _ fun i => hn (κ i)]
    simp only [E, q, W]
    congr 3
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : Function.Injective q := fun κ κ' e => funext fun i => hinj (by
    have e2 : ((n (κ i) ^ 2 : ℕ) : ℂ) = ((n (κ' i) ^ 2 : ℕ) : ℂ) := by
      have := congrFun e i
      simp only [q] at this
      push_cast
      linear_combination 16 * this
    exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective e2))
  have hadd : ∀ f g κ, E f κ * E g κ = E (fun i => f i + g i) κ := fun f g κ => by
    simp only [E, PowerSeries.exp_mul_exp_eq_exp_add, ← Finset.sum_add_distrib, add_mul]
  have hzero : W κ - E (fun i => -(f₀ i : ℂ)) κ * B κ = 0 := by
    refine PowerSeries.eq_zero_of_forall_sum_rescale_exp_mul_eq_zero hq
      (a := fun κ => W κ - E (fun i => -(f₀ i : ℂ)) κ * B κ) (fun f => ?_) κ
    change ∑ κ, E (fun i => (f i : ℂ)) κ * _ = 0
    simp only [mul_sub, ← mul_assoc, hadd, Finset.sum_sub_distrib]
    rw [← sub_self (∑ κ : Fin m → Fin J, colouredSeries
      (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2)) (finalFramedIntegral D f))]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun κ _ => (hS f κ).symm) ?_
    rw [h f]
    simp only [E, q, sub_eq_add_neg]
  rw [hS, sub_eq_zero.1 hzero, ← mul_assoc, hadd]
  simp [E]

end Kontsevich

end
