import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation
import Canon.ToricCode.RandomBond.Magnetisation

/-!
# The magnetisation at both ends of the Nishimori line

On the Nishimori line the mean squared magnetisation of large tori is at least `1 / 2` where one
sign of the bonds has at most the probability `1 / 256`.

## Main results

* `ComparisonTheorems.RandomBond.LineEnds.half_le_of_le`: few negative bonds.
* `ComparisonTheorems.RandomBond.LineEnds.meanSquaredMagnetisation_one_sub`: the other end of the line.
-/

namespace ComparisonTheorems.RandomBond.LineEnds

open Filter Topology ToricCode

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The two ways to write the mean squared magnetisation on the Nishimori line. -/
theorem meanSquaredMagnetisation_eq (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling p) p =
      FurtherNotions.ToricCode.meanSquaredMagnetisation L p := by
  rw [meanSquaredMagnetisation, FurtherNotions.ToricCode.meanSquaredMagnetisation]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rfl

/-- If negative bonds are rare, the spins of large tori are magnetised. -/
theorem half_le_of_le (h₀ : 0 < p) (h₁ : p ≤ 1 / 256) : ∀ᶠ n : ℕ in atTop,
    1 / 2 ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := by
  simp only [meanSquaredMagnetisation_eq]
  exact FurtherNotions.ToricCode.eventually_le_meanSquaredMagnetisation h₀ h₁

/-- Exchanging the probabilities of the two signs of the bonds changes the sign of the coupling, and
the magnetisation stays the same. -/
theorem meanSquaredMagnetisation_one_sub (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling (1 - p)) (1 - p) =
      meanSquaredMagnetisation L (nishimoriCoupling p) p := by
  have hβ : nishimoriCoupling (1 - p) = -nishimoriCoupling p := by
    rw [nishimoriCoupling, nishimoriCoupling, sub_sub_cancel, ← neg_div, ← Real.log_inv, inv_div]
  have hτ : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, bondSigns L (c + 1) = -bondSigns L c :=
    fun c => funext fun e => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e) with h | h <;>
        simp [bondSigns, h, show (1 : ZMod 2) + 1 = 0 from rfl]
  have hw : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
      bernoulliWeight p (c + 1) = bernoulliWeight (1 - p) c := fun c =>
    Finset.prod_congr rfl fun e _ => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
  rw [meanSquaredMagnetisation, meanSquaredMagnetisation]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => ?_
  rw [Equiv.coe_addRight, hw, hτ, hβ]
  simp only [thermalMean, randomBondPartition, Pi.neg_apply, neg_mul, Units.val_neg, Int.cast_neg,
    Finset.sum_neg_distrib, mul_neg]

end ComparisonTheorems.RandomBond.LineEnds
