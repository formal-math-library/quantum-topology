/-
The surgery value of U(N) on a Seifert homology sphere as integral term and residue terms.
-/
import Canon.ChernSimons.SeifertEigenvalue.Proofs.Evaluation
import Canon.Lemmas.FurtherTheory.SeifertResidueSplitting

/-!
# The Gaussian splitting for every rank

For `H = ± 1` and pairwise coprime `p_j` the constants of the surgery sum times its summand are
those of the functions `f(β, x)`.  So the sum over the regular weights is the signed sum of the
surgery sums of these functions, and the integral term less the residue terms on the walls.

## Main results

* `ChernSimons.regularWeightSum_eq_sum_seifertSurgerySum`
* `ChernSimons.sum_seifertSurgerySum_eq_trivialContribution_sub`
-/

noncomputable section

open Finset FurtherTheory FurtherTheory.SeifertSplitting
open scoped Real

namespace ChernSimons

variable {n N K : ℕ}

open Classical in
/-- **The surgery sum.**  The sum of the summand over the regular weights is, with its constants,
the signed sum of the surgery sums of the functions `f(β, x)`. -/
theorem regularWeightSum_eq_sum_seifertSurgerySum (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0) (c : ℤ) :
    (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) * regularWeightSum N k p q c =
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) *
          ((weightShift N k c : ℂ) / 2) ^ 2) / (((k + N) * ∏ m, p m : ℕ) : ℂ)) *
        ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertSurgerySum k p q (fibrePoint p q ((weightShift N k c : ℂ) / 2) w) := by
  have hfilter : (univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
      ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((m i : ℕ) : ℤ) - ((m j : ℕ) : ℤ)) =
      univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
        (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N) := by
    refine filter_congr fun m _ => ?_
    rw [show (fun i => ((m i : ℕ) : ℝ)) = fun i => (((m i : ℕ) : ℤ) : ℝ) + 0 by simp,
      translate_mem_seifertWalls_iff hl]
    simp only [not_exists, not_and]
  rw [sum_seifertSurgerySum_eq_sum_summand k p q hp, regularWeightSum]
  exact congrArg _ (sum_congr hfilter fun _ _ => rfl)

open SurgerySplitting (dualLine) in
/-- **The Gaussian splitting.**  The signed sum of the surgery sums, with its constants, is the
contribution of the trivial connection less the residue terms on the walls. -/
theorem sum_seifertSurgerySum_eq_trivialContribution_sub (hn : n = K + 2) (hN : 1 ≤ N) (k : ℕ)
    (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) (hq : ∀ j, IsCoprime (q j) (p j : ℤ))
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) {δ C : ℂ}
    (hδ : δ = (weightShift N k (∏ m, p m : ℕ) : ℂ) / 2)
    (hC : C = seifertSurgeryPrefactor N k p q * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ))) :
    C * ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
        seifertSurgerySum k p q (fibrePoint p q δ w) =
      seifertTrivialContribution N k p q (dualLine (seifertH p q)) - C * ∑ j : Fin N,
        ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) j,
          rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin (N - (j + 1)) → ℂ =>
            seifertResidueTerms
              (fun z : Fin 1 → ℂ =>
                fibreSum k p q δ (Function.update (puncturedPoint j r y) j (z 0)))
              (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r (puncturedPoint j r y)) := by
  have hl : k + N ≠ 0 := by omega
  have hd := even_weightShift_add_pairs hN k p q hp hcop hq hH
  have hint : Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ)) *
      (rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin N → ℂ =>
        fibreSum k p q δ fun i => y i - 1 / 2) =
      (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        rotatedContourIntegral (N := N) (dualLine (seifertH p q))
          (seifertSurgerySummand k p q) := by
    rw [← SurgerySplitting.rotatedContourIntegral_summand_translate hn k p q hl hp hH
      (((weightShift N k (∏ m, p m : ℕ) : ℝ) - 1) / 2)]
    simp only [rotatedContourIntegral, mul_left_comm _ (dualLine (seifertH p q) ^ N),
      ← MeasureTheory.integral_const_mul]
    refine congrArg _ (funext fun u => ?_)
    rw [← seifertSurgerySummand_add_eq_fibreSum k p q hp]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun i => ?_)))
    rw [hδ]
    push_cast
    ring
  rw [hδ, sum_seifertSurgerySum_eq_integral_sub_residueTerms hn k p q hl hp hH hd, ← hδ, mul_sub,
    seifertTrivialContribution_eq_summand k p q hp, ← hint, hC]
  ring

end ChernSimons

end
