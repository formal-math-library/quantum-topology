/-
The theorem of Fang and Zong for annuli with the potential as printed.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Annulus
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.AnnulusPotential
import Canon.Lemmas.FurtherNotions.AnnulusForm

/-!
# The printed annulus potential

Fang and Zong print `∫∫ C` for the annulus potential `W₀,₂` of the mirror curve of a torus-knot
brane.  Its coefficients are those of `GromovWitten.TorusKnotBrane.annulusPotential` times the sums
of the windings, and with it the theorem on the annuli, as we formalise it, fails for every torus knot.

## Main results

* `Checks.TorusKnotLiteralAnnulus.hasDivisiblePart`: the coefficients of `∫∫ C`.
* `Checks.TorusKnotLiteralAnnulus.not_hasSum`: the theorem on the annuli fails for `∫∫ C`.
-/

noncomputable section

namespace Checks.TorusKnotLiteralAnnulus

open Filter FurtherTheory.TorusKnotBrane GromovWitten GromovWitten.TorusKnotBrane
open Homfly.TorusKnot FurtherNotions.AnnulusForm TopologicalRecursion
open scoped Topology

/-- **The coefficients of `∫∫ C`** are those of the annulus potential times the sums of the
windings. -/
theorem hasDivisiblePart {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ} (hρ : IsMirrorCoordinate P Q q ρ)
    {a : (Fin 2 → ℕ) → ℂ} (ha : HasDivisiblePart Q (annulusPotential ⟨ρ, hρ⟩) a) :
    HasDivisiblePart Q (potential fun t => form (fun U => -logDeriv (mirrorX P Q q) U) (ρ (t 0))
      (ρ (t 1)) * (deriv ρ (t 0) * deriv ρ (t 1))) fun μ => ((μ 0 + μ 1 : ℕ) : ℂ) * a μ := by
  obtain ⟨c, hc, hac⟩ := hasDivisiblePart_scalingForm hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2.1 ha
  refine ⟨c, ?_, hac⟩
  filter_upwards [hc, eventually_hasDerivAt_annulusPotential hρ,
    eventually_deriv_annulusPotential hρ.2.1 hρ.2.2.1 hρ.2.2.2.1 hρ.1] with η h h1 h2
  rwa [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hρ.1.ne') (h1.unique h2)] at h

variable {P Q : ℕ}

/-- In degree zero the annuli with both windings one are counted by a number other than zero. -/
theorem openInvariant_annulus_ne_zero (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    openInvariant P Q 0 0 (fun _ : Fin 2 => 1) ≠ 0 := by
  have h := openInvariant_annulus hP hQ hPQ one_pos one_pos 0
  rw [show ![1, 1] = fun _ : Fin 2 => 1 by ext i; fin_cases i <;> rfl] at h
  rw [h]
  refine mul_ne_zero (div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by norm_num))) (by norm_num))
    (ne_of_gt (Finset.sum_pos (fun i _ => ?_) ⟨0, by simpa using hQ⟩))
  have hc (n : ℕ) : 0 < (ratioPoly (P * 1) n).coeff 0 := by
    rw [coeff_ratioPoly, if_pos n.zero_le, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  rw [Polynomial.mul_coeff_zero]
  exact mul_pos (by positivity) (mul_pos (hc _) (hc _))

/-- **The annulus potential, as we read it, fails** the theorem on the annuli: no value of the series in
`τ₁` of the annulus potential, at the windings one, is `-Q²` times the coefficient of `∫∫ C`. -/
theorem not_hasSum (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
      ∀ ρ, IsMirrorCoordinate P Q q ρ → ∀ a : (Fin 2 → ℕ) → ℂ,
        HasDivisiblePart Q (potential fun t => form (fun U => -logDeriv (mirrorX P Q q) U) (ρ (t 0))
          (ρ (t 1)) * (deriv ρ (t 0) * deriv ρ (t 1))) a →
        ∀ τ : ℂ, Complex.exp τ = q → ∀ f : ℕ → ℂ,
          (∀ d, HasSum (fun ℓ => ((MvPowerSeries.coeff (Finsupp.single 1 ℓ)
            (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
              (openPotential P Q 0 2))) : ℚ) : ℂ) * τ ^ ℓ) (f d)) →
          ¬ HasSum f ((-1) ^ ((0 : ℤ) - 1 + 2) * (Q : ℂ) ^ 2 * a fun _ => 1) := by
  obtain ⟨ε, hε, H⟩ := exists_hasDivisiblePart_annulusPotential hP hQ hPQ
  have hc : Continuous fun q : ℂ => ∑ d ∈ Finset.range (Q * (1 + 1) + 1),
      ((openInvariant P Q 0 d fun _ : Fin 2 => 1 : ℚ) : ℂ) * q ^ d := by fun_prop
  obtain ⟨ε', hε', H'⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne (x := 0)
    (y := 0) (by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun d _ => by simp, zero_add, pow_zero,
        mul_one]
      exact_mod_cast openInvariant_annulus_ne_zero hP hQ hPQ))
  refine ⟨min ε ε', lt_min hε hε', fun q hq0 hq => ?_⟩
  obtain ⟨h1, h⟩ := H q hq0 (hq.trans_le (min_le_left _ _))
  refine ⟨h1, fun ρ hρ a ha τ hτ f hf hS => ?_⟩
  obtain ⟨b, hb, hw⟩ := h ρ hρ
  have hab : a (fun _ => 1) = 2 * b fun _ => 1 := by
    obtain ⟨c, hc, hac⟩ := ha
    obtain ⟨c', hc', hac'⟩ := hasDivisiblePart hρ hb
    have hcc := coeff_eq_zero_of_hasSum (c := fun e => c e - c' e) (by
      filter_upwards [hc, hc'] with η h h'
      simpa [sub_mul] using h.sub h')
    rw [hac, sub_eq_zero.1 (congrFun hcc fun _ => Q * 1), ← hac']
    norm_num
  obtain ⟨f', hf', hS'⟩ := hasSum_openPotential hP (isGlued_zero hP hQ hPQ) q (h := 1)
    (s := -(Q : ℂ) ^ 2) (a := fun μ => if ∀ i, 0 < μ i then b μ else 0)
    (fun μ ⟨i, hi⟩ => if_neg fun h => (h i).ne' hi)
    (fun w => by
      rw [if_pos fun i => (w i).pos, hw, ← Fin.sum_univ_two fun i => (w i : ℕ),
        sum_openInvariant hP hQ hPQ]
      simp) (fun _ => 1) τ hτ
  obtain rfl : f' = f := funext fun d => (hf' d).unique (hf d)
  have e := hS.unique hS'
  rw [if_pos fun _ => one_pos, hab, show (0 : ℤ) - 1 + 2 = 1 by norm_num, zpow_one] at e
  have e' : -(Q : ℂ) ^ 2 * b (fun _ => 1) = 0 := by linear_combination e
  have hw1 := hw fun _ => 1
  refine H' (by rw [dist_zero_right]; exact hq.trans_le (min_le_right _ _)) (hw1.symm.trans e')

end Checks.TorusKnotLiteralAnnulus
