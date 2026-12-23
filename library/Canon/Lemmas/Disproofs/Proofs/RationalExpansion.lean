import Canon.Lemmas.Disproofs.Proofs.LogarithmicGrowth

/-!
# The asymptotic expansion conjecture in its printed form

No expansion with rational exponents, integral steps and complex amplitudes, zero among them, exists
for all manifolds.  The positive amplitudes of the printed form are a special case.
-/

noncomputable section

namespace Disproofs

open Filter Asymptotics QuantumGroup
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

/-- **The conjecture of the asymptotic expansion, as we formalise it, fails in Lean** with
rational exponents `d_j`, integral steps and complex amplitudes `b_j`, which may be zero: there is a closed
oriented 3-manifold without such an expansion for `SU(2)`. -/
theorem not_forall_exists_rational_expansion :
    ¬ ∀ {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
      (_ : Gauge.IsCompactSimplyConnectedSimple G) {ι : Type} [Fintype ι] [DecidableEq ι]
      (C : CartanDatum ι) (_ : C.IsSimple) (_ : Gauge.HasCartanType G C.cartan)
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M)
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
      (_ : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
        Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
        Set.range (fun j => (c j : AddCircle (1 : ℝ))) = Gauge.flatChernSimonsValues o G ∧
        ∀ τ τ₀ : ℕ → ℂ,
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o (τ k)) →
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
            (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) N oN (τ₀ k)) →
          ∃ (d : Fin (m + 1) → ℚ) (b : Fin (m + 1) → ℂ) (a : Fin (m + 1) → ℕ → ℂ),
            ∀ E : ℕ, ∃ cE : ℝ, ∀ k : ℕ,
              ‖τ k / τ₀ k -
                  ∑ j, Complex.exp (2 * Real.pi * Complex.I * (k + C.dualCoxeterNumber) * c j) *
                    (((k + C.dualCoxeterNumber : ℝ) ^ (d j : ℝ) : ℝ) : ℂ) * b j *
                    (1 + ∑ e ∈ Finset.Icc 1 E,
                      a j e * (((k + C.dualCoxeterNumber : ℝ) ^ (-(e : ℝ)) : ℝ) : ℂ))‖ ≤
                cE * (k + C.dualCoxeterNumber : ℝ) ^ ((⨆ j, (d j : ℝ)) - (E + 1)) := by
  intro H
  obtain ⟨M, _, _, _, o, N, _, _, _, oN, τ, τ₀, x, _, _, _, hN, hτ, hτ₀, hno⟩ :=
    exists_value_not_isBigO_sub_sum_phase
  obtain ⟨m, c, -, -, -, hexp⟩ := H (Matrix.specialUnitaryGroup (Fin 2) ℂ)
    Gauge.isCompactSimplyConnectedSimple_su_two (CartanDatum.typeA 1)
    QuantumInvariant.isSimple_typeA_one Gauge.exists_serre_iso_sl2 o oN hN
  obtain ⟨d, b, a, hbound⟩ := hexp τ τ₀ hτ hτ₀
  have hh : (CartanDatum.typeA 1).dualCoxeterNumber = 2 := by
    rw [CartanDatum.typeA_dualCoxeterNumber]
  simp only [hh, Nat.cast_ofNat] at hbound
  -- enough orders, so that the error is below the exponent `x`
  obtain ⟨E, hE⟩ := exists_nat_gt ((⨆ j, (d j : ℝ)) - x - 1)
  obtain ⟨cE, hcE⟩ := hbound E
  refine hno (ι := Fin (m + 1) × Fin (E + 1))
    (fun p => Complex.exp (2 * π * Complex.I * 2 * c p.1) * b p.1 *
      if (p.2 : ℕ) = 0 then 1 else a p.1 p.2)
    (fun p => Complex.exp (2 * π * Complex.I * c p.1)) (fun p => (d p.1 : ℝ) - (p.2 : ℕ))
    (fun p => by simp [Complex.norm_exp]) ?_
  have hexpand : ∀ k : ℕ, ∀ j : Fin (m + 1),
      Complex.exp (2 * π * Complex.I * (k + 2) * c j) *
        ((((k : ℝ) + 2) ^ (d j : ℝ) : ℝ) : ℂ) * b j *
        (1 + ∑ e ∈ Finset.Icc 1 E, a j e * ((((k : ℝ) + 2) ^ (-(e : ℝ)) : ℝ) : ℂ)) =
      ∑ e : Fin (E + 1), Complex.exp (2 * π * Complex.I * 2 * c j) * b j *
        (if (e : ℕ) = 0 then 1 else a j e) * Complex.exp (2 * π * Complex.I * c j) ^ k *
          ((((k : ℝ) + 2) ^ ((d j : ℝ) - (e : ℕ)) : ℝ) : ℂ) := fun k j => by
    have hr : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hexp : Complex.exp (2 * π * Complex.I * (k + 2) * c j) =
        Complex.exp (2 * π * Complex.I * 2 * c j) * Complex.exp (2 * π * Complex.I * c j) ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [Fin.sum_univ_eq_sum_range fun e => Complex.exp (2 * π * Complex.I * 2 * c j) * b j *
        (if e = 0 then 1 else a j e) * Complex.exp (2 * π * Complex.I * c j) ^ k *
          ((((k : ℝ) + 2) ^ ((d j : ℝ) - e) : ℝ) : ℂ), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot E.succ_pos, ← Finset.Ico_succ_right_eq_Icc, hexp, mul_add,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp; ring) (Finset.sum_congr rfl fun e he => ?_)
    have he0 : e ≠ 0 := by have := (Finset.mem_Ico.1 he).1; omega
    rw [if_neg he0, sub_eq_add_neg, Real.rpow_add hr]
    push_cast
    ring
  refine IsBigO.trans (IsBigO.of_bound cE (Eventually.of_forall fun k => ?_))
    (ConjectureProofs.AsymptoticExpansion.isLittleO_level_rpow 2
      (by linarith : (⨆ j, (d j : ℝ)) - (E + 1) < x)).isBigO
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), Fintype.sum_prod_type,
    ← Finset.sum_congr rfl fun j _ => hexpand k j]
  exact hcE k

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
