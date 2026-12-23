/-
Further asymptotics of the coloured Jones polynomials of a knot: proofs.
-/
import Canon.ColoredJones.Asymptotics.Proofs
import Canon.Lemmas.FurtherTheorems.ColouredJonesAsymptotics.StrongExpansion
import Canon.FurtherTheorems.ColouredJonesAsymptotics.Statements

/-!
# Further asymptotics of the coloured Jones polynomials of a knot: proofs

Both statements of `Canon.FurtherTheorems.ColouredJonesAsymptotics.Statements` follow from the proofs
of `Canon.ColoredJones.Asymptotics`.
-/

open scoped Manifold Topology

open Filter LaurentPolynomial ColoredJones

namespace FurtherTheorems.ColouredJonesAsymptotics

attribute [local instance 10000] NormedField.toNormedCommRing InnerProductSpace.toNormedSpace
attribute [local instance 10001] PiLp.normedSpace Real.normedCommRing

/-- The strong expansion of the coloured Jones polynomials with Rozansky's coefficients, proved.

Route: Garoufalidis and Lê deduce it from Rozansky's weak expansion, from bounds on Habiro's
cyclotomic expansion and from the lemma that bounded holomorphic functions converge strongly where
they converge weakly.  None of these is used: the uniform expansion with the same coefficients,
proved on the state sum of a braid (`ColoredJones.exists_forall_norm_eval_exp_sub_sum_le_proved`),
bounds the error after the terms `k ≤ N` by `C (|z|/n)^{N+1}`.  So the rescaled remainders extend
to `0` (`differentiableOn_update_rescaledRemainder`) and converge uniformly on bounded sets
(`tendstoUniformlyOn_update_rescaledRemainder`).  The weak expansion follows from the strong one,
since derivatives converge with holomorphic functions (`tendstoLocallyUniformlyOn_iteratedDeriv`).
There is exactly one normalised Alexander polynomial by
`ColoredJones.exists_tendsto_eval_exp_inv_alexander_proved`. -/
theorem exists_tendstoUniformlyOn_expansion_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      let e : ℂ → ℂˣ := fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
      let f : ℕ → ℂ → ℂ := fun n z =>
        eval₂ (Int.castRingHom ℂ) (e (z / (4 * n))) (invert (ofLink K n))
      ∃ (P : ℕ → ℚ[T;T⁻¹]) (U : Set ℂ), P 0 = 1 ∧ IsOpen U ∧ 0 ∈ U ∧
        (∀ z ∈ U, eval₂ (Int.castRingHom ℂ) (e z) Δ ≠ 0) ∧
        let R : ℕ → ℂ → ℂ := fun k z =>
          eval₂ (Rat.castHom ℂ) (e z) (P k) / eval₂ (Int.castRingHom ℂ) (e z) Δ ^ (2 * k + 1)
        ∀ N : ℕ, ∃ g : ℕ → ℂ → ℂ,
          (∀ n : ℕ, 1 ≤ n → DifferentiableOn ℂ (g n) U ∧ ∀ z ∈ U, z ≠ 0 →
            g n z = (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k)) ∧
          (∀ S ⊆ U, IsCompact S → TendstoUniformlyOn g (R N) atTop S) ∧
          ∀ j : ℕ, Tendsto (fun n => iteratedDeriv j (g n) 0) atTop
            (𝓝 (iteratedDeriv j (R N) 0)) := by
  obtain ⟨-, U, hU, h0, -, Δ, P, hΔ, hP, hne, hb⟩ := exists_forall_norm_eval_exp_sub_sum_le_proved K
  obtain ⟨h4, huniq, -⟩ := exists_tendsto_eval_exp_inv_alexander_proved K
  refine ⟨h4, huniq, fun Δ' hΔ' => ?_⟩
  obtain rfl : Δ' = Δ := huniq.unique hΔ' hΔ
  intro e f
  refine ⟨P, U, hP, hU, h0, hne, ?_⟩
  intro R N
  obtain ⟨C, -, hC⟩ := hb N
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) U :=
    (MelvinMorton.differentiable_eval₂_expU _ (differentiable_id.div_const _) _).differentiableOn
  have hR (k : ℕ) : DifferentiableOn ℂ (R k) U :=
    (MelvinMorton.differentiable_eval₂_expU _ differentiable_id _).differentiableOn.div
      ((MelvinMorton.differentiable_eval₂_expU _ differentiable_id _).differentiableOn.pow _)
      fun z hz => pow_ne_zero _ (hne z hz)
  have hg (n : ℕ) (hn : 1 ≤ n) := differentiableOn_update_rescaledRemainder
    (N := N) hU h0 hn (hf n) hR fun z hz => hC z hz n hn
  have hlim (S : Set ℂ) (hSU : S ⊆ U) (hS : IsCompact S) :=
    tendstoUniformlyOn_update_rescaledRemainder (f := f) (R := R) hC hSU hS.isBounded
  refine ⟨_, fun n hn => ⟨hg n hn, fun z _ hz => Function.update_of_ne hz _ _⟩, hlim, fun j => ?_⟩
  exact (tendstoLocallyUniformlyOn_iteratedDeriv hU
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hlim)
    ((eventually_ge_atTop 1).mono hg) j).tendsto_at h0

/-- The exponential bound on the `ℓ¹`-norm of the coloured Jones polynomials, proved.

Route: the source bounds a state sum of a diagram of the knot term by term.  The same is done for
a braid that presents the knot in `ColoredJones.exists_forall_abs_coeff_le_pow_proved`, which
contains this bound. -/
theorem exists_forall_sum_abs_coeff_le_pow_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
      ∑ j ∈ (invert (ofLink K n)).coeff.support, |((invert (ofLink K n)).coeff j : ℝ)| ≤ A ^ n := by
  obtain ⟨A, -, hA⟩ := exists_forall_abs_coeff_le_pow_proved K
  exact ⟨A, fun n hn => ⟨(hA n hn).1, (hA n hn).2.2⟩⟩

end FurtherTheorems.ColouredJonesAsymptotics
