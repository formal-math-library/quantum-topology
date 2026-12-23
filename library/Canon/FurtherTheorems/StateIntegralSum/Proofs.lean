import Canon.Lemmas.FurtherTheorems.StateIntegral.Evaluation
import Canon.FurtherTheorems.StateIntegralSum.Statements

/-!
# State integrals at rational points as sums over saddles: proof
-/

noncomputable section

open Complex MeasureTheory StateIntegral

-- The statement is elaborated with the instances of `ℂ` that come from `NormedField`.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace FurtherTheorems.StateIntegralSum

/-- The state integral at a rational point as a sum over the saddles of a generic band.

Route: the lemma on integrals of quasi-periodic functions is
`StateIntegral.integral_eq_finsum_saddles`, applied in the band above `s Im w = -1/2`; the
periodicity of the summands moves it to the band of height `h`
(`StateIntegral.finsum_saddles_eq_finsum_saddles`). The evaluation of the quantum dilogarithm is
`StateIntegral.exp_leftExponent_eq`; at the root `z > 1`, which exists for `A + B` even, it holds as
a limit from below (`FurtherTheorems.StateIntegral.tendsto_cutPhi_belowPoint`). -/
theorem value_eq_finsum_saddles_proved (A B : ℕ) (hA : 0 < A) (hAB : A < B) (M N : ℕ) (hM : 0 < M)
    (hN : 0 < N) (hMN : M.Coprime N) (P Q : ℤ) (hPQ : (M : ℤ) * P + N * Q = 1) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
      (∀ w : ℂ, gluingFunction A B (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) →
      (saddles A B s h).Finite ∧
      (∀ w ∈ saddles A B s h,
        exp (2 * Real.pi * b * w) ^ N = exp (2 * Real.pi * s * w) ∧
          exp (2 * Real.pi * w / b) ^ M = exp (2 * Real.pi * s * w)) ∧
      ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand A B b ε) ∧
        value A B b ε =
          exp (Real.pi * I * (B + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
            (s : ℂ)⁻¹ *
            ∑ᶠ w ∈ saddles A B s h,
              let z : ℂ := exp (2 * Real.pi * s * w)
              let θp : ℂ := exp (2 * Real.pi * b * w)
              let θm : ℂ := exp (2 * Real.pi * w / b)
              exp (I * B * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
                  (1 - z) ^ ((B : ℂ) * (2 * N + 1) * (2 * M + 1) / (4 * M * N)) *
                  exp ((A * (2 * Real.pi * s * w - Real.pi * I) - B * log (1 - z)) *
                    (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) /
                ((A + B * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ B *
                  cyclicDilogFull M θm (rootOfUnity N M) ^ B) *
                stateSum A B M N P Q θp θm := by
  intro b s h _ _ hgen
  have hs : 0 < s := ratS_pos hM hN
  have hb : 0 < b := ratB_pos hM hN
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hbs : b * s = M := by rw [show b = M / s from ratB_eq_div hM hN, div_mul_cancel₀ _ hs.ne']
  have hbN : b * N = s := mul_right_cancel₀ hs.ne' <| by
    rw [show s * s = M * N from ratS_mul_self M N]; linear_combination (N : ℝ) * hbs
  refine ⟨finite_saddles hA hAB hs.ne', fun w _ => ⟨?_, ?_⟩, fun ε hε hε' =>
    ⟨integrable_integrand hA hAB hb hε hε', ?_⟩⟩
  · rw [← exp_nat_mul, ← hbN]
    push_cast
    ring_nf
  · rw [← exp_nat_mul, ← ofReal_natCast M, ← hbs]
    push_cast
    field_simp
  · simp only [div_mul_eq_mul_div]
    exact StateIntegral.value_eq_finsum_principal hA hAB hM hN hMN hPQ hgen hε hε'

end FurtherTheorems.StateIntegralSum

end
