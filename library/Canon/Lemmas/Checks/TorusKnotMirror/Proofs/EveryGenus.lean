/-
The sign with the printed kernel of Fang and Zong, in every genus.
-/
import Canon.Lemmas.Checks.TorusKnotMirror.Proofs.PrintedKernel
import Canon.Lemmas.Checks.TorusKnotMirror.PsiPositive

/-!
# The sign, as we read it, fails in Lean in every genus

With the kernel as we read it, the sign `(-1)^(g-1+n)` between the open potentials of the brane of a torus
knot and the potentials of the curve fails in Lean for every genus `g` and every odd number `n` of
boundaries.

## Main result

* `Checks.TorusKnotMirror.not_exists_hasDivisiblePart`.
-/

noncomputable section

namespace Checks.TorusKnotMirror

open Filter GromovWitten.TorusKnotBrane StatementNotions.TorusKnotMirror TopologicalRecursion
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ}

/-- The open potential of genus `g` with `n` boundaries has at the windings `μ` the sum `S` for
`q`: with `τ₀ = 0` and `τ₁` any logarithm of `q`, summed first in `τ₁` and then over the degrees. -/
def HasOpenSum (P Q g n : ℕ) (μ : Fin n → ℕ) (q S : ℂ) : Prop :=
  ∀ τ : ℂ, Complex.exp τ = q → ∃ f : ℕ → ℂ,
    (∀ d, HasSum (fun ℓ => ((MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) (openPotential P Q g n))) : ℚ) : ℂ) *
        τ ^ ℓ) (f d)) ∧ HasSum f S

/-- At positive windings the sum is the series of the invariants in `q`. -/
theorem HasOpenSum.hasSum (hP : 0 < P) (hQ : 0 < Q) {g n : ℕ} {μ : Fin (n + 1) → ℕ}
    (hμ : ∀ i, 0 < μ i) {q S : ℂ} (hq : q ≠ 0) (h : HasOpenSum P Q g (n + 1) μ q S) :
    HasSum (fun d => ((openInvariant P Q g d μ : ℚ) : ℂ) * q ^ d) S := by
  obtain ⟨f, hf, hS⟩ := h _ (Complex.exp_log hq)
  refine hS.congr_fun fun d => ?_
  have he := ((NormedSpace.expSeries_div_hasSum_exp ((d : ℂ) * Complex.log q)).mul_left
    ((openInvariant P Q g d μ : ℚ) : ℂ))
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_nat_mul, Complex.exp_log hq] at he
  refine (he.congr_fun fun ℓ => ?_).unique (hf d)
  rw [coeff_openPotential hP hQ hμ]
  push_cast
  rw [mul_pow]
  ring

/-- Divisible parts are unique. -/
theorem hasDivisiblePart_unique {n : ℕ} {W : (Fin n → ℂ) → ℂ} {a b : (Fin n → ℕ) → ℂ}
    (ha : HasDivisiblePart Q W a) (hb : HasDivisiblePart Q W b) : a = b := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨c', hc', hb⟩ := hb
  have h := coeff_eq_zero_of_hasSum (c := fun e => c e - c' e) (by
    filter_upwards [hc, hc'] with η h h'
    simpa [sub_mul] using h.sub h')
  funext μ
  rw [ha, hb]
  exact sub_eq_zero.1 (congrFun h fun i => Q * μ i)

/-- A power series that converges near `0` and does not vanish there has no zero nearby. -/
theorem eventually_not_hasSum_zero {c : ℕ → ℂ} (hc : c 0 ≠ 0)
    (hs : ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun d => c d * q ^ d) :
    ∀ᶠ q in 𝓝 (0 : ℂ), ¬HasSum (fun d => c d * q ^ d) 0 := by
  have hf : HasFPowerSeriesAt (fun q => ∑' d, c d * q ^ d) (FormalMultilinearSeries.ofScalars ℂ c)
      0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hs] with q hq
    simpa [mul_comm] using hq.hasSum
  have h0 : ∑' d, c d * (0 : ℂ) ^ d ≠ 0 := by
    rwa [tsum_eq_single 0 fun d hd => by simp [hd], pow_zero, mul_one]
  filter_upwards [hf.continuousAt.eventually_ne h0] with q hq h
  exact hq h.tsum_eq

/-- **The sign, as we formalise it, fails in Lean in every genus and for every odd `n`** with the kernel as we read it,
that of `X = e^(-x)` and `Y = e^(-y)`. -/
theorem not_exists_hasDivisiblePart (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1) {g n : ℕ} (hn : Odd n) (hs : 2 < 2 * g + n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := fun U => -logDeriv (mirrorX P Q q) U
      let dy := fun U => -logDeriv (mirrorY γ δ q) U
      ∀ R σ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, IsMirrorCoordinate P Q q ρ →
        ¬∃ a, HasDivisiblePart Q (fun η => potential (ω g n) fun i => ρ (η i)) a ∧
          ∀ μ, HasOpenSum P Q g n μ q ((-1) ^ ((g : ℤ) - 1 + n) * (Q : ℂ) ^ n * a μ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.pos; omega⟩
  obtain ⟨μ, hμ, hne⟩ := exists_openInvariant_ne_zero hP hQ hs
  obtain ⟨ε, hε, H⟩ := Checks.TorusKnotPrintedKernel.exists_hasDivisiblePart hP hQ hPQ hdet
  have hsum : ∀ᶠ q in 𝓝 (0 : ℂ),
      Summable fun d => ((openInvariant P Q g d μ : ℚ) : ℂ) * q ^ d := by
    filter_upwards [Metric.ball_mem_nhds 0 hε] with q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact summable_of_ne_finset_zero (s := {0}) fun d hd => by
        simp [Finset.notMem_singleton.1 hd]
    · obtain ⟨⟨R, σ, ω, hω⟩, ⟨ρ, hρ⟩, h⟩ := H q hq0 (mem_ball_zero_iff.1 hq)
      obtain ⟨a, -, ha⟩ := h R σ ω hω ρ hρ g (m + 1) m.succ_pos hs
      exact (HasOpenSum.hasSum hP hQ hμ hq0 (ha μ)).summable
  obtain ⟨ε', hε', H'⟩ := Metric.eventually_nhds_iff.1 (eventually_not_hasSum_zero
    (c := fun d => ((openInvariant P Q g d μ : ℚ) : ℂ)) (Rat.cast_ne_zero.2 hne) hsum)
  refine ⟨min ε ε', lt_min hε hε', fun q hq0 hq R σ ω hω ρ hρ ⟨b, hb, hS⟩ => ?_⟩
  obtain ⟨a, ha, ha'⟩ := (H q hq0 (hq.trans_le (min_le_left _ _))).2.2 R σ ω hω ρ hρ g (m + 1)
    m.succ_pos hs
  obtain rfl := hasDivisiblePart_unique ha hb
  have h1 := HasOpenSum.hasSum hP hQ hμ hq0 (ha' μ)
  have h2 := (hS μ).hasSum hP hQ hμ hq0
  rw [zpow_add₀ (by norm_num), zpow_natCast, hn.neg_one_pow, mul_neg_one, neg_mul, neg_mul] at h2
  refine H' (by rw [dist_zero_right]; exact (lt_min_iff.1 hq).2) ?_
  rwa [self_eq_neg.1 (h1.unique h2)] at h1

end Checks.TorusKnotMirror

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
