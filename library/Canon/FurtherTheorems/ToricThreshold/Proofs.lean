import Canon.FurtherTheorems.ToricThreshold.Proofs.FailureProbability
import Canon.FurtherTheorems.ToricThreshold.Statements

/-!
# The accuracy threshold of the toric code with faulty measurements: proof
-/

open Filter Topology ToricCode

namespace FurtherTheorems.ToricThreshold

variable {L T : ℕ} [NeZero L]

/-- There is a recovery by chains of minimal weight. -/
theorem exists_isMinimalChainRecovery (L T : ℕ) [NeZero L] (px pz q : ℝ) :
    ∃ D : SyndromeRecord L T → PauliError L, IsMinimalChainRecovery L px pz q D := by
  have h : ∀ r : SyndromeRecord L T, ∃ P : PauliError L, ∀ ω : NoiseHistory L T,
      syndromeHistory L ω = r → ∃ ω' : NoiseHistory L T, syndromeHistory L ω' = r ∧
        (∀ ω'' : NoiseHistory L T, syndromeHistory L ω'' = r →
          historyProbability L px pz q ω'' ≤ historyProbability L px pz q ω') ∧
        P = ∑ t, ω'.1 t := fun r => by
    by_cases hr : ∃ ω : NoiseHistory L T, syndromeHistory L ω = r
    · obtain ⟨ω', hω', hmax⟩ := Set.exists_max_image
        {ω : NoiseHistory L T | syndromeHistory L ω = r} (historyProbability L px pz q)
        (Set.toFinite _) hr
      exact ⟨_, fun _ _ => ⟨ω', hω', hmax, rfl⟩⟩
    · exact ⟨0, fun ω hω => absurd ⟨ω, hω⟩ hr⟩
  choose D hD using h
  exact ⟨D, fun ω => hD _ ω rfl⟩

/-- A recovery by chains of minimal weight returns to the code space. -/
theorem IsMinimalChainRecovery.isMemoryDecoder {px pz q : ℝ}
    {D : SyndromeRecord L T → PauliError L} (hD : IsMinimalChainRecovery L px pz q D) :
    IsMemoryDecoder L D := fun ω => by
  obtain ⟨ω', hω', -, h⟩ := hD ω
  rw [h]
  exact congrArg Prod.snd hω'

/-- **Storage below 1.14 per cent.** The toric code on the `L × L` torus is kept for `T L` rounds of
faulty syndrome measurement, `T` growing at most polynomially. If bit flips, phase flips and faulty
checks occur independently at rates below `0.0114`, which may differ, then every recovery by error
chains of minimal weight fails with a probability that tends to `0` as `L → ∞`. So the accuracy
threshold is at least `0.0114`.

Route: the energy–entropy argument of Dennis, Kitaev, Landahl and Preskill. The record gives the
boundaries of the chains of phase flips and of bit flips in space-time (`syndromeHistory_eq_iff`),
and a most probable history consists of a likeliest chain for each (`mem_wrongSets`). A logical
error leaves a closed trail of at least `L` links (`exists_long_trail`) whose failed links are
together no likelier than the others (`prod_odds_le`). Departure: the source counts self-avoiding
polygons and inserts the numerical value 4.684 of the connective constant of the cubic lattice, for
which no proved bound is small enough. Here only the failed links are counted, a run of two or more
other links between them by its displacement alone (`sum_errorWeight_le_of_trail`,
`sum_longWeight_le`), which reaches the same number without that constant. -/
theorem minimalChainRecovery_threshold_proved (T : ℕ → ℕ) (k : ℕ)
    (hT : ∀ L, 2 ≤ L → T L ≤ L ^ k) :
    (∀ px pz q : ℝ, 0 ≤ px → px < 0.0114 → 0 ≤ pz → pz < 0.0114 → 0 ≤ q → q < 0.0114 →
      ∀ D : (n : ℕ) → SyndromeRecord (n + 2) (T (n + 2)) → PauliError (n + 2),
        (∀ n, IsMinimalChainRecovery (n + 2) px pz q (D n)) →
          Tendsto (fun n => failureProbability (n + 2) px pz q (D n)) atTop (𝓝 0)) ∧
      0.0114 ≤ accuracyThreshold T := by
  have key : ∀ px pz q : ℝ, 0 ≤ px → px < 0.0114 → 0 ≤ pz → pz < 0.0114 → 0 ≤ q → q < 0.0114 →
      ∀ D : (n : ℕ) → SyndromeRecord (n + 2) (T (n + 2)) → PauliError (n + 2),
        (∀ n, IsMinimalChainRecovery (n + 2) px pz q (D n)) →
          Tendsto (fun n => failureProbability (n + 2) px pz q (D n)) atTop (𝓝 0) := by
    intro px pz q hx hx' hz hz' hq hq' D hD
    have hlim : Tendsto (fun L : ℕ => 160 * ((L : ℝ) ^ 2 * (L ^ k + 1)) * 0.9999 ^ L) atTop
        (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 2) (r := (0.9999 : ℝ))
        (by norm_num [abs_of_nonneg])
      have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (0.9999 : ℝ))
        (by norm_num [abs_of_nonneg])
      have := (h1.add h2).const_mul 160
      simp only [add_zero, mul_zero] at this
      exact this.congr fun L => by ring
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ (hlim.comp (tendsto_add_atTop_nat 2))
    · exact failureProbability_nonneg hx (by linarith) hz (by linarith) hq (by linarith) _
    · filter_upwards [eventually_ge_atTop 2] with n hn
      refine (failureProbability_le (by omega) hx hx'.le hz hz'.le hq hq'.le (hD n)).trans ?_
      have hTn : (T (n + 2) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ k := by exact_mod_cast hT (n + 2) (by omega)
      simp only [Function.comp_apply]
      gcongr
  refine ⟨key, le_csSup ⟨1 / 2, fun _ h => h.1⟩ ⟨by norm_num, fun p h0 hp => ?_⟩⟩
  choose D hD using fun n : ℕ => exists_isMinimalChainRecovery (n + 2) (T (n + 2)) p p p
  exact ⟨D, fun n => (hD n).isMemoryDecoder, key p p p h0 hp h0 hp h0 hp D hD⟩

end FurtherTheorems.ToricThreshold
