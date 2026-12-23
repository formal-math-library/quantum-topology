/-
The accuracy threshold of the toric code with faulty syndrome measurements: statement.
-/
import Canon.FurtherTheorems.ToricThreshold

/-!
# The accuracy threshold of the toric code with faulty measurements: statement

* `FurtherTheorems.ToricThreshold.minimalChainRecovery_threshold`: recovery by chains of minimal
  weight succeeds when all rates are below 1.14 per cent.
-/

namespace FurtherTheorems.ToricThreshold

open ToricCode Filter Topology

/-- **Storage below 1.14 per cent.** The toric code on the `L × L` torus is kept for `T L` rounds of
faulty syndrome measurement, `T` growing at most polynomially. If bit flips, phase flips and faulty
checks occur independently at rates below `0.0114`, which may differ, then every recovery by error
chains of minimal weight fails with a probability that tends to `0` as `L → ∞`. So the accuracy
threshold is at least `0.0114`.

Catalogue: qt-thm-w-part-toric-code-threshold-1
See more: dklp-topological-quantum-memory p.3 ; dklp-topological-quantum-memory p.30
Convention: surface codes are taken on the torus, as in the source's proof; the noisy rounds are followed by one reading without error; `L = n + 2` runs through all sizes `L ≥ 2`; the threshold is that of equal rates. -/
theorem minimalChainRecovery_threshold (T : ℕ → ℕ) (k : ℕ) (hT : ∀ L, 2 ≤ L → T L ≤ L ^ k) :
    (∀ px pz q : ℝ, 0 ≤ px → px < 0.0114 → 0 ≤ pz → pz < 0.0114 → 0 ≤ q → q < 0.0114 →
      ∀ D : (n : ℕ) → SyndromeRecord (n + 2) (T (n + 2)) → PauliError (n + 2),
        (∀ n, IsMinimalChainRecovery (n + 2) px pz q (D n)) →
          Tendsto (fun n => failureProbability (n + 2) px pz q (D n)) atTop (𝓝 0)) ∧
      0.0114 ≤ accuracyThreshold T :=
  sorry

end FurtherTheorems.ToricThreshold
