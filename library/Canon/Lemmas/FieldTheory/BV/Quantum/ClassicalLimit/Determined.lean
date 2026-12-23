/-
A quantisation determines the classical interaction.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# The classical interaction of a quantisation

Modulo `ħ` the effective interactions of a quantisation tend to the classical interaction as the
parametrix tends to zero.  Every gauge fixing has such parametrices, so that this limit exists for
every quantisation and no other functional can take the place of the classical interaction.

## Main results

* `BVTheory.Quantisation.exists_tendsto_interaction`
* `BVTheory.Quantisation.eq_interaction_of_tendsto`
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- For every quantisation there are parametrices that tend to zero along which its interactions
tend to the classical interaction, modulo `ħ`. -/
theorem Quantisation.exists_tendsto_interaction (I : Quantisation G) :
    ∃ Φ : ℕ → Parametrix G, TendsToZero Φ ∧ PropagatorsTendToZero Φ ∧
      ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
        Tendsto (fun j => I.interaction (Φ j) 0 k w) atTop (𝓝 (T.interaction k w)) := by
  obtain ⟨Φ, hΦ, hP⟩ := exists_tendsToZero_parametrices G
  exact ⟨Φ, hΦ, hP, I.tendsto_interaction Φ hΦ hP⟩

/-- The classical interaction is the only limit of the interactions of a quantisation modulo `ħ`. -/
theorem Quantisation.eq_interaction_of_tendsto (I : Quantisation G) {k : ℕ} {w : Kernel T.bundle k}
    (hw : IsTestKernel w) {a : ℝ} (h : ∀ Φ : ℕ → Parametrix G, TendsToZero Φ →
      PropagatorsTendToZero Φ → Tendsto (fun j => I.interaction (Φ j) 0 k w) atTop (𝓝 a)) :
    a = T.interaction k w := by
  obtain ⟨Φ, hΦ, hP, hI⟩ := I.exists_tendsto_interaction
  exact tendsto_nhds_unique (h Φ hΦ hP) (hI k w hw)

end BVTheory
