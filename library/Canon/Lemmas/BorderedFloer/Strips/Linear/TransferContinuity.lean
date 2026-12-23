/-
Matrices of transfers that depend continuously on a parameter.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.System

/-!
# Continuous families of transfers

Transfers by one change of coordinates whose fields are close, uniformly on the strip, and vanish
where the field of a fixed transfer does, give close operators on `L^p`.  So a matrix of such
transfers depends continuously on a parameter as an operator.

## Main results

* `BorderedFloer.Strips.Linear.Transfer.exists_norm_pullValue_sub_le`: the bound.
* `BorderedFloer.Strips.Linear.continuous_combineValue`: continuity of the matrix.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Close fields give close operators.** -/
theorem Transfer.exists_norm_pullValue_sub_le (σ : Transfer d) (hp : p ≠ ⊤) :
    ∃ C, 0 ≤ C ∧ ∀ τ τ' : Transfer d, τ.map = σ.map → τ'.map = σ.map →
      (∀ x ∈ strip, σ.mult x = 0 → τ.mult x = 0 ∧ τ'.mult x = 0) →
      ∀ ε, 0 ≤ ε → (∀ x ∈ strip, ‖τ'.mult x - τ.mult x‖ ≤ ε) →
        ‖τ'.pullValue p - τ.pullValue p‖ ≤ C * ε := by
  obtain ⟨T, hT⟩ := σ.exists_pull (p := p) hp
    (M := fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) continuousOn_const (C := 1)
    fun _ _ => ContinuousLinearMap.norm_id_le
  refine ⟨‖T‖, norm_nonneg _, fun τ τ' hτ hτ' h0 ε hε hd => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  have hae : ∀ᵐ x ∂volume.restrict strip,
      ‖(τ'.pullValue p η - τ.pullValue p η :
        Lp (Fin d → ℂ) p (volume.restrict strip)) x‖ ≤ ε * ‖T η x‖ := by
    filter_upwards [Lp.coeFn_sub (τ'.pullValue p η) (τ.pullValue p η),
      τ'.coeFn_pullValue hp η, τ.coeFn_pullValue hp η, hT η, ae_restrict_mem_interior]
      with x h1 h2 h3 h4 hx
    rw [h1, Pi.sub_apply, h2, h3, h4, hτ, hτ', ← sub_apply]
    rcases eq_or_ne (σ.mult x) 0 with hz | hz
    · obtain ⟨e, e'⟩ := h0 x (interior_subset hx) hz
      rw [e, e', sub_self, zero_apply, norm_zero]
      positivity
    · rw [indicator_of_mem (σ.mem_region hx (subset_tsupport _ hz))]
      exact ((τ'.mult x - τ.mult x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hd x (interior_subset hx)) (norm_nonneg _))
  rw [sub_apply]
  calc ‖τ'.pullValue p η - τ.pullValue p η‖ ≤ ε * ‖T η‖ := Lp.norm_le_mul_norm_of_ae_le_mul hae
    _ ≤ ε * (‖T‖ * ‖η‖) := mul_le_mul_of_nonneg_left (T.le_opNorm η) hε
    _ = ‖T‖ * ε * ‖η‖ := by ring

/-- **Matrices of continuously varying transfers vary continuously.** -/
theorem continuous_combineValue {ι κ : Type*} [Fintype ι] [Fintype κ] (hp : p ≠ ⊤) {Θ : Type*}
    [TopologicalSpace Θ] {G : Θ → κ → ι → Transfer d} (σ : κ → ι → Transfer d)
    (hmap : ∀ t k i, (G t k i).map = (σ k i).map)
    (h0 : ∀ t k i, ∀ x ∈ strip, (σ k i).mult x = 0 → (G t k i).mult x = 0)
    (hcont : ∀ t, ∀ ε > (0 : ℝ), ∀ᶠ t' in 𝓝 t, ∀ k i, ∀ x ∈ strip,
      ‖(G t' k i).mult x - (G t k i).mult x‖ ≤ ε) :
    Continuous fun t => combineValue (G t) p := by
  classical
  have hentry : ∀ k i, Continuous fun t => (G t k i).pullValue p := fun k i => by
    obtain ⟨C, hC0, hC⟩ := (σ k i).exists_norm_pullValue_sub_le (p := p) hp
    refine Metric.continuous_iff'.2 fun t ε hε => ?_
    filter_upwards [hcont t (ε / 2 / (C + 1)) (by positivity)] with t' ht'
    rw [dist_eq_norm]
    refine (hC _ _ (hmap t k i) (hmap t' k i) (fun x hx h => ⟨h0 t k i x hx h, h0 t' k i x hx h⟩)
      _ (by positivity) (ht' k i)).trans_lt ?_
    calc C * (ε / 2 / (C + 1)) ≤ (C + 1) * (ε / 2 / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hsum : ∀ t, combineValue (G t) p = ∑ k, ContinuousLinearMap.single ℝ
      (fun _ : κ => Lp (Fin d → ℂ) p (volume.restrict strip)) k ∘L ∑ i,
        (G t k i).pullValue p ∘L ContinuousLinearMap.proj i := fun t => by
    refine ContinuousLinearMap.ext fun η => funext fun k => ?_
    simp [sum_apply, Finset.sum_apply, Pi.single_apply]
  simp only [hsum]
  exact continuous_finsetSum _ fun k _ => continuous_const.clm_comp
    (continuous_finsetSum _ fun i _ => (hentry k i).clm_comp continuous_const)

end BorderedFloer.Strips.Linear
