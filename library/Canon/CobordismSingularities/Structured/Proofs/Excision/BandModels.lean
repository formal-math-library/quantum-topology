import Canon.CobordismSingularities.Proofs.Excision.BandModels
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandFibres
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Structured.Proofs.Excision.Product

/-!
# Immersed models of structured configurations with a band

Positions of structured strata are those of the strata of their codimensions, so the framed
models apply: over compact times and parameters the strata are stratified below one width, and
where the top radial is at most one the fibres over the points of the collar are those of the
recorded products.

## Main results

* `CobordismSingularities.Structured.Excision.exists_bandModels`: the members of a
  configuration with a band have immersed models.
-/

open Set Filter Module Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (configStratum configFeature collarKeep
  hasImmersedModels_bandStrata)
open CobordismSingularities.Generic
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow CobordismLow.Generic

variable {n k M m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **Immersed models with a band.** Over windows in a compact set of times and parameters in the
box the members of a configuration with a band have immersed models for the feature with small
widths below the top and the whole band at the top. -/
theorem exists_bandModels (hk : k + 1 ≤ n) (hX : IsLinkData X)
    {σ : StructuredFamily (fieldStructure (bandType X)) m K a} (hb : IsBand σ)
    (hc : IsConfig (forgetBand σ)) (hkM : k + 1 ≤ M) (hN : IsChartBound σ.family (n + 2 + M))
    {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hK : IsCompact Kt)
    (hKbox : Kt ⊆ σ.family.intervals.box) :
    ∃ e₀ > 0, ∀ d e : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 k, 0 < d i ∧ d i ≤ e i ∧ e i < e₀) →
      0 < d (k + 1) → d (k + 1) < e₀ → e (k + 1) = 1 →
      ∀ s (W : Set (Fin n → ℝ)), IsOpen W → (∀ t ∈ W, (t, s) ∈ Kt) →
        HasImmersedModels (configFeature (k + 1) d e n M)
          {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := by
  obtain ⟨c, hc₀, hcol⟩ := hc.exists_uniform_collar hK hKbox
  set τ := min (c ^ 2) 1 / 2
  have hτ₀ : 0 < τ := half_pos (lt_min (pow_pos hc₀ 2) one_pos)
  have hτc : τ < c ^ 2 := (half_lt_self (lt_min (pow_pos hc₀ 2) one_pos)).trans_le (min_le_left _ _)
  have hτ₁ : τ < 1 := (half_lt_self (lt_min (pow_pos hc₀ 2) one_pos)).trans_le (min_le_right _ _)
  refine ⟨τ, hτ₀, fun d e hde hdtop hdτ he₁ s W hW hWK ↦ ?_⟩
  have h0 : 0 < M := by omega
  have hIcc : ∀ i ∈ Finset.Icc 1 (k + 1), i = k + 1 ∨ i ∈ Finset.Icc 1 k := fun i hi ↦ by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hi
    exact (eq_or_lt_of_le h₂).imp id fun h ↦ Finset.mem_Icc.2 ⟨h₁, by omega⟩
  have hd : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i := fun i hi ↦
    (hIcc i hi).elim (· ▸ hdtop) fun h ↦ (hde i h).1
  have hde' : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i := fun i hi ↦
    (hIcc i hi).elim (fun h ↦ by rw [h, he₁]; linarith) fun h ↦ (hde i h).2.1
  exact hasImmersedModels_bandStrata (σ := tagValues (forgetBand σ)) hc.hasStrata_tagValues hk
    hkM h0 hd hde' he₁ hτ₀ hdτ
    (hc.isStratified hX hk hN hW hc₀ (hcol s W hWK) fun i hi ↦ by
      rcases hIcc i hi with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (by have := Finset.mem_Icc.1 h; omega)]
        exact (hde i h).2.2.trans hτc)
    (fun j hj z hz hr ↦ hb.exists_bandFibre hc hk hN hX (j := ⟨j, by omega⟩) h0 hz hr)
    fun j hj z hz hr ↦ hb.exists_collar_tangents hc hk hN hX hW (j := ⟨j, by omega⟩) h0 hz hr

end CobordismSingularities.Structured.Excision
