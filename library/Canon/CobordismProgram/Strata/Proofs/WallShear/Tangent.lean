import Canon.CobordismLow.Structured.Proofs.Generic.Stable
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Tangent vectors of bordism families extend continuously

A vertical tangent vector at a point of a family of bordisms extends to vertical tangent vectors at
the nearby points, continuously.  So strict linear inequalities solved by a tangent vector at one
point are solved at all nearby ones.

## Main results

* `CobordismProgram.Strata.exists_continuous_tangent`: the extension.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Strata

variable {n m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- A vertical tangent vector at a point of a family of bordisms is the value of a map to the
vertical tangent vectors at the nearby points which is continuous there. -/
theorem exists_continuous_tangent (σ : BordismFamily n m k b.len) (p₀ : σ.total) {v₀ : Ambient n}
    (hv₀ : v₀ ∈ verticalTangent σ.total p₀.1) :
    ∃ v : σ.total → Ambient n, ContinuousAt v p₀ ∧ v p₀ = v₀ ∧
      ∀ᶠ p in 𝓝 p₀, v p ∈ verticalTangent σ.total p.1 := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let q : σ.total → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len :=
    fun p ↦ (projLinear n N p.1.1, p.1.2)
  have hq : Continuous q := by fun_prop
  have hqp : ∀ p : σ.total, inclPoint N (q p) = p.1 := fun p ↦ inclPoint_projLinear (hN _ p.2)
  have hmem : ∀ p : σ.total, q p ∈ inclPoint N ⁻¹' σ.total := fun p ↦ by
    rw [mem_preimage, hqp]
    exact p.2
  obtain ⟨Φ, L, hΦ, -, hsnd, hs, hs', hL⟩ := hfam (q p₀) (hmem p₀)
  have hT : ∀ p, q p ∈ Φ.source → verticalTangent σ.total p.1 =
      (L.map (fibreDeriv (fun z ↦ (Φ.symm z).1) (Φ (q p))).toLinearMap).map
        (inclLinear n N).toLinearMap := fun p hp ↦ by
    rw [← hqp p, verticalTangent_inclPoint hN,
      (span_tangentConeAt_eq_map (hmem p) hp hsnd hs hs' hL).1]
  rw [hT p₀ hΦ] at hv₀
  obtain ⟨-, ⟨y, hy, rfl⟩, rfl⟩ := hv₀
  refine ⟨fun p ↦ inclLinear n N (fibreDeriv (fun z ↦ (Φ.symm z).1) (Φ (q p)) y), ?_, rfl,
    (hq.continuousAt.eventually (Φ.open_source.eventually_mem hΦ)).mono fun p hp ↦ ?_⟩
  · have hB : ContinuousAt (fun p ↦ fibreDeriv (fun z ↦ (Φ.symm z).1) (Φ (q p))) p₀ :=
      ContinuousAt.comp (f := fun p ↦ Φ (q p))
        ((hs'.fibreDeriv Φ.open_target).continuousOn.continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hΦ)))
        (ContinuousAt.comp (f := q) (Φ.continuousAt hΦ) hq.continuousAt)
    exact (inclLinear n N).continuous.continuousAt.comp (hB.clm_apply continuousAt_const)
  · rw [hT p hp]
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

end CobordismProgram.Strata
