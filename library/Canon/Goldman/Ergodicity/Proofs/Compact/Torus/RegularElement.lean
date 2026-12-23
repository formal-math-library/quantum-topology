/-
A regular element in the torus of a maximal abelian subspace.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SmallExponentials

/-!
# A regular element of a maximal torus

A small multiple of a regular vector of a maximal abelian subspace `t` exponentiates to an
element whose fixed vectors are exactly `t`: small exponentials fix only the vectors that
commute with the exponent.

## Main results

* `Goldman.CompactErgodicity.exists_regular_oneParameter`: the element.
-/

open Filter Function LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **A regular element.** Some one-parameter subgroup of a maximal abelian subspace `t` has at
time one a value whose adjoint action fixes exactly the vectors of `t`. -/
theorem exists_regular_oneParameter (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) {t : Submodule ℝ E}
    (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
    (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t) :
    ∃ x ∈ t, ∃ γ : ℝ → G, γ 0 = 1 ∧
      (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
        (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (γ s) w)) s) ∧
      ∀ Y, chartAd 𝓘(ℝ, E) (γ 1) Y = Y ↔ Y ∈ t := by
  obtain ⟨X, hX, hreg⟩ := exists_regular_vector Bc hB hpos habel hmax
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, -, -, -, -, -, -⟩ := exists_smooth_exponential (E := E) hι hinj
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bracket_eq_zero_of_chartAd_expMap_eq hι hinj hex)
  obtain ⟨r, hr, hball⟩ : ∃ r : ℝ, r ≠ 0 ∧ r • X ∈ Metric.ball 0 ε := by
    have hlim : Tendsto (fun r : ℝ => r • X) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ X)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨r, hr⟩ := ((hlim.eventually_mem (Metric.ball_mem_nhds 0 hε)).and
      self_mem_nhdsWithin).exists
    exact ⟨r, hr.2, hr.1⟩
  obtain ⟨γ, hγ, -, h0, -, -, hd⟩ := exists_oneParameter_of_injective hι hinj (r • X)
  refine ⟨r • X, t.smul_mem r hX, γ, h0, hd, fun Y => ⟨fun hY => (hreg Y).1 ?_, fun hY =>
    chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos
      (habel _ (t.smul_mem r hX) _ hY) h0 hd 1⟩⟩
  have hγ1 : ex (r • X) = γ 1 := hinj (by rw [hex, hγ, one_smul])
  have h := hsmall _ hball Y (by rw [hγ1]; exact hY)
  rw [map_smul, smul_apply, smul_eq_zero] at h
  exact h.resolve_left hr

end Goldman.CompactErgodicity
