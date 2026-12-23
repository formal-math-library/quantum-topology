/-
The height of a holomorphic curve grows linearly along its ends.
-/
import Canon.Lemmas.EmbeddedContact.Ends.EndCylinder
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIntegrable

/-!
# Weights of the height of a holomorphic curve

Along the ends of a holomorphic curve the height `s` grows linearly. So the functions
`exp (-δ |s|)` on the punctured surface decay exponentially, and they are square integrable.

## Main results

* `EmbeddedContact.exists_isBigO_heightWeight`: exponential decay at an end.
* `EmbeddedContact.tendsto_heightWeight`: these functions tend to zero at the punctures.
* `EmbeddedContact.memLp_heightWeight`: they are square integrable.
-/

universe u

open Asymptotics Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Manifold3 Metric
open FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} [T2Space u.Domain]
  [IsManifold 𝓘(ℂ) ω u.Domain] {p : u.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ} {δ : ℝ}

/-- **The height of a holomorphic curve grows linearly** along its ends. -/
theorem exists_isBigO_heightWeight [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hJu : ∀ z ∈ u.interior, u.IsHolomorphicAt α J z) (he : u.IsEnd α p σ C m) (hδ : 0 < δ) :
    ∃ δ' > 0, heightWeight u δ =O[𝓝[≠] p] fun z =>
      Real.exp (-δ' * |(endCoordinate u p σ z).re|) := by
  obtain ⟨Ψ, w, T, t₀, c, s₀, δ₁, hT, hδ₁, -, -, hw, hmap⟩ :=
    exists_endCylinder hα hn hJ hu hJu he
  refine ⟨δ * T, mul_pos hδ hT, ?_⟩
  have h1 : Tendsto w (comap Prod.fst atTop) (𝓝 0) := by
    have h2 := (hw.isBigO 0).norm_left
    simp only [norm_iteratedFDeriv_zero] at h2
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.trans_tendsto ?_)
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hδ₁))).comp tendsto_comap
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, ∀ z : ℝ × ℝ, s₁ < z.1 → ‖w z‖ < 1 := by
    have h2 := h1.eventually (ball_mem_nhds (0 : ℝ × ℝ × ℂ) one_pos)
    obtain ⟨U, hU, h3⟩ := mem_comap.1 h2
    obtain ⟨s₁, hs₁⟩ := mem_atTop_sets.1 hU
    exact ⟨s₁, fun z hz => by simpa using h3 (hs₁ _ hz.le)⟩
  obtain ⟨R, hR⟩ := exists_endCoordinate_halfCylinder u p 1
  refine IsBigO.of_bound (Real.exp (δ * T * (|c| + 1))) ((eventually_nhdsNE_iff 1).2
    ⟨max (max s₀ s₁) (max R 0), fun x hx t => ?_⟩)
  simp only [gt_iff_lt, max_lt_iff] at hx
  obtain ⟨⟨hx0, hx1⟩, hxR, hx⟩ := hx
  obtain ⟨n, hn⟩ := hR x hxR t
  have h2 : |(endCoordinate u p σ (halfCylinder u p 1 x t)).re| = x := by
    have h3 : |(endCoordinate u p σ (halfCylinder u p 1 x t)).re| =
        |(endCoordinate u p 1 (halfCylinder u p 1 x t)).re| := by
      rw [re_endCoordinate, re_endCoordinate]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rfl
      · simp [neg_div]
    rw [h3, hn]
    simpa using abs_of_pos hx
  have h3 := hmap (x, t - t₀) hx0
  have h4 : halfCylinder u p 1 x t =
      u.endPoint p 1 (Real.exp (-(2 * Real.pi * x)), t - t₀ + t₀) := by
    simp [halfCylinder, endMap]
  have h5 : T * (x - (|c| + 1)) ≤ |(u.map (halfCylinder u p 1 x t)).1| := by
    have h6 := (abs_le.1 ((norm_fst_le _).trans (hs₁ (x, t - t₀) hx1).le)).1
    have h7 : |((σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    rw [h4, h3, abs_mul, h7, one_mul, abs_mul, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) hT.le
    linarith [neg_abs_le c]
  rw [h2, heightWeight, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- Weights of the height tend to zero at the punctures. -/
theorem tendsto_heightWeight [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hJu : ∀ z ∈ u.interior, u.IsHolomorphicAt α J z) (he : u.IsEnd α p σ C m) (hδ : 0 < δ) :
    Tendsto (heightWeight u δ) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨δ', hδ', h⟩ := exists_isBigO_heightWeight hα hn hJ hu hJu he hδ
  refine h.trans_tendsto (Real.tendsto_exp_atBot.comp ?_)
  refine (tendsto_atTop_mono (fun z => ?_) (tendsto_re_endCoordinate p σ)).const_mul_atTop_of_neg
    (neg_neg_of_pos hδ')
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using le_abs_self _
  · simpa using neg_le_abs _

/-- **Weights of the height are square integrable.** -/
theorem memLp_heightWeight [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) [CompactSpace u.Domain]
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hJu : ∀ z ∈ u.interior, u.IsHolomorphicAt α J z) {σ : u.Domain → ℤˣ} {l : u.Domain → ℤ}
    {Y : u.Domain → ℂ} (hY : IsSurfaceField u σ l Y)
    (he : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd α p (σ p) C m) (hδ : 0 < δ) :
    MemLp (fun z : surface u => heightWeight u δ z) 2 (surfaceMetric hY).volume := by
  have h1 : ContinuousOn (fun z => (heightWeight u δ z : ℂ)) u.interior := by
    have h2 : ContinuousOn (fun z => (u.map z).1) u.interior := continuous_fst.comp_continuousOn
      hu.continuousOn
    exact continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul h2.abs))
  refine (memLp_of_isBigO hY h1 fun p hp => ?_).re
  obtain ⟨C, m, hC⟩ := he p hp
  obtain ⟨δ', hδ', h3⟩ := exists_isBigO_heightWeight hα hn hJ hu hJu hC hδ
  exact ⟨δ', hδ', IsBigO.of_norm_left (by simpa using h3.norm_left)⟩

end EmbeddedContact
