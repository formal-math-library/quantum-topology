/-
Chart families from static coordinates along a strip map.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChartOfCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates

/-!
# Chart families from static coordinates along a strip map

Static coordinates along a strip map with the constant zero section at the ends give chart
families about all nearby sections, on a ball of a radius that is fixed beforehand.

## Main results

* `FloerAnalysis.GLUA.IsDiscCoordinates.isCoordinatesAlong`.
* `FloerAnalysis.GLUA.IsDiscCoordinates.exists_discChart`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {g : ℝ × ℝ → X} {F : (ℝ × ℝ) × X → Fin d → ℂ}
  {O : Set ((ℝ × ℝ) × X)} {R : ℝ}

/-- Static coordinates along a strip map with flattened edges are coordinates along it. -/
theorem IsDiscCoordinates.isCoordinatesAlong (h : IsDiscCoordinates Tα Tβ x y g F O R)
    (hg : ContinuousOn g strip) (hg₀ : ∀ t, g (0, t) ∈ Tβ) (hg₁ : ∀ t, g (1, t) ∈ Tα)
    (hy : ∀ U ∈ 𝓝 y, ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U)
    (hx : ∀ U ∈ 𝓝 x, ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U)
    (hxT : x ∈ Tα ∩ Tβ) (hyT : y ∈ Tα ∩ Tβ) (hflat₀ : GLUB.IsFlattened (d := d) Tβ)
    (hflat₁ : GLUB.IsFlattened (d := d) Tα) :
    IsCoordinatesAlong Tα Tβ x y F O g R where
  time_nonneg := h.time_nonneg
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn
  static_pos q t hq h1 h2 := h.static_pos q.1 q.2 t h1 h2 hq
  static_neg q t hq h1 h2 := h.static_neg q.1 q.2 t h1 h2 hq
  continuousOn := hg
  tendsto_pos U hU := by
    obtain ⟨M, hM⟩ := hy U hU
    exact eventually_atTop.2 ⟨M, fun t ht s hs => hM (s, t) ⟨hs, mem_univ _⟩ ht⟩
  tendsto_neg U hU := by
    obtain ⟨M, hM⟩ := hx U hU
    exact eventually_atBot.2 ⟨-M, fun t ht s hs => hM (s, t) ⟨hs, mem_univ _⟩ ht⟩
  bijective := h.graph
  bijective_pos s hs t ht :=
    ⟨(h.end_pos (s, t) ⟨hs, mem_univ _⟩ ht).1, (h.end_pos (s, t) ⟨hs, mem_univ _⟩ ht).2.2⟩
  bijective_neg s hs t ht :=
    ⟨(h.end_neg (s, t) ⟨hs, mem_univ _⟩ ht).1, (h.end_neg (s, t) ⟨hs, mem_univ _⟩ ht).2.2⟩
  flat_zero := hflat₀
  flat_one := hflat₁
  mem_zero := hg₀
  mem_one := hg₁
  ends_mem := ⟨hxT.1, hxT.2, hyT.1, hyT.2⟩
  edge_zero t z hz := by
    have hmem : ((0, t), z) ∈ O := by
      have hp : ((0 : ℝ), t) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
      rcases hz with rfl | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      exacts [(h.graph _ hp).1, (h.end_pos _ hp ht).1, (h.end_neg _ hp ht).1]
    filter_upwards [((continuous_const.prodMk continuous_fst).prodMk
      continuous_snd).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hmem)] with a ha
    exact h.edge_zero a.1 a.2 ha
  edge_one t z hz := by
    have hmem : ((1, t), z) ∈ O := by
      have hp : ((1 : ℝ), t) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
      rcases hz with rfl | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      exacts [(h.graph _ hp).1, (h.end_pos _ hp ht).1, (h.end_neg _ hp ht).1]
    filter_upwards [((continuous_const.prodMk continuous_fst).prodMk
      continuous_snd).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hmem)] with a ha
    exact h.edge_one a.1 a.2 ha

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X]

/-- **Chart families about nearby sections.**  One family `Φ` of inverse coordinates, moved by a
section `η` close to the coordinates of `g`, is a chart family in which `g` is a section. -/
theorem IsDiscCoordinates.exists_discChart (h : IsDiscCoordinates Tα Tβ x y g F O R)
    (hg : ContinuousOn g strip) (hg₀ : ∀ t, g (0, t) ∈ Tβ) (hg₁ : ∀ t, g (1, t) ∈ Tα)
    (hy : ∀ U ∈ 𝓝 y, ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U)
    (hx : ∀ U ∈ 𝓝 x, ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U)
    (hxT : x ∈ Tα ∩ Tβ) (hyT : y ∈ Tα ∩ Tβ) (hflat₀ : GLUB.IsFlattened (d := d) Tβ)
    (hflat₁ : GLUB.IsFlattened (d := d) Tα) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (R₁ ρ : ℝ), R ≤ R₁ ∧ 0 < ρ ∧
      (∀ p ∈ strip, Φ (p, F (p, g p)) = g p) ∧
      ∀ (η : ℝ × ℝ → Fin d → ℂ) (R' : ℝ), R₁ ≤ R' → ContDiff ℝ ∞ η →
        (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        (∀ p : ℝ × ℝ, R' ≤ |p.2| → η p = 0) →
        (∀ p ∈ strip, ‖η p - F (p, g p)‖ < ρ) →
        ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ ρ' ∈ Ioc 0 ρ, ∃ W ⊆ O,
          TR.IsDiscChart Tα Tβ x y (fun r => Φ (r.1, r.2 + η r.1)) (fun q => F q - η q.1)
            ((Ioo (-δ) (1 + δ) ×ˢ univ) ×ˢ ball 0 ρ') W ρ' R' ∧
          ∀ p ∈ strip, ‖F (p, g p) - η p‖ < ρ' → (p, g p) ∈ W := by
  obtain ⟨Φ, R₁, ρ₁, hR₁, hρ₁, hΦ, H⟩ :=
    (h.isCoordinatesAlong hg hg₀ hg₁ hy hx hxT hyT hflat₀ hflat₁).exists_discChart
      (fun s t ht _ => (h.zero_pos (s, t) ht).2) fun s t ht _ => (h.zero_neg (s, t) ht).2
  refine ⟨Φ, R₁, ρ₁ / 2, hR₁, half_pos hρ₁, hΦ, fun η R' hR' hη hreal hzero hclose => ?_⟩
  obtain ⟨δ₀, hδ₀, H'⟩ := H η R' hR' hη hreal hzero hclose
  refine ⟨δ₀, hδ₀, fun δ hδ ρ' hρ' => ?_⟩
  obtain ⟨W, hWO, hW⟩ := H' δ hδ ρ' hρ'
  refine ⟨W, hWO, hW, fun p hp hpρ => ?_⟩
  have := (hW.left_inv (p, F (p, g p) - η p) ⟨⟨⟨by linarith [hp.1.1, hδ.1],
    by linarith [hp.1.2, hδ.1]⟩, mem_univ _⟩, mem_ball_zero_iff.2 hpρ⟩).1
  simpa [hΦ p hp] using this

end FloerAnalysis.GLUA
