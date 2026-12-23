/-
With one level the translates converge in the space of maps of the disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Levels
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain

/-!
# One level

When a sequence of tautological maps has one level, the translates by its heights converge
uniformly on the disc to any map of the disc that is the level on the closed strip.

## Main results

* `BorderedFloer.Strips.IsLevelSystem.tendsto_translate`.
-/

open scoped Manifold Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.IsLevelSystem

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {x y : H.Generator}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}
  {Q : Fin 2 → SymmetricProductSpace H.Surface H.genus}
  {W : Fin 1 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin 1 → Set ℂ}
  {c : ℕ → Fin 1 → ℝ}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **Uniform convergence with one level.** -/
theorem tendsto_translate (h : IsLevelSystem H J M e x y w Q W B c) (he : Continuous e)
    (he' : Function.Injective e) (hW : ∀ p ∈ closedStrip, stripForm wW p = W 0 p) :
    Tendsto (fun n => translate (c n 0) (w n)) atTop (𝓝 wW) := by
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  refine FloerAnalysis.IsChainLimit.tendsto_translate
    (he.isClosedEmbedding he').isEmbedding.isInducing (p := e ∘ Q) (v := fun _ => wW)
    ⟨h.chain.gap, fun i R ε hε => (h.chain.tendsto i R ε hε).mono fun n hn z hz => ?_,
      fun i ε hε => ?_, fun i ε hε => ?_, h.chain.neck⟩
  all_goals rw [Subsingleton.elim i 0] at *
  · rw [hW z ⟨hz.1, mem_univ _⟩]
    exact hn z hz
  · obtain ⟨R, hR⟩ := h.chain.end_bot 0 ε hε
    refine ⟨R, fun z hz => ?_⟩
    rw [hW z ⟨hz.1, mem_univ _⟩]
    exact hR z hz
  · obtain ⟨R, hR⟩ := h.chain.end_top 0 ε hε
    refine ⟨R, fun z hz => ?_⟩
    rw [hW z ⟨hz.1, mem_univ _⟩]
    exact hR z hz

end BorderedFloer.Strips.IsLevelSystem

end
