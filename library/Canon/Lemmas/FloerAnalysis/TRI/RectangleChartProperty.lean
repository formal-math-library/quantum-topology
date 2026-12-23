/-
Every rectangle of a family is a section of some chart family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramRectangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds

/-!
# Chart families with sections at the rectangles of a family

A rectangle of a family with moved coordinates of a multi-diagram has a chart family along it in
which it is small, and converges exponentially, with its differential, in the coordinates of the
four ends of the strip without the punctures, so it is a section of that family.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasRectangleCharts`: the property.
-/

open Set Filter Metric Complex
open scoped Manifold ContDiff Topology Real ENNReal
open HeegaardFloer

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
include Δ hij hjl hlo hio

/-- **Every rectangle of a family is a section of some chart family,** whatever the translations
at its four vertices. -/
theorem hasRectangleCharts
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (σ : Fin 4 → ℝ → ℝ) :
    HasRectangleCharts (D.curve i) (D.curve j) (D.curve l) (D.curve o) Δ.nearDiagonal Δ.metric
      P σ p := by
  intro J hJ x y z v h hh u hs
  obtain ⟨hpos, hu, hf⟩ := hs
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨Φ, Ψ, V, W, ρ, R, H, hread⟩ :=
    Δ.exists_rectangleChart hij hjl hlo hio (hP 0) hpos hu hf
  have T := he i j hij
  obtain ⟨hx, hv, hy, hz⟩ :=
    Δ.rectangle_moved_bounds hij hjl hlo hio hJ hpos hu hP hf T.contMDiff
  have hr : ρ / 4 < ρ := by linarith [H.radius_pos]
  obtain ⟨K, k, hK, hk, hdec⟩ := H.exists_decay_of_form T (isSpaced_pair hh)
    hf.contMDiffOn_stripForm
    (fun t => hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
      (re_stripMap_pos_of_re_eq_one (by simp)).le)
    (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_lower t ht.le)
    (fun t ht ht' => by simpa [stripForm, Function.comp_def] using hf.edge_middle t ht.le ht'.le)
    (fun t ht => by simpa [stripForm, Function.comp_def] using hf.edge_upper t ht.le)
    hx hv hy hz hr hread
  obtain ⟨ξ, hξ⟩ :=
    Punctured.exists_section_of_decay (hC := isSpaced_pair hh) hp' hK hk hdec
  rw [← rectangleStrip_eq] at hξ
  exact ⟨Φ, Ψ, V, W, ρ, R, H, ξ, ⟨ρ / 4, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩,
    fun q hq => by rw [hξ hq]; exact (H.right_inv _ (hread q hq).1).2.symm⟩

end FloerAnalysis.MultiAnalyticData
