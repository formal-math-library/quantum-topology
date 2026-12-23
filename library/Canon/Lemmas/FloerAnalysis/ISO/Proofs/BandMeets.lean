/-
The points outside the translate regions of a short step meet every region.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandSmallCount

/-!
# The test points at a small third wave

For a small third wave the points outside translate regions in the thin bands meet every region of
the three pairs among the lower circles, the cores and the third wave.

## Main results

* `FloerAnalysis.Isotopy.eventually_meetsEveryRegion_bandQuadruple`: the three pairs.
-/

open Set Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The three pairs.**  For all small third waves the points outside translate regions in the
thin bands meet every region of the pairs of the lower circles, the cores and that wave. -/
theorem eventually_meetsEveryRegion_bandQuadruple {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hη : η ∈ Ioo 0 η₀) (τ : Equiv.Perm (Fin D.d))
      (K E : Fin D.d → Set D.Surface) (Φ : Fin D.d → D.Surface → ℂ)
      (Ψ : Fin D.d → ℂ → D.Surface) (χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ)
      (P : Set D.Surface),
      (∀ k, HS.IsTranslateRegion (circleSet D.lower) (D.lower k)
        ((bandQuadruple (h η hη)).curve 1 (τ k)) ((bandQuadruple (h η hη)).curve 3 (τ k))
        (K k) (E k) (Φ k) (Ψ k) (χ k)) →
      (∀ k, K k ⊆ G (τ k) '' {q | |q.2| ≤ η ∧ |q.2| < 1}) → (⋃ k, K k)ᶜ ⊆ closure P →
      MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 0)
          (range ∘ (bandQuadruple (h η hη)).curve 1) P ∧
        MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 1)
          (range ∘ (bandQuadruple (h η hη)).curve 3) P ∧
        MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 0)
          (range ∘ (bandQuadruple (h η hη)).curve 3) P := by
  have hm := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  have hgraph : ∀ (v : ℝ × ℝ) (i : Fin D.d) (s : ℝ),
      bandCurve G v i (Circle.exp s) = waveGraph G v i s := fun v i s => by
    have hper : Periodic (waveGraph G v i) (2 * π) := fun t => by
      simp only [waveGraph, periodic_wave _ t, (hm.bands.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper]
  filter_upwards [HS.eventually_meetsEveryRegion hm.bands.isBand
    (fun i j p q hp hq he => hm.bands.eq_of_apply_eq i j p q hp hq he)
    (Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding (hm.isDiagramFamily 0).isSmoothEmbedding
      (hm.isDiagramFamily 0).disjoint)
    (hm.crosses 0) (fun i s => by
      show bandCurve G 0 i (Circle.exp s) = _
      simp [hgraph, waveGraph, wave]) φ] with η he hη τ K E Φ Ψ χ P hR hK hP
  refine he _ (fun i s => ?_) τ K hK (fun k => ⟨E k, Φ k, Ψ k, (hR k).region⟩) P hP
  show bandCurve G (η * Real.cos φ, -(η * Real.sin φ)) i (Circle.exp s) = _
  simp only [hgraph, waveGraph, wave, Real.sin_sub]
  congr 2
  ring

end FloerAnalysis.Isotopy

end
