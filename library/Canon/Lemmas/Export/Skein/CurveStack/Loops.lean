/-
Closed curves moved below stacked arcs.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.SurfaceDiagram.Image

/-!
# Closed curves moved below arcs

The closed curves of a tangle, lifted to the height `0` below the other components, are moved by
an isotopy of the surface while the other components stay.

## Main results

* `Export.CurveStack.isotopicB_of_smoothIsotopic`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export.CurveStack

open Skein Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S} {n m : ℕ} {δ δ' : Fin n → ℝ → S} {r : ℝ}

/-- **An isotopy of the surface moves the closed curves** below the other components. -/
theorem isotopicB_of_smoothIsotopic (hδ : IsCurveSystem δ) (hδ' : IsCurveSystem δ')
    (h : SmoothIsotopic (⋃ i, range (δ i)) (⋃ i, range (δ' i))) (hr : 0 < r)
    {a : Fin m → ℝ × ℝ → S × ℝ} (ha : ∀ δ : Fin n → ℝ → S, IsCurveSystem δ →
      IsTangleParam (𝓡∂ 2) M (fun i => verticalBand (δ i) (fun _ => 0) r) a)
    {L : Type*} (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam (ha δ hδ) σ).IsotopicB (StatedTangle.ofParam (ha δ' hδ') σ) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := h
  refine ⟨n, m, fun u i => verticalBand (fun t => (Φ (u, δ i t)).2) (fun _ => 0) r, fun _ => a, σ,
    ⟨fun i => ?_, fun j => ?_⟩, fun u _ => ha _ (hδ.comp_diffeomorph
      (SurfaceDiagram.timeDiffeo Φ hΦ u)), ?_, ?_⟩
  · refine contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => (Φ (q.1, δ i q.2)).2) ?_
      (h := fun _ => 0) contDiff_const (r := fun _ => r) contDiff_const
    exact contMDiff_snd.comp (Φ.contMDiff.comp
      (contDiff_fst.contMDiff.prodMk ((hδ.contMDiff i).comp contDiff_snd.contMDiff)))
  · exact ((ha δ hδ).1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · simp only [hΦ0]
    rfl
  · rw [StatedTangle.ofParam_val, bandSystemSet, bandSystemSet,
      bandSet_verticalBand_const_const _ _ hr, bandSet_verticalBand_const_const _ _ hr, ← hΦ1,
      image_iUnion]
    simp only [← range_comp]
    rfl

end Export.CurveStack
