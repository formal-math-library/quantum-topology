/-
The squash round a window followed by a chart of the node.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowSquash
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement

/-!
# Space embedded round a window

The squash of space into the outer box of a window, followed by a chart of a neighbourhood of the
box, is a positive embedding of space that shows the placed window as the chart does.

## Main results

* `SkeinStructure.NullType.exists_windowEmbedding`: the embedding after a chart.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- The embedding after a chart of the box is a positive embedding. -/
theorem isPositiveEmbedding_comp_chart {σ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ}
    (hσ : ContDiff ℝ ∞ σ) (hinj : Injective σ)
    (hor : ∀ y, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.ofModel
      𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) σ y)
    (hbox : ∀ y, σ y ∈ outerBox) {U : Set (ℝ × ℂ)} (hU : IsOpen U) (hbU : outerBox ⊆ U)
    {ψ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hψ : ContDiffOn ℝ ∞ ψ U) (hψi : InjOn ψ U)
    (hψo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3) ψ p) :
    Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (ψ ∘ σ) := by
  refine Canon.isPositiveEmbedding_of_det_fderiv_pos
    (hψ.comp_contDiff hσ fun y => hbU (hbox y))
    (fun y y' h => hinj (hψi (hbU (hbox y)) (hbU (hbox y')) h)) fun y => ?_
  have h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (ψ ∘ σ) y :=
    (hψo _ (hbU (hbox y))).comp (hor y)
      ((hψ.contDiffAt (hU.mem_nhds (hbU (hbox y)))).differentiableAt (by simp)).mdifferentiableAt
      (hσ.differentiable (by simp) y).mdifferentiableAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h
  exact lt_of_lt_of_eq h (Manifold.Orientation.basisFun_det_apply_single
    (fderiv ℝ (ψ ∘ σ) y : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- **The embedding after a chart.**  A chart of a neighbourhood of the outer box extends from
the placed inner box to a positive embedding of space into its image of the outer box, and over
the band the height is that of the node in the given scale. -/
theorem exists_windowEmbedding {χ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℂ)}
    (hU : IsOpen U) (hbU : outerBox ⊆ U) (hχ : ContDiffOn ℝ ∞ χ U) (hχi : InjOn χ U)
    (hχo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3) χ p)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, 0 < deriv σ t) (hσs : Surjective σ)
    (h₁ : σ (-(133 / 100)) ≤ -2) (h₂ : 2 ≤ σ (233 / 100)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) φ ∧
      range φ ⊆ χ '' outerBox ∧ (∀ p ∈ innerBox, φ (windowPlace σ p) = χ p) ∧
      ∀ y, |y 2| ≤ 2 → ∃ p ∈ outerBox, φ y = χ p ∧
        windowHeight p.2 ∈ Icc (-(133 / 100) : ℝ) (233 / 100) ∧ σ (windowHeight p.2) = y 2 := by
  obtain ⟨P, hP, hPi, hPo, hPb, hPin, hPband⟩ := exists_windowSquash hσ hσ' hσs h₁ h₂
  exact ⟨χ ∘ P, isPositiveEmbedding_comp_chart hP hPi hPo hPb hU hbU hχ hχi hχo,
    range_subset_iff.2 fun y => mem_image_of_mem χ (hPb y),
    fun p hp => congrArg χ (hPin p hp),
    fun y hy => ⟨P y, hPb y, rfl, (hPband y hy).1, (hPband y hy).2⟩⟩

end SkeinStructure.NullType

end
