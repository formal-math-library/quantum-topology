/-
The Chern–Simons form of a frame under local diffeomorphisms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.ChernSimons
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.RelatedFrame

/-!
# The Chern–Simons form of related frames

## Main results

* `Checks.ChernSimonsMetric.matrixChernSimonsForm_related`: a local diffeomorphism that carries one
  frame to another pulls back the Chern–Simons form of the second to that of the first.
-/

open Set Manifold StatementNotions.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {φ : N → M} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
  (hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) φ y).IsInvertible)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  (h : ∀ i y, mfderiv (𝓡 3) (𝓡 3) φ y (e' i y) = e i (φ y))
include hφ hinv h

/-- The connection forms of related frames correspond. -/
theorem frameConnectionEntry_related (k j : Fin 3) :
    frameConnectionEntry he' k j = pullback (𝓡 3) (𝓡 3) φ (frameConnectionEntry he k j) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (∑ i, frameLeviCivitaCoeff he' i j k y • he'.coeff i y) (v 0) =
    (∑ i, frameLeviCivitaCoeff he i j k (φ y) • he.coeff i (φ y))
      (mfderiv (𝓡 3) (𝓡 3) φ y (v 0))
  refine (LinearMap.sum_apply _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (LinearMap.sum_apply _ _ _).symm)
  show frameLeviCivitaCoeff he' i j k y * he'.coeff i y (v 0) =
    frameLeviCivitaCoeff he i j k (φ y) * he.coeff i (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y (v 0))
  rw [coeff_related he he' h]
  simp only [frameLeviCivitaCoeff, structureFunction_related hφ hinv he he' h]

/-- **The Chern–Simons forms of related frames correspond.** -/
theorem matrixChernSimonsForm_related :
    matrixChernSimonsForm (frameConnectionEntry he') =
      pullback (𝓡 3) (𝓡 3) φ (matrixChernSimonsForm (frameConnectionEntry he)) := by
  have hs := isSmoothForm_frameConnectionEntry he
  rw [show frameConnectionEntry he' = fun k j =>
    pullback (𝓡 3) (𝓡 3) φ (frameConnectionEntry he k j) from
      funext₂ (frameConnectionEntry_related hφ hinv he he' h)]
  simp only [matrixChernSimonsForm, extDeriv_pullback (hs _ _) hφ]
  funext y
  simp only [← pullback_wedgeOne, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  ext v
  simp [pullback_apply, ContinuousAlternatingMap.sum_apply, Finset.sum_apply]

end Checks.ChernSimonsMetric

end
