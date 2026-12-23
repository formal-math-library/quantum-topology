/-
Riemann surfaces are orientable topological surfaces.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Riemann surfaces are orientable

The complex charts, read in the Euclidean plane, are an atlas of local degree one.

## Main results

* `Surface.isOrientableManifold_of_riemannSurface`: the orientability.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SecondCountableTopology S]

/-- A Riemann surface is an orientable surface. -/
theorem isOrientableManifold_of_riemannSurface : Canon.IsOrientableManifold 2 S := by
  let R : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  let c : S → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := fun p =>
    (chartAt ℂ p).transHomeomorph R.toHomeomorph
  have hsrc : ∀ p, (c p).source = (chartAt ℂ p).source := fun p => rfl
  have hint : Canon.manifoldInterior 2 S = univ :=
    eq_univ_of_forall fun p => ⟨c p, mem_chart_source ℂ p⟩
  refine ⟨Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint, range c,
    fun p _ => ⟨c p, mem_range_self p, mem_chart_source ℂ p⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z ⟨hx, hy⟩
  have hx' : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).source := by simpa [hsrc] using hx
  have hy' : z ∈ (extChartAt 𝓘(ℝ, ℂ) y).source := by simpa [hsrc] using hy
  set T := tangentCoordChange 𝓘(ℝ, ℂ) x y z
  have hT : HasFDerivAt ((extChartAt 𝓘(ℝ, ℂ) y) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) T
      (extChartAt 𝓘(ℝ, ℂ) x z) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (x := x) (y := y) (z := z)
      ⟨hx', hy'⟩
    simpa only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] using h
  have hdet : 0 < LinearMap.det T.toLinearMap :=
    FloerAnalysis.det_tangentCoordChange_pos hx' hy'
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (R : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (T.comp (R.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))
  have hA : 0 < LinearMap.det A.toLinearMap := by
    rw [show A.toLinearMap = R.toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap ∘ₗ
      R.toLinearEquiv.symm.toLinearMap from rfl, LinearMap.det_conj]
    exact hdet
  let A' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.equivOfDetNeZero _ hA.ne').toContinuousLinearEquiv
  have hAA : (A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = A :=
    ContinuousLinearMap.ext fun v => rfl
  have hs : c x z ∈ ((c x).symm.trans (c y)).source := by
    refine ⟨(c x).map_source hx, ?_⟩
    show (c x).symm (c x z) ∈ (c y).source
    rwa [(c x).left_inv hx]
  have hzc : c x z = R (extChartAt 𝓘(ℝ, ℂ) x z) := rfl
  refine (Canon.isOrientationPreservingAt_iff_det_pos (L := A') ?_
    (Canon.OpenPartialHomeomorph.eventually_continuousAt ((c x).symm.trans (c y)) hs)).2
      (hAA.symm ▸ hA)
  · rw [hAA]
    have h1 : HasFDerivAt (R ∘ ((extChartAt 𝓘(ℝ, ℂ) y) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm))
        ((R : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp T) (R.symm (c x z)) := by
      rw [hzc, R.symm_apply_apply]
      exact R.hasFDerivAt.comp _ hT
    exact (h1.comp (c x z) R.symm.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun v => rfl)

end Surface

end
