/-
The boundary of a holomorphic curve as a curve on the threefold.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.BareCurves.Linear.Curve

/-!
# The boundary of a curve on the threefold

## Main result

* `BareCurves.IsBorderedCurve.exists_boundaryMap`: the boundary of a curve with boundary on a
  threefold is a smooth curve on the threefold.
-/

open SkeinCount Manifold Manifold.BoundaryStatement Manifold.BoundaryChart
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The boundary of a curve with boundary on a threefold is a smooth curve on the threefold. -/
theorem IsBorderedCurve.exists_boundaryMap (hu : IsBorderedCurve J i u) :
    letI := boundaryChartedSpace 2 S
    ∃ b : (𝓡∂ 2).boundary S → M, ContMDiff (𝓡 1) (𝓡 3) ∞ b ∧ ∀ p, i (b p) = u p ∧ ∀ v,
      threefoldDeriv (E := E) i (b p) (mfderiv (𝓡 1) (𝓡 3) b p v) =
        curveDeriv u p (insertZero 2 v) := by
  let := boundaryChartedSpace 2 S
  have h0 := isManifold_boundary 2 S
  choose b hb using fun p : (𝓡∂ 2).boundary S => hu.mapsTo p.2
  have h1 : i ∘ b = u ∘ Subtype.val := funext hb
  have h2 := chartsRestrict_boundaryChartedSpace 2 S
  have h3 : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    contMDiff_subtypeVal _ h2
  have h4 : ContMDiff (𝓡 1) (𝓡 3) ∞ b := by
    refine (ContMDiff.iff_comp_isImmersion hu.isSmoothEmbedding.isImmersion).2 ⟨?_, ?_⟩
    · rw [hu.isSmoothEmbedding.isEmbedding.continuous_iff, h1]
      exact hu.contMDiff.continuous.comp continuous_subtype_val
    · rw [h1]
      exact hu.contMDiff.comp h3
  refine ⟨b, h4, fun p => ⟨hb p, fun v => ?_⟩⟩
  have h5 (f : (𝓡∂ 2).boundary S → X) (hf : f = i ∘ b) :
      (mfderiv (𝓡 1) 𝓘(ℝ, E) f p v : E) = mfderiv (𝓡 1) 𝓘(ℝ, E) (i ∘ b) p v := by
    subst hf
    rfl
  have h6 := h5 _ h1.symm
  rw [mfderiv_comp p (hu.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (x := p) (by simp)), mfderiv_comp p
        (hu.contMDiff.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (x := p) (by simp))] at h6
  exact h6.symm.trans (congrArg (curveDeriv (E := E) u p) (mfderiv_subtypeVal _ h2 p v))

end BareCurves

end
