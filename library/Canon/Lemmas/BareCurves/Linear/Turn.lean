/-
The complex structure on the tangent planes of a Riemann surface with boundary.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.FurtherProofs.SkeinCount.BorderedOrientation

/-!
# Multiplication by `i` on a Riemann surface with boundary

## Main results

* `BareCurves.tangentCoordChange_turn`: changes of charts are complex linear, also on the boundary.
* `BareCurves.contMDiff_turn`: multiplication by `i` is smooth.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

theorem turn_turn (v : EuclideanSpace ℝ (Fin 2)) : turn (turn v) = -v := by
  ext k
  fin_cases k <;> simp [turn]

theorem planeEquiv_turn (v : EuclideanSpace ℝ (Fin 2)) :
    planeEquiv (turn v) = Complex.I * planeEquiv v := by
  rw [planeEquiv_apply, planeEquiv_apply]
  apply Complex.ext <;> simp [turn]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {x x₀ y : S}

/-- At interior points the changes of charts are complex linear. -/
private theorem tangentCoordChange_turn_of_interior
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy₀ : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (hi : (𝓡∂ 2).IsInteriorPoint y)
    (v : EuclideanSpace ℝ (Fin 2)) : tangentCoordChange (𝓡∂ 2) x x₀ y (turn v) =
      turn (tangentCoordChange (𝓡∂ 2) x x₀ y v) := by
  set e := chartAt (EuclideanHalfSpace 2) x
  set e' := chartAt (EuclideanHalfSpace 2) x₀
  set w : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) x y with hw
  have hw0 : 0 < w 0 := by
    have h := interior_mono (OpenPartialHomeomorph.extend_target_subset_range e)
      ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ 2) (n := ∞) (by norm_num)
        (chart_mem_atlas (EuclideanHalfSpace 2) x) hy).1 hi)
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h
  have hz : planeEquiv w ∈ {z : ℂ | 0 < z.im ∧
      EuclideanHalfSpace.ofComplex z ∈ (e.symm ≫ₕ e').source} := by
    refine ⟨hw0, ?_⟩
    rw [ofComplex_planeEquiv, show (𝓡∂ 2).symm w = e y from (𝓡∂ 2).left_inv (e y)]
    exact ⟨e.map_source hy, (congrArg (· ∈ e'.source) (e.left_inv hy)).mpr hy₀⟩
  have hg := ((BorderedRiemannSurface.isHolomorphicInside e (chart_mem_atlas _ x) e'
    (chart_mem_atlas _ x₀)).differentiableAt (((isOpen_lt continuous_const
      Complex.continuous_im).inter ((e.symm ≫ₕ e').open_source.preimage
        EuclideanHalfSpace.continuous_ofComplex)).mem_nhds hz)).hasFDerivAt
  have hF := planeEquiv.symm.hasFDerivAt.comp w
    ((hg.restrictScalars ℝ).comp w planeEquiv.hasFDerivAt)
  have hF' : HasFDerivAt (extChartAt (𝓡∂ 2) x₀ ∘ (extChartAt (𝓡∂ 2) x).symm) _ w :=
    hF.congr_of_eventuallyEq (.of_forall fun u => by
      simp only [Function.comp_apply, ofComplex_planeEquiv]
      exact (planeEquiv.symm_apply_apply _).symm)
  rw [tangentCoordChange_def,
    hF'.hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))]
  refine planeEquiv.injective ?_
  simp [planeEquiv_turn, mul_assoc]

/-- **Changes of charts are complex linear**. -/
theorem tangentCoordChange_turn (hy : y ∈ (extChartAt (𝓡∂ 2) x).source)
    (hy₀ : y ∈ (extChartAt (𝓡∂ 2) x₀).source) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange (𝓡∂ 2) x x₀ y (turn v) = turn (tangentCoordChange (𝓡∂ 2) x x₀ y v) := by
  have h1 : (extChartAt (𝓡∂ 2) x).source ∩ (extChartAt (𝓡∂ 2) x₀).source ∈ 𝓝 y :=
    ((isOpen_extChartAt_source x).inter (isOpen_extChartAt_source x₀)).mem_nhds ⟨hy, hy₀⟩
  have h2 := (continuousOn_tangentCoordChange x x₀).continuousAt h1
  refine tendsto_nhds_unique_of_frequently_eq (h2.clm_apply continuousAt_const)
    (turn.continuous.continuousAt.comp (h2.clm_apply continuousAt_const))
      (((mem_closure_iff_frequently.1 ((𝓡∂ 2).dense_interior (M := S) y)).and_eventually
        h1).mono fun z hz => ?_)
  rw [extChartAt_source, extChartAt_source] at hz
  exact tangentCoordChange_turn_of_interior hz.2.1 hz.2.2 hz.1 v

/-- Multiplication by `i` is smooth on the tangent bundle. -/
theorem contMDiff_turn : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
    fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, turn v.2⟩ : TangentBundle (𝓡∂ 2) S) := fun v => by
  obtain ⟨h1, h2⟩ := Bundle.contMDiffAt_totalSpace.1 (contMDiffAt_id (I := (𝓡∂ 2).tangent)
    (n := ∞) (x := v))
  refine Bundle.contMDiffAt_totalSpace.2 ⟨h1, ?_⟩
  refine (turn.contMDiff.contMDiffAt.comp v h2).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓡∂ 2)
    v.1).mem_nhds (mem_extChartAt_source v.1))] with w hw
  exact tangentCoordChange_turn (mem_extChartAt_source w.1) hw w.2

end BareCurves

end
