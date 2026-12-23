/-
The volume measure of an orthonormal frame.
-/
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.Riemannian.VolumeMeasure

/-!
# The volume measure of an orthonormal frame

* `Checks.FrameVolume.frameVolume_eq_volumeMeasure`: the volume measure of a frame of vector
  fields is the volume measure of every Riemannian metric for which the frame is orthonormal.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.FrameVolume

/-- If the values of a bilinear form on the vectors `v i` are those of an orthonormal family, the
volume of the parallelepiped spanned by them is the inverse of the density of the form. -/
theorem inv_volume_parallelepiped_eq {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (h : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) :
    (volume (parallelepiped v))⁻¹ = ENNReal.ofReal √(Matrix.det (Matrix.of fun i j =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b.constr ℝ v).toContinuousLinearMap
  have hT (i : Fin n) : T (b i) = v i := b.constr_basis ℝ v i
  have hdet : volume (parallelepiped v) = ENNReal.ofReal |T.det| := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume, Measure.addHaar_parallelepiped]
    congr 2
    have := b.det_comp (b.constr ℝ v) b
    rw [b.det_self, mul_one] at this
    rw [← show (b.constr ℝ v) ∘ b = v from funext hT]
    exact this
  have hs := Manifold.sqrt_det_gram_comp b B T
  have h1 : Matrix.det (fun i j => B (T (b i)) (T (b j))) = 1 := by
    rw [← Matrix.det_one (n := Fin n) (R := ℝ)]
    congr 1
    ext i j
    rw [hT, hT, h, Matrix.one_apply]
  have h2 : Matrix.det (fun i j => B (b i) (b j)) = Matrix.det (Matrix.of fun i j =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    congr 1
    ext i j
    simp [b]
  rw [h1, h2, Real.sqrt_one] at hs
  have h0 : 0 < |T.det| := abs_pos.2 fun h0 => by simp [h0] at hs
  rw [hdet, ← ENNReal.ofReal_inv_of_pos h0, inv_eq_of_mul_eq_one_right hs.symm]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {e : Fin n → (x : M) → TangentSpace (𝓡 n) x}

/-- The density of the metric in a chart is the inverse of the volume of the parallelepiped
spanned by an orthonormal frame. -/
theorem inv_volume_frame (he : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (x₀ : M) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) x₀).target) :
    (volume (parallelepiped fun i =>
      tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) x₀).symm y) x₀ ((extChartAt (𝓡 n) x₀).symm y)
        (e i ((extChartAt (𝓡 n) x₀).symm y))))⁻¹ =
      Riemannian.chartVolumeDensity g (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y := by
  refine inv_volume_parallelepiped_eq _ _ fun i j => ?_
  set x := (extChartAt (𝓡 n) x₀).symm y with hx
  have hxs : x ∈ (extChartAt (𝓡 n) x₀).source := (extChartAt (𝓡 n) x₀).map_target hy
  have hA : (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        tangentCoordChange (𝓡 n) x₀ x x := by
    rw [← Manifold.mfderiv_extChartAt_symm_eq_tangentCoordChange hxs,
      (extChartAt (𝓡 n) x₀).right_inv hy]
    rfl
  have hc (v : EuclideanSpace ℝ (Fin n)) :
      tangentCoordChange (𝓡 n) x₀ x x (tangentCoordChange (𝓡 n) x x₀ x v) = v := by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxs⟩, mem_extChartAt_source x⟩]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have key : Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (tangentCoordChange (𝓡 n) x x₀ x (e i x))
      (tangentCoordChange (𝓡 n) x x₀ x (e j x)) = g.inner x (e i x) (e j x) := by
    have h (v w : EuclideanSpace ℝ (Fin n)) :
        Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
          (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y v w =
          g.inner x (tangentCoordChange (𝓡 n) x₀ x x v) (tangentCoordChange (𝓡 n) x₀ x x w) := by
      rw [← hA]
      rfl
    exact (h _ _).trans (congrArg₂ (fun v w : TangentSpace (𝓡 n) x => g.inner x v w) (hc _) (hc _))
  exact key.trans (he x i j)

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume of an orthonormal frame in a chart is that of the metric. -/
theorem chartVolume_eq_chartVolumeMeasure
    (he : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (x₀ : M) :
    Manifold.chartVolume e x₀ =
      Riemannian.chartVolumeMeasure g (chartAt (EuclideanSpace ℝ (Fin n)) x₀) := by
  have ht : MeasurableSet (extChartAt (𝓡 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  unfold Manifold.chartVolume Riemannian.chartVolumeMeasure
  rw [← restrict_withDensity ht, Manifold.withDensity_inv_parallelepiped_eq volume
    (finBasis ℝ (EuclideanSpace ℝ (Fin n))).addHaar fun i y =>
      tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) x₀).symm y) x₀ ((extChartAt (𝓡 n) x₀).symm y)
        (e i ((extChartAt (𝓡 n) x₀).symm y)), restrict_withDensity ht,
    restrict_withDensity (chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_target.measurableSet]
  have htt : (extChartAt (𝓡 n) x₀).target = (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target := by
    simp [extChartAt]
  rw [htt]
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem (htt ▸ ht)] with y hy
  exact inv_volume_frame he x₀ (htt ▸ hy)

/-- **The volume of an orthonormal frame.**  If a frame of vector fields is orthonormal for a
Riemannian metric, its volume measure is the volume measure of the metric. -/
theorem frameVolume_eq_volumeMeasure
    (he : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    Manifold.frameVolume e = Riemannian.volumeMeasure g := by
  refine le_antisymm (iSup_le fun x₀ => ?_) (iSup₂_le fun c hc => Measure.le_iff.2 fun s hs => ?_)
  · rw [chartVolume_eq_chartVolumeMeasure he]
    exact le_iSup₂_of_le _ (chart_mem_atlas _ x₀) le_rfl
  have hl : IsLindelof c.source := by
    rw [← c.symm_image_target_eq_source]
    exact (HereditarilyLindelofSpace.isLindelof c.target).image_of_continuousOn c.continuousOn_symm
  obtain ⟨t, ht, hct⟩ := hl.elim_countable_subcover
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have hr := (Measure.restrict_biUnion_congr (μ := Manifold.frameVolume e)
    (ν := Riemannian.volumeMeasure g)
    (t := fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).source) ht).2 fun x _ => by
      refine Measure.ext fun u hu => ?_
      have hus := hu.inter (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.measurableSet
      rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
        Manifold.frameVolume_apply_of_subset e x hus inter_subset_right,
        chartVolume_eq_chartVolumeMeasure he,
        Riemannian.volumeMeasure_eq_chartVolumeMeasure (chart_mem_atlas _ x) hus inter_subset_right]
  have hsc := hs.inter c.open_source.measurableSet
  calc Riemannian.chartVolumeMeasure g c s
      = Riemannian.chartVolumeMeasure g c (s ∩ c.source) := by
        rw [← measure_inter_add_sdiff s c.open_source.measurableSet,
          Riemannian.chartVolumeMeasure_eq_zero_of_disjoint c
            (hs.diff c.open_source.measurableSet) disjoint_sdiff_left, add_zero]
    _ = Riemannian.volumeMeasure g (s ∩ c.source) :=
        (Riemannian.volumeMeasure_eq_chartVolumeMeasure hc hsc inter_subset_right).symm
    _ = Manifold.frameVolume e (s ∩ c.source) := by
        have h := congrArg (fun μ => μ (s ∩ c.source)) hr
        simp only [Measure.restrict_apply hsc,
          inter_eq_self_of_subset_left (inter_subset_right.trans hct)] at h
        exact h.symm
    _ ≤ Manifold.frameVolume e s := measure_mono inter_subset_left

end Checks.FrameVolume
