/-
Integrals of one-forms over the unit interval.
-/
import Canon.Lemmas.Manifold.Integral.Parametrization
import Canon.Lemmas.Manifold.Integral.PartitionParametrization
import Canon.Lemmas.Manifold.Integral.Partition
import Canon.Lemmas.Manifold.Integral.RealLine
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Euclidean

/-!
# Integrals over the unit interval

The unit interval is parametrised, up to its two end points, by its left chart, in which the
standard orientation is that of the coordinate.
-/

open scoped Manifold Topology ContDiff
open Module MeasureTheory Set Filter

noncomputable section

namespace Manifold

local instance : ChartedSpace (EuclideanHalfSpace 1) unitInterval := instIccChartedSpace 0 1
local instance : IsManifold (𝓡∂ 1) ∞ unitInterval := instIsManifoldIcc 0 1

/-- The parametrisation of the unit interval by the line. -/
def unitPath (z : EuclideanSpace ℝ (Fin 1)) : unitInterval :=
  projIcc 0 1 zero_le_one (z 0)

theorem coe_unitPath {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Icc (0 : ℝ) 1) :
    (unitPath z : ℝ) = z 0 := by
  rw [unitPath, projIcc_of_mem zero_le_one hz]

theorem unitPath_eq_extChartAt_symm {c : unitInterval} (hc : (c : ℝ) < 1)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Ioo (0 : ℝ) 1) :
    (extChartAt (𝓡∂ 1) c).symm z = unitPath z := by
  apply Subtype.ext
  rw [coe_unitPath (Ioo_subset_Icc_self hz)]
  simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hc, OpenPartialHomeomorph.extend,
    PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply]
  simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, hz.1.le, hz.2.le]

theorem mdifferentiableAt_unitPath {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1) unitPath z := by
  have hc : ((unitPath z : unitInterval) : ℝ) < 1 := by
    rw [coe_unitPath (Ioo_subset_Icc_self hz)]; exact hz.2
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hr : range (𝓡∂ 1) ∈ 𝓝 z := mem_of_superset (ho.mem_nhds hz) fun y hy => by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hy.1.le
  have ht : z ∈ (extChartAt (𝓡∂ 1) (unitPath z)).target := by
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hc]
    simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, hz.1.le, hz.2]
  refine ((mdifferentiableWithinAt_extChartAt_symm ht).mdifferentiableAt hr).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with y hy
  exact (unitPath_eq_extChartAt_symm hc hy).symm

/-- The parametrisation is the left chart, so its differential is the identity. -/
theorem mfderiv_unitPath {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ∈ Ioo (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1) unitPath z v = v := by
  have hc : ((unitPath z : unitInterval) : ℝ) < 1 := by
    rw [coe_unitPath (Ioo_subset_Icc_self hz)]; exact hz.2
  have h1 := (hasMFDerivAt_subtypeVal_Icc_of_lt (0 : ℝ) 1 hc).comp z
    (mdifferentiableAt_unitPath hz).hasMFDerivAt
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have h2 : (fun y => ((unitPath y : unitInterval) : ℝ)) =ᶠ[𝓝 z] fun y => y 0 := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact coe_unitPath (Ioo_subset_Icc_self hy)
  have h3 := hasMFDerivAt_unique h1
    (hasMFDerivAt_iff_hasFDerivAt.2 (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      (x := z)).congr_of_eventuallyEq h2))
  show (show EuclideanSpace ℝ (Fin 1) from
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1) unitPath z v) = v
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => f v) h3

/-- The integral of a one-form over the unit interval is the Lebesgue integral of its value on
the positive unit vector. -/
theorem integral_unitInterval {α : (x : unitInterval) → TangentSpace (𝓡∂ 1) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡∂ 1) α) :
    integral (𝓡∂ 1) (Orientation.icc 0 1) α =
      ∫ t in Ioo (0 : ℝ) 1,
        α (projIcc 0 1 zero_le_one t) (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hinj : InjOn unitPath {z | z 0 ∈ Ioo (0 : ℝ) 1} := by
    intro z hz w hw h
    ext i
    rw [Subsingleton.elim i 0, ← coe_unitPath (Ioo_subset_Icc_self hz),
      ← coe_unitPath (Ioo_subset_Icc_self hw), h]
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  refine ((chartSum_basis (𝓡∂ 1) (Orientation.icc 0 1) α finrank_euclideanSpace_fin.symm lineBasis
    (finBasis ℝ _) (fun c => ⇑((chartPartition (𝓡∂ 1) unitInterval).1 c)) id).trans
    (chartSum_eq_setIntegral_of_parametrization (𝓡∂ 1) (Orientation.icc 0 1) hα
      isClosed_closure.isCompact finrank_euclideanSpace_fin.symm lineBasis
      (chartPartition (𝓡∂ 1) unitInterval).1.toPartitionOfUnity id
      (chartPartition_isSubordinate (𝓡∂ 1)) (g := unitPath) (U := {z | z 0 ∈ Ioo (0 : ℝ) 1})
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable)
      (fun z hz => mdifferentiableAt_unitPath hz) hinj ?_)).trans ?_
  swap
  · rw [← setIntegral_line (Ioo 0 1)]
    refine setIntegral_congr_fun
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable) fun z hz => ?_
    have hc : ((unitPath z : unitInterval) : ℝ) < 1 := by
      rw [coe_unitPath (Ioo_subset_Icc_self hz)]; exact hz.2
    simp only [mfderiv_unitPath hz, Orientation.icc_toFun_of_lt hc]
    have hs : frameSign (V := EuclideanSpace ℝ (Fin 1)) Orientation.line
        (fun i => lineBasis i) = 1 := by
      rw [frameSign, if_pos ⟨lineBasis, rfl, rfl⟩]
    refine (congrArg (fun s : ℝ => s • _) hs).trans ?_
    rw [one_smul]
    simp only [lineBasis_apply]
    rfl
  · intro c
    refine measure_mono_null (t := {z ∈ (extChartAt (𝓡∂ 1) c).target |
      (extChartAt (𝓡∂ 1) c).symm z ∈ ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set unitInterval)})
      ?_ ?_
    · rintro z ⟨hz, hz'⟩
      refine ⟨hz, ?_⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      set w := (extChartAt (𝓡∂ 1) c).symm z
      have h0 : (w : ℝ) ≠ 0 := fun h => hne.1 (Subtype.ext h)
      have h1 : (w : ℝ) ≠ 1 := fun h => hne.2 (Subtype.ext h)
      refine hz' ⟨EuclideanSpace.single 0 (w : ℝ), ⟨?_, ?_⟩, ?_⟩
      · simpa using lt_of_le_of_ne w.2.1 (Ne.symm h0)
      · simpa using lt_of_le_of_ne w.2.2 h1
      · show unitPath _ = w
        exact (congrArg (projIcc 0 1 zero_le_one) (by simp)).trans (projIcc_val zero_le_one w)
    · rw [lineBasis_addHaar]
      exact (Set.Finite.of_finite_image (((finite_singleton _).insert _).subset
        (image_subset_iff.2 fun z hz => hz.2))
        ((extChartAt (𝓡∂ 1) c).symm.injOn.mono fun z hz => hz.1)).measure_zero _

end Manifold

end
