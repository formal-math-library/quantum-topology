/-
Almost all values of a Lipschitz map between spaces of one dimension are regular.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Values of Lipschitz maps

A locally Lipschitz map between vector spaces of the same finite dimension has, for almost all
values `c`, an invertible derivative at each point where it takes the value `c`.

## Main result

* `BareCurves.ae_forall_exists_hasFDerivAt`
-/

open MeasureTheory Module Set Topology

namespace BareCurves

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

/-- The values at points without an invertible derivative, on an open set where the map is
Lipschitz. -/
private theorem measure_image_eq_zero (hd : finrank ℝ V = finrank ℝ P) {y : V → P} {K : NNReal}
    {W : Set V} (hW : IsOpen W) (hy : LipschitzOnWith K y W) :
    μ (y '' {z ∈ W | ¬ ∃ A : V ≃L[ℝ] P, HasFDerivAt y (A : V →L[ℝ] P) z}) = 0 := by
  borelize V
  let e : P ≃L[ℝ] V := .ofFinrankEq hd.symm
  have hμ : μ ≪ Measure.hausdorffMeasure (finrank ℝ V) := by
    rw [hd]
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h0 : μ (y '' {z ∈ W | ¬ DifferentiableAt ℝ y z}) = 0 := hμ <| by
    refine le_antisymm (((hy.mono (sep_subset _ _)).hausdorffMeasure_image_le
      (Nat.cast_nonneg _)).trans_eq ?_) zero_le
    have h := hy.ae_differentiableWithinAt_of_mem (μ := Measure.hausdorffMeasure (finrank ℝ V))
    rw [measure_eq_zero_iff_ae_notMem.2 (h.mono fun z h hz =>
      hz.2 ((h hz.1).differentiableAt (hW.mem_nhds hz.1))), mul_zero]
  have h1 : μ (y '' {z ∈ W | DifferentiableAt ℝ y z ∧ (e ∘L fderiv ℝ y z).det = 0}) = 0 := by
    have h := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ.map e) (f := e ∘ y)
      (s := {z ∈ W | DifferentiableAt ℝ y z ∧ (e ∘L fderiv ℝ y z).det = 0})
      (f' := fun z => e ∘L fderiv ℝ y z)
      (fun z hz => (e.hasFDerivAt.comp z hz.2.1.hasFDerivAt).hasFDerivWithinAt) fun z hz => hz.2.2
    exact measure_mono_null (fun c hc => by simpa [image_comp, e.injective.eq_iff] using hc)
      ((e.toHomeomorph.measurableEmbedding.map_apply μ _).symm.trans h)
  refine measure_mono_null ?_ (measure_union_null h0 h1)
  rw [← image_union]
  refine image_mono fun z hz => ?_
  by_cases h : DifferentiableAt ℝ y z
  · refine .inr ⟨hz.1, h, by_contra fun h' => hz.2
      ⟨((e ∘L fderiv ℝ y z).toContinuousLinearEquivOfDetNeZero h').trans e.symm, ?_⟩⟩
    convert h.hasFDerivAt
    ext v
    exact e.symm_apply_apply _
  · exact .inl ⟨hz.1, h⟩

/-- A locally Lipschitz map between spaces of one dimension has, for almost all values, an
invertible derivative wherever it takes the value. -/
theorem ae_forall_exists_hasFDerivAt {U : Set V} {y : V → P} (hU : IsOpen U)
    (hy : LocallyLipschitzOn U y) (hd : finrank ℝ V = finrank ℝ P) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → ∃ A : V ≃L[ℝ] P, HasFDerivAt y (A : V →L[ℝ] P) z := by
  have h (z : V) (hz : z ∈ U) : ∃ W ∈ 𝓝[U] z, μ (y ''
      {z ∈ W | ¬ ∃ A : V ≃L[ℝ] P, HasFDerivAt y (A : V →L[ℝ] P) z}) = 0 := by
    obtain ⟨K, t, ht, hK⟩ := hy hz
    rw [hU.nhdsWithin_eq hz] at ht
    exact ⟨interior t, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 ht),
      measure_image_eq_zero μ hd isOpen_interior (hK.mono interior_subset)⟩
  choose! W hW hμ using h
  obtain ⟨T, hTU, hT, hUT⟩ := TopologicalSpace.countable_cover_nhdsWithin hW
  filter_upwards [(ae_ball_iff hT).2 fun x hx => measure_eq_zero_iff_ae_notMem.1 (hμ x (hTU hx))]
    with c hc z hz h
  obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 (hUT hz)
  exact by_contra fun h' => hc x hx ⟨z, ⟨hz', h'⟩, h⟩

end BareCurves
