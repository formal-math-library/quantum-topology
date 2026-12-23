/-
The gauge transformations are the continuous maps to the circle of class `L²_2`.
-/
import Canon.Lemmas.Checks.SeibergWitten.SobolevEmbedding
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth
import Canon.SeibergWitten.Gauge

/-!
# Gauge transformations are continuous

On a closed three-manifold with a frame the functions of Sobolev class `L²_2` are continuous.  So a
gauge transformation is a function of this class that takes values in the unit circle, at every
point and not only almost everywhere.

## Main results

* `Checks.SeibergWitten.exists_continuous_ae_eq_of_memFrameL2Sobolev`: functions of class `L²_2`
  are continuous.
* `Checks.SeibergWitten.isGaugeTransformation_iff`: the gauge transformations.
-/

open MeasureTheory Module Set Filter Function Manifold Manifold.SobolevEmbedding SeibergWitten
open scoped ContDiff Topology

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

section

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- A function of class `L²_2` cut off in a chart is almost everywhere equal to a continuous one. -/
theorem exists_continuous_ae_eq_cutoff (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E ≤ 3)
    (x₀ : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχs : tsupport χ ⊆ (chartAt H x₀).source)
    {f : M → ℝ} (hf : MemFrameL2Sobolev he 2 f) :
    ∃ q : M → ℝ, Continuous q ∧ (fun x => χ x * f x) =ᵐ[frameVolume e] q := by
  obtain ⟨χ', hχ', h1, -⟩ := exists_tsupport_one_of_isOpen_isClosed (chartAt H x₀).open_source
    isClosed_closure.isCompact (isClosed_tsupport χ) hχs
  have hsub : tsupport χ ⊆ tsupport χ' := fun x hx =>
    subset_closure (by rw [mem_support, h1 hx]; exact one_ne_zero)
  set K := extChartAt I x₀ '' tsupport χ
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono (by rwa [extChartAt_source]))
  obtain ⟨u, hu, hue⟩ := exists_continuous_ae_eq_of_basis (finBasis ℝ E) hE hK
    (memSobolevOn_chartExtend he x₀ 2 hχ hχs subset_rfl hK (HasCompactSupport.of_compactSpace χ) hf)
  have hq : Continuous fun x => χ' x * u (extChartAt I x₀ x) :=
    continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ (extChartAt I x₀).source
      · exact χ'.continuous.continuousAt.mul (hu.continuousAt.comp (continuousAt_extChartAt' hx))
      · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
        rw [extChartAt_source] at hx
        filter_upwards [(isClosed_tsupport χ').isOpen_compl.mem_nhds fun h => hx (hχ' h)] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨_, hq, ?_⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ (isClosed_tsupport χ').isCompact hχ'
    (p := 2) ENNReal.ofNat_ne_top
  have hdm : AEStronglyMeasurable (fun x => χ x * f x - χ' x * u (extChartAt I x₀ x))
      (frameVolume e) :=
    (hχ.continuous.aestronglyMeasurable.mul hf.memLp.1).sub hq.aestronglyMeasurable
  obtain ⟨-, -, hle⟩ := hC _ hdm fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport (f := χ) fun h => hx (hsub h)]
  have hz : chartExtend I x₀ (fun x => χ x * f x - χ' x * u (extChartAt I x₀ x))
      =ᵐ[(finBasis ℝ E).addHaar] 0 := by
    filter_upwards [hue] with y hy
    by_cases hyT : y ∈ (extChartAt I x₀).target
    · rw [chartExtend_apply _ _ hyT] at hy ⊢
      rw [hy, (extChartAt I x₀).right_inv hyT]
      by_cases hyK : (extChartAt I x₀).symm y ∈ tsupport χ
      · rw [h1 hyK, Pi.one_apply, one_mul, sub_self, Pi.zero_apply]
      · rw [image_eq_zero_of_notMem_tsupport hyK, zero_mul] at hy
        simp [← hy]
    · exact indicator_of_notMem hyT _
  rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff hdm two_ne_zero] at hle
  filter_upwards [hle] with x hx using sub_eq_zero.1 hx

/-- **The functions of class `L²_2` are continuous** on a closed manifold of dimension at most three
with a frame. -/
theorem exists_continuous_ae_eq_of_memFrameL2Sobolev {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E ≤ 3) {f : M → V} (hf : MemFrameL2Sobolev he 2 f) :
    ∃ q : M → V, Continuous q ∧ f =ᵐ[frameVolume e] q := by
  suffices h : ∀ f : M → ℝ, MemFrameL2Sobolev he 2 f →
      ∃ q : M → ℝ, Continuous q ∧ f =ᵐ[frameVolume e] q by
    set b := finBasis ℝ V
    choose q hq hqe using fun j => h _ (hf.clm_comp (b.coord j).toContinuousLinearMap)
    refine ⟨fun x => ∑ j, q j x • b j, by fun_prop, ?_⟩
    filter_upwards [eventually_all.2 hqe] with x hx
    simp only [← hx]
    exact (b.sum_repr (f x)).symm
  intro f hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x : t => (chartAt H (x : M)).source) (fun x => (chartAt H (x : M)).open_source)
    (by simpa [iUnion_subtype] using ht)
  choose q hq hqe using fun c : t =>
    exists_continuous_ae_eq_cutoff he hE (c : M) (ρ c).contMDiff (hρ c) hf
  refine ⟨fun x => ∑ c, q c x, continuous_finsetSum _ fun c _ => hq c, ?_⟩
  filter_upwards [eventually_all.2 hqe] with x hx
  rw [← Finset.sum_congr rfl fun c _ => hx c, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    ρ.sum_eq_one (mem_univ x), one_mul]

end

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The gauge transformations are the functions of class `L²_2` with values in the circle**: such
a function is almost everywhere equal to exactly one continuous map to the circle. -/
theorem isGaugeTransformation_iff (hE : finrank ℝ E = 3) (γ : M → ℂ) :
    IsGaugeTransformation he γ ↔
      MemFrameL2Sobolev he 2 γ ∧ ∃! δ : C(M, Circle), γ =ᵐ[frameVolume e] fun x => δ x := by
  have := isOpenPosMeasure_frameVolume he
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · obtain ⟨q, hq, hγq⟩ := exists_continuous_ae_eq_of_memFrameL2Sobolev he hE.le h.1
    have h1 : (fun x => ‖q x‖) = fun _ => (1 : ℝ) := (hq.norm.ae_eq_iff_eq (frameVolume e)
      continuous_const).1 (by filter_upwards [hγq, h.2] with x hx hx' using by rw [← hx, hx'])
    refine ⟨⟨fun x => ⟨q x, mem_sphere_zero_iff_norm.2 (congrFun h1 x)⟩, by fun_prop⟩, hγq,
      fun δ hδ => ContinuousMap.ext fun x => Subtype.ext ?_⟩
    exact congrFun (((continuous_subtype_val.comp δ.continuous).ae_eq_iff_eq (frameVolume e) hq).1
      (hδ.symm.trans hγq)) x
  · obtain ⟨δ, hδ, -⟩ := h.2
    filter_upwards [hδ] with x hx
    rw [hx, Circle.norm_coe]

end Checks.SeibergWitten
