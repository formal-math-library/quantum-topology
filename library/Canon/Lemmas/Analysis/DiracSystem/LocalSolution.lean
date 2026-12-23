/-
Locally square integrable weak solutions of homogeneous systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Locally square integrable weak solutions

A locally square integrable weak solution of a homogeneous system of Dirac type is almost
everywhere equal to a smooth function on the open set where the system holds, and a continuously
differentiable weak solution satisfies the equation at every point.

## Main results

* `DiracSystem.exists_contDiffOn_ae_eq_of_compact`: smoothness of locally square integrable
  solutions.
* `DiracSystem.sum_fderiv_apply_eq_of_weak`: weak solutions of class `C¹` solve the equation.
-/

open MeasureTheory Filter Metric Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}

/-- A weak solution of a homogeneous system of Dirac type that is square integrable on the compact
subsets of an open set is almost everywhere equal there to a smooth function. -/
theorem exists_contDiffOn_ae_eq_of_compact (v : Module.Basis ι ℝ E) {U : Set E} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) {w : E → F}
    (hw : ∀ K ⊆ U, IsCompact K → MemLp w 2 (μ.restrict K))
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ i, ∫ x, ⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ ∂μ) + ∫ x, ⟪ψ x, b x (w x)⟫ ∂μ = 0) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧ u =ᵐ[μ.restrict U] w := by
  classical
  have hloc : ∀ x : U, ∃ V : Set E, IsOpen V ∧ x.1 ∈ V ∧ V ⊆ U ∧
      ∃ u : E → F, ContDiffOn ℝ ∞ u V ∧ ∀ᵐ y ∂μ, y ∈ V → u y = w y := by
    rintro ⟨x, hx⟩
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton hU
      (singleton_subset_iff.2 hx)
    set V := interior K
    have hVU : V ⊆ U := interior_subset.trans hKU
    obtain ⟨u, hu, hue⟩ := exists_contDiffOn_ae_eq (μ := μ) v isOpen_interior (U := V)
      (fun i => (ha i).mono hVU) (fun i j y hy => hsym i j y (hVU hy))
      (fun i j => (hG i j).mono hVU) (fun y hy => hpos y (hVU hy)) (hb.mono hVU)
      (w := K.indicator w) ((memLp_indicator_iff_restrict hK.measurableSet).2 (hw K hKU hK))
      fun ψ hψ hψs hψV => by
        rw [← h ψ hψ hψs (hψV.trans hVU)]
        have hin : ∀ y ∈ tsupport ψ, K.indicator w y = w y := fun y hy =>
          indicator_of_mem (interior_subset (hψV hy)) w
        congr 1
        · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ tsupport ψ
          · simp [hin y hy]
          · simp [fderiv_of_notMem_tsupport ℝ hy]
        · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ tsupport ψ
          · simp [hin y hy]
          · simp [image_eq_zero_of_notMem_tsupport hy]
    refine ⟨V, isOpen_interior, hxK rfl, hVU, u, hu, ?_⟩
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).1 hue] with y hy hyV
    rw [hy hyV, indicator_of_mem (interior_subset hyV)]
  choose V hV hxV hVU ul hul hule using hloc
  have heq : ∀ y z : U, EqOn (ul y) (ul z) (V y ∩ V z) := fun y z => by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hV y).inter (hV z))
      ((hul y).continuousOn.mono inter_subset_left) ((hul z).continuousOn.mono inter_subset_right)
    refine (ae_restrict_iff' ((hV y).inter (hV z)).measurableSet).2 ?_
    filter_upwards [hule y, hule z] with t h1 h2 ht
    rw [h1 ht.1, h2 ht.2]
  set u : E → F := fun y => if hy : y ∈ U then ul ⟨y, hy⟩ y else 0
  have hu : ∀ y : U, EqOn u (ul y) (V y) := fun y z hz => by
    simp only [u, dif_pos (hVU y hz)]
    exact heq _ y ⟨hxV ⟨z, _⟩, hz⟩
  refine ⟨u, fun y hy => ?_, ?_⟩
  · refine (((hul ⟨y, hy⟩).contDiffAt ((hV ⟨y, hy⟩).mem_nhds (hxV ⟨y, hy⟩))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    exact (hu ⟨y, hy⟩).eventuallyEq_of_mem ((hV ⟨y, hy⟩).mem_nhds (hxV ⟨y, hy⟩))
  · refine (ae_restrict_iff' hU.measurableSet).2 (ae_iff.2 (measure_null_of_locally_null _ ?_))
    intro y hy
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    refine ⟨_, inter_mem_nhdsWithin _ ((hV ⟨y, hy.1⟩).mem_nhds (hxV ⟨y, hy.1⟩)), ?_⟩
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (hule ⟨y, hy.1⟩))
    simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hz ⊢
    exact ⟨hz.2, fun he => hz.1.2 (by rw [hu ⟨y, hy.1⟩ hz.2, he])⟩

/-- A continuously differentiable weak solution of a homogeneous system on an open set satisfies
the equation at every point of it. -/
theorem sum_fderiv_apply_eq_of_weak (v : ι → E) {U : Set E} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) U) {b : E → F →L[ℝ] F} (hb : ContinuousOn b U) {u : E → F}
    (hu : ContDiffOn ℝ 1 u U)
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ i, ∫ x, ⟪fderiv ℝ ψ x (v i), a i x (u x)⟫ ∂μ) + ∫ x, ⟪ψ x, b x (u x)⟫ ∂μ = 0)
    {x : E} (hx : x ∈ U) :
    ∑ i, fderiv ℝ (fun y => a i y (u y)) x (v i) = b x (u x) := by
  set z : ι → E → F := fun i y => a i y (u y)
  have hz : ∀ i, ContDiffOn ℝ 1 (z i) U := fun i => (ha i).clm_apply hu
  have hzd : ∀ i, ContinuousOn (fun y => fderiv ℝ (z i) y (v i)) U := fun i =>
    ((hz i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hbu : ContinuousOn (fun y => b y (u y)) U := hb.clm_apply hu.continuousOn
  set r : E → F := fun y => b y (u y) - ∑ i, fderiv ℝ (z i) y (v i)
  have hr : ContinuousOn r U := hbu.sub (continuousOn_finsetSum _ fun i _ => hzd i)
  have hzero : ∀ᵐ y ∂μ, y ∈ U → r y = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hr.locallyIntegrableOn hU.measurableSet) fun g hg hgs hgU => ?_
    have hint : ∀ {g : E → ℝ} {q : E → F}, Continuous g → HasCompactSupport g →
        tsupport g ⊆ U → ContinuousOn q U → Integrable (fun y => g y • q y) μ := by
      intro g q hg hgs hgU hq
      refine (continuous_of_tsupport fun y hy => ?_).integrable_of_hasCompactSupport hgs.smul_right
      exact hg.continuousAt.smul (hq.continuousAt (hU.mem_nhds (hgU
        (tsupport_smul_subset_left _ _ hy))))
    have hparts : ∀ i, ∫ y, g y • fderiv ℝ (z i) y (v i) ∂μ =
        -∫ y, fderiv ℝ g y (v i) • z i y ∂μ := fun i =>
      integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
        (hint ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hgs.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hgU)
          (hz i).continuousOn)
        (hint hg.continuous hgs hgU (hzd i)) (hint hg.continuous hgs hgU (hz i).continuousOn)
        (fun y _ => hg.differentiable (by simp) y)
        fun y hy => ((hz i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hgU hy))
    refine ext_inner_left ℝ fun p => ?_
    have hψ := h (fun y => g y • p) (hg.smul contDiff_const) hgs.smul_right
      ((tsupport_smul_subset_left _ _).trans hgU)
    have hpi : ∀ {q : E → F}, Integrable q μ → ⟪p, ∫ y, q y ∂μ⟫ = ∫ y, ⟪p, q y⟫ ∂μ :=
      fun hq => (integral_inner hq p).symm
    have e1 : ∀ i, ∫ y, ⟪fderiv ℝ (fun y => g y • p) y (v i), a i y (u y)⟫ ∂μ =
        -⟪p, ∫ y, g y • fderiv ℝ (z i) y (v i) ∂μ⟫ := fun i => by
      rw [hparts i, inner_neg_right, neg_neg, hpi (hint
        ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) (hgs.fderiv_apply ℝ _)
        ((tsupport_fderiv_apply_subset ℝ _).trans hgU) (hz i).continuousOn)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [fderiv_smul_const (hg.differentiable (by simp) y), z, inner_smul_left, inner_smul_right]
    have e2 : ∫ y, ⟪g y • p, b y (u y)⟫ ∂μ = ⟪p, ∫ y, g y • b y (u y) ∂μ⟫ := by
      rw [hpi (hint hg.continuous hgs hgU hbu)]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp [inner_smul_left, inner_smul_right])
    rw [inner_zero_right]
    simp only [e1, e2, Finset.sum_neg_distrib] at hψ
    simp only [r, smul_sub, Finset.smul_sum]
    rw [integral_sub (hint hg.continuous hgs hgU hbu)
      (integrable_finsetSum _ fun i _ => hint hg.continuous hgs hgU (hzd i)),
      integral_finsetSum _ fun i _ => hint hg.continuous hgs hgU (hzd i), inner_sub_right,
      inner_sum]
    linarith
  have hr0 := Measure.eqOn_open_of_ae_eq (μ := μ) (g := fun _ => (0 : F))
    ((ae_restrict_iff' hU.measurableSet).2 hzero) hU hr continuousOn_const hx
  exact (sub_eq_zero.1 hr0).symm

end DiracSystem
