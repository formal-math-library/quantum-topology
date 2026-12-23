/-
Integration by parts on an open subset of the coordinate space, for vector valued maps.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Canon.Lemmas.Analysis.DifferentialOperator.Leibniz

/-!
# Integration by parts against test maps

A test map on an open `U ⊆ ι → ℝ` is smooth with compact support inside `U`.  Its pairing with a
map that is only smooth on `U` behaves as on the whole space: partial derivatives move to the
other side with the sign of their degree, and a continuous map orthogonal to all test maps is
zero on `U`.

## Main results

* `DifferentialOperator.integral_inner_multiPartial`: moving `∂ᵅ` to the other side.
* `DifferentialOperator.eqOn_zero_of_integral_inner_eq_zero`: test maps separate.
-/

open Set MeasureTheory EllipticTorus
open scoped ContDiff InnerProductSpace

noncomputable section

namespace DifferentialOperator

variable {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- The integral of a directional derivative of a compactly supported map vanishes. -/
theorem integral_fderiv_apply_eq_zero_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : (ι → ℝ) → G} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (v : ι → ℝ) : ∫ x, fderiv ℝ h x v = 0 := by
  have hi : Integrable fun x => fderiv ℝ h x v :=
    ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : ι → ℝ => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using hi)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) fun x _ => hh.differentiable one_ne_zero x

omit [IsScalarTower ℝ 𝕜 V] in
/-- The pairing of a test map with a map smooth on `U` is smooth everywhere. -/
theorem contDiff_inner_test (hU : IsOpen U) {f g : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f)
    (hfU : tsupport f ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ fun x => ⟪f x, g x⟫_𝕜 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hf.contDiffAt.inner 𝕜 (hg.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hfU h)] with y hy
    simp [show f y = 0 from hy]

omit [Fintype ι] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- The pairing of a test map with any map has compact support. -/
theorem hasCompactSupport_inner {f : (ι → ℝ) → V} (hf : HasCompactSupport f) (g : (ι → ℝ) → V) :
    HasCompactSupport fun x => ⟪f x, g x⟫_𝕜 :=
  hf.mono fun x hx h => hx (by simp [h])

omit [IsScalarTower ℝ 𝕜 V] in
/-- The pairing of a test map with a map smooth on `U` is integrable. -/
theorem integrable_inner_test (hU : IsOpen U) {f g : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    Integrable fun x => ⟪f x, g x⟫_𝕜 :=
  (contDiff_inner_test hU hf hfU hg).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_inner hfc g)

omit [IsScalarTower ℝ 𝕜 V] in
/-- One integration by parts against a test map. -/
theorem integral_inner_fderiv (hU : IsOpen U) {f g : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) (hg : ContDiffOn ℝ ∞ g U) (v : ι → ℝ) :
    ∫ x, ⟪fderiv ℝ f x v, g x⟫_𝕜 = -∫ x, ⟪f x, fderiv ℝ g x v⟫_𝕜 := by
  have hf' : ContDiff ℝ ∞ fun x => fderiv ℝ f x v :=
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  have hfU' := (tsupport_fderiv_apply_subset ℝ v).trans hfU
  have key : ∀ x, fderiv ℝ (fun y => ⟪f y, g y⟫_𝕜) x v =
      ⟪f x, fderiv ℝ g x v⟫_𝕜 + ⟪fderiv ℝ f x v, g x⟫_𝕜 := fun x => by
    by_cases hx : x ∈ U
    · exact fderiv_inner_apply 𝕜 (hf.differentiable (by simp) x)
        (differentiableAt_of_contDiffOn hU hg hx) v
    · have h0 : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hfU h)
      have h1 : (fun y => ⟪f y, g y⟫_𝕜) =ᶠ[nhds x] fun _ => (0 : 𝕜) :=
        h0.mono fun y hy => by simp [show f y = 0 from hy]
      rw [h1.fderiv_eq, h0.fderiv_eq,
        h0.eq_of_nhds]
      simp
  have h := integral_fderiv_apply_eq_zero_of_hasCompactSupport
    ((contDiff_inner_test (𝕜 := 𝕜) hU hf hfU hg).of_le (by simp))
    (hasCompactSupport_inner hfc g) v
  simp only [key] at h
  rw [integral_add (integrable_inner_test hU hf hfc hfU (contDiffOn_fderiv_apply hU hg v))
    (integrable_inner_test hU hf' (hfc.fderiv_apply ℝ v) hfU' hg)] at h
  exact eq_neg_of_add_eq_zero_right h

variable [DecidableEq ι]

/-- Derivatives of a test map along a list of coordinates are test maps. -/
theorem test_partialList (L : List ι) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (ι → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (partialList L f) ∧ HasCompactSupport (partialList L f) ∧
      tsupport (partialList L f) ⊆ tsupport f := by
  induction L with
  | nil => exact ⟨hf, hfc, subset_rfl⟩
  | cons i L ih => exact ⟨(ih.1.fderiv_right le_rfl).clm_apply contDiff_const,
      ih.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans ih.2.2⟩

/-- Partial derivatives of a test map are test maps. -/
theorem test_multiPartial (α : ι → ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (ι → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (multiPartial α f) ∧ HasCompactSupport (multiPartial α f) ∧
      tsupport (multiPartial α f) ⊆ tsupport f :=
  test_partialList (indexList α) hf hfc

omit [IsScalarTower ℝ 𝕜 V] in
/-- Integration by parts with a multi-index. -/
theorem integral_inner_multiPartial (hU : IsOpen U) (α : ι → ℕ) {f g : (ι → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ∫ x, ⟪multiPartial α f x, g x⟫_𝕜 =
      (-1) ^ (∑ i, α i) * ∫ x, ⟪f x, multiPartial α g x⟫_𝕜 := by
  induction α using multiIndex_induction generalizing f with
  | zero => simp
  | add_single α i ih =>
    rw [show multiPartial (α + Pi.single i 1) f =
        multiPartial α fun x => fderiv ℝ f x (coordVector i) from funext fun x =>
      multiPartial_add_single isOpen_univ α i hf.contDiffOn (mem_univ x),
      ih ((hf.fderiv_right le_rfl).clm_apply contDiff_const) (hfc.fderiv_apply ℝ _)
        ((tsupport_fderiv_apply_subset ℝ _).trans hfU),
      integral_inner_fderiv hU hf hfc hfU (contDiffOn_multiPartial hU hg α)]
    have hd : ∑ j, (α + (Pi.single i 1 : ι → ℕ)) j = (∑ j, α j) + 1 := by
      simp [Finset.sum_add_distrib, Finset.sum_pi_single']
    rw [hd, pow_succ, mul_neg, mul_assoc, neg_one_mul, mul_neg]
    congr 2
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · simp only [multiPartial_single_add hU α i hg hx]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hfU h)]

omit [DecidableEq ι] in
/-- A map continuous on `U` and orthogonal to all test maps vanishes on `U`. -/
theorem eqOn_zero_of_integral_inner_eq_zero (hU : IsOpen U) {g : (ι → ℝ) → V}
    (hg : ContinuousOn g U)
    (h : ∀ u : (ι → ℝ) → V, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ U →
      ∫ x, ⟪u x, g x⟫_𝕜 = 0) : EqOn g 0 U := by
  intro x hx
  refine ext_inner_left 𝕜 fun v => ?_
  have hc : ContinuousOn (fun y => ⟪v, g y⟫_𝕜) U := continuousOn_const.inner hg
  have ha : ∀ᵐ y, y ∈ U → ⟪v, g y⟫_𝕜 = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn hU.measurableSet) fun χ hχ hχc hχU => ?_
    have := h (fun y => χ y • v) (hχ.smul contDiff_const) hχc.smul_right
      ((tsupport_smul_subset_left χ fun _ => v).trans hχU)
    have e : ∀ y, ⟪χ y • v, g y⟫_𝕜 = χ y • ⟪v, g y⟫_𝕜 := fun y => by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal,
        RCLike.real_smul_eq_coe_mul]
    simpa only [e] using this
  simpa using Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 ha) hU hc
    continuousOn_const hx

end DifferentialOperator
