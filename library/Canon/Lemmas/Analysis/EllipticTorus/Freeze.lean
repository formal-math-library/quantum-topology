/-
Freezing the leading coefficients of an elliptic operator at a point of the cube.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Canon.Lemmas.Analysis.EllipticTorus.CutoffKernel
import Canon.Lemmas.Analysis.EllipticTorus.Symbol

/-!
# Freezing

An operator `∑ a α • ∂ ^ α` with smooth coefficients near a point of the cube, elliptic at the
point, acts on functions supported close to the point as a nearly elliptic system: the leading
coefficients at the point are the constant part, their cut-off variation is small.

## Main results

* `EllipticTorus.exists_nearlyElliptic_freeze`: the freezing.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- The open cube is open. -/
theorem isOpen_openCube : IsOpen (openCube ι) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- A function smooth on an open set times a cut-off supported there is smooth. -/
theorem contDiff_smul_cutoff {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ U) {g : E → X} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ fun x => φ x • g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq ?_
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h))] with y hy
    simp [hy]

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Iterated partials of a function vanish outside the closure of its support. -/
theorem partialList_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (ι → ℝ) → F} {x : ι → ℝ} (hx : x ∉ tsupport f)
    (l : List ι) : partialList l f x = 0 := by
  have h0 : ∀ l : List ι, partialList l (0 : (ι → ℝ) → F) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => funext y; simp [partialList, partialAlong, ih]
  rw [partialList_congr (isClosed_tsupport f).isOpen_compl
    (g := (0 : (ι → ℝ) → F))
    (fun y hy => image_eq_zero_of_notMem_tsupport (f := f) hy) l hx, h0]
  rfl

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- An operator elliptic at a point of the cube acts near the point as a nearly elliptic
system. -/
theorem exists_nearlyElliptic_freeze {U : Set (ι → ℝ)} (hU : IsOpen U) {S : Finset (ι → ℕ)}
    {m : ℕ} (hm : 0 < m) (hS : ∀ α ∈ S, degree α ≤ m) {a : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W}
    (ha : ∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U ∩ openCube ι)
    (hell : IsEllipticSymbol (S.filter fun α => degree α = m) fun α => a α x₀) :
    ∃ N : Set (ι → ℝ), IsOpen N ∧ x₀ ∈ N ∧ IsCompact (closure N) ∧
      closure N ⊆ U ∩ openCube ι ∧ ∃ P : NearlyElliptic ι V W, P.order = m ∧
        ∀ v : (ι → ℝ) → V, ContDiff ℝ ∞ v → tsupport v ⊆ N →
          P.apply (coeff v) = coeff fun y => ∑ α ∈ S, a α y (multiPartial α v y) := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  set top := S.filter fun α => degree α = m with htop
  set low := S.filter fun α => ¬ degree α = m with hlow
  have hdeg : ∀ α ∈ top, degree α = m := fun α hα => (Finset.mem_filter.1 hα).2
  have hdlow : ∀ α ∈ low, degree α < m := fun α hα =>
    lt_of_le_of_ne (hS α (Finset.mem_filter.1 hα).1) (Finset.mem_filter.1 hα).2
  obtain ⟨c₀, ε, hε, hbound, hsmall⟩ := hell.exists_small hm hdeg
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ U ∩ openCube ι ∧ ∀ α ∈ top, ‖a α y - a α x₀‖ ≤ ε := by
    have hm' : ∀ᶠ y in 𝓝 x₀, y ∈ U ∩ openCube ι := (hU.inter isOpen_openCube).mem_nhds hx₀
    refine hm'.and ?_
    refine (Finset.eventually_all top).2 fun α hα => ?_
    have hc : ContinuousAt (fun y => a α y - a α x₀) x₀ :=
      ((ha α (Finset.mem_filter.1 hα).1).continuousOn.continuousAt
        (hU.mem_nhds hx₀.1)).sub continuousAt_const
    have h : Tendsto (fun y => ‖a α y - a α x₀‖) (𝓝 x₀) (𝓝 0) := by simpa using hc.norm.tendsto
    exact (h.eventually_lt_const (by exact_mod_cast hε)).mono fun y hy => hy.le
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  let φ : ContDiffBump x₀ := ⟨R / 2, R, by linarith, by linarith⟩
  have hφsupp : tsupport φ ⊆ Metric.closedBall x₀ R := φ.tsupport_eq.subset
  have hsuppU : tsupport φ ⊆ U := fun y hy => (hball (hφsupp hy)).1.1
  set ge : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W := fun α y => φ y • (a α y - a α x₀) with hge
  set gb : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W := fun α y => φ y • a α y with hgb
  have hcube : ∀ g : (ι → ℝ) → V →L[ℂ] W, tsupport (fun y => φ y • g y) ⊆ openCube ι := fun g =>
    (tsupport_smul_subset_left φ g).trans fun y hy => (hball (hφsupp hy)).1.2
  have hged : ∀ α ∈ S, ContDiff ℝ ∞ (ge α) := fun α hα =>
    contDiff_smul_cutoff hU φ.contDiff hsuppU ((ha α hα).sub contDiffOn_const)
  have hgbd : ∀ α ∈ S, ContDiff ℝ ∞ (gb α) := fun α hα =>
    contDiff_smul_cutoff hU φ.contDiff hsuppU (ha α hα)
  have hmem : ∀ {α}, α ∈ top → α ∈ S := fun hα => (Finset.mem_filter.1 hα).1
  have hmem' : ∀ {α}, α ∈ low → α ∈ S := fun hα => (Finset.mem_filter.1 hα).1
  let P : NearlyElliptic ι V W :=
    { order := m
      order_pos := hm
      top := top
      low := low
      degree_top := hdeg
      degree_low := hdlow
      A := fun α => a α x₀
      e := fun α => coeff (periodize (ge α))
      b := fun α => coeff (periodize (gb α))
      rapid_e := fun α hα r => kerNorm_coeff_ne_top r (isPeriodic_periodize _)
        (contDiff_periodize (hcube _) (hged α (hmem hα)))
      rapid_b := fun α hα r => kerNorm_coeff_ne_top r (isPeriodic_periodize _)
        (contDiff_periodize (hcube _) (hgbd α (hmem' hα)))
      c₀ := c₀
      elliptic := hbound
      ε := ε
      small := fun α hα w => by
        refine sobNorm_zero_conv_coeff_le (isPeriodic_periodize _)
          (contDiff_periodize (hcube _) (hged α (hmem hα))) (fun x hx => ?_) w
        rw [periodize_of_mem_Icc (hcube _) (unitCube_subset_Icc hx)]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
        by_cases hxR : x ∈ Metric.closedBall x₀ R
        · exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans ((hball hxR).2 α hα)
        · rw [image_eq_zero_of_notMem_tsupport (f := φ) fun h => hxR (hφsupp h), zero_mul]
          exact ε.coe_nonneg
      small_enough := hsmall }
  have hsub : closure (Metric.ball x₀ (R / 2)) ⊆ Metric.closedBall x₀ R :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  refine ⟨Metric.ball x₀ (R / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hsub,
    hsub.trans fun y hy => (hball hy).1, P, rfl, fun v hv hvN => ?_⟩
  have hvc : tsupport v ⊆ openCube ι := fun y hy =>
    (hball (hsub (subset_closure (hvN hy)))).1.2
  have hu : ∀ α, Continuous (multiPartial α v) := fun α => continuousOn_univ.1
    (contDiffOn_multiPartial isOpen_univ hv.contDiffOn α).continuousOn
  have hprod : ∀ (g : (ι → ℝ) → V →L[ℂ] W), tsupport g ⊆ openCube ι → ContDiff ℝ ∞ g →
      ∀ α, conv (coeff (periodize g)) (deriv α (coeff v)) =
        coeff fun x => g x (multiPartial α v x) := fun g hg hgd α => by
    rw [← coeff_multiPartial_of_tsupport α hvc hv,
      ← coeff_clm_apply (isPeriodic_periodize g) (contDiff_periodize hg hgd)
        (integrableOn_unitCube (hu α))]
    exact coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun x hx => by
      simp only [periodize_of_mem_Icc hg (unitCube_subset_Icc hx)])
  have hterm : ∀ {g : (ι → ℝ) → V →L[ℂ] W}, Continuous g → ∀ α,
      IntegrableOn (fun x => g x (multiPartial α v x)) (unitCube ι) :=
    fun hg α => integrableOn_unitCube (hg.clm_apply (hu α))
  have e1 : (fun n => ∑ α ∈ top, monomial α n • a α x₀ (coeff v n)) =
      coeff (∑ α ∈ top, fun x => a α x₀ (multiPartial α v x)) := by
    rw [coeff_sum top fun α _ => hterm continuous_const α]
    funext n
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [coeff_clm_comp (a α x₀) (integrableOn_unitCube (hu α)),
      coeff_multiPartial_of_tsupport α hvc hv, deriv, map_smul]
  have e2 : op top (fun α => coeff (periodize (ge α))) (coeff v) =
      coeff (∑ α ∈ top, fun x => ge α x (multiPartial α v x)) := by
    rw [coeff_sum top fun α hα => hterm (hged α (hmem hα)).continuous α, op]
    exact Finset.sum_congr rfl fun α hα => hprod _ (hcube _) (hged α (hmem hα)) α
  have e3 : op low (fun α => coeff (periodize (gb α))) (coeff v) =
      coeff (∑ α ∈ low, fun x => gb α x (multiPartial α v x)) := by
    rw [coeff_sum low fun α hα => hterm (hgbd α (hmem' hα)).continuous α, op]
    exact Finset.sum_congr rfl fun α hα => hprod _ (hcube _) (hgbd α (hmem' hα)) α
  have hsumint : ∀ (T : Finset (ι → ℕ)) (g : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W),
      (∀ α ∈ T, Continuous (g α)) →
      IntegrableOn (∑ α ∈ T, fun x => g α x (multiPartial α v x)) (unitCube ι) := fun T g hg => by
    refine integrableOn_unitCube ?_
    simp only [Finset.sum_fn]
    exact continuous_finsetSum T fun α hα => (hg α hα).clm_apply (hu α)
  show (fun n => ∑ α ∈ top, monomial α n • a α x₀ (coeff v n)) +
      op top (fun α => coeff (periodize (ge α))) (coeff v) +
      op low (fun α => coeff (periodize (gb α))) (coeff v) = _
  rw [e1, e2, e3, ← coeff_add (hsumint top _ fun α _ => continuous_const)
      (hsumint top _ fun α hα => (hged α (hmem hα)).continuous),
    ← coeff_add ((hsumint top _ fun α _ => continuous_const).add
      (hsumint top _ fun α hα => (hged α (hmem hα)).continuous))
      (hsumint low _ fun α hα => (hgbd α (hmem' hα)).continuous)]
  refine congrArg coeff (funext fun x => ?_)
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, htop, hlow,
    ← Finset.sum_filter_add_sum_filter_not S (fun α => degree α = m)
      (fun α => a α x (multiPartial α v x))]
  by_cases hx : x ∈ tsupport v
  · have h1 : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hvN hx))
    simp [hge, hgb, h1]
  · have h0 : ∀ α, multiPartial α v x = 0 := fun α =>
      partialList_eq_zero_of_notMem_tsupport hx _
    simp [h0]

end EllipticTorus
