/-
Functionals on a strip that annihilate the Cauchy-Riemann operator with real edges.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PlaneDensity
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Mathlib.Analysis.Complex.Hadamard

/-!
# Densities up to the edges of a strip

A functional on functions on the strip `0 ≤ re ζ ≤ 1` which is bounded in `L^p`, and which kills
`∂_s + i ∂_t` on the functions that are real on one edge and lie in a fixed real line on the other,
has a holomorphic density that is continuous up to the edges and lies there in the lines of the
adjoint problem.  Near an edge the functional is extended to functions of both sides by reflection.

## Main result

* `FloerAnalysis.GenericCurves.exists_edge_density`
-/

open Complex Filter MeasureTheory Metric Set Topology
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ComplexConjugate ContDiff ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The reflection in the line `re ζ = e`. -/
private def mirror (e : ℝ) : ℂ ≃ₜ ℂ where
  toFun ζ := (2 * e : ℝ) - conj ζ
  invFun ζ := (2 * e : ℝ) - conj ζ
  left_inv ζ := by simp only [map_sub, conj_ofReal, conj_conj, sub_sub_cancel]
  right_inv ζ := by simp only [map_sub, conj_ofReal, conj_conj, sub_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem mirror_apply (e : ℝ) (ζ : ℂ) : mirror e ζ = (2 * e : ℝ) - conj ζ := rfl

private theorem mirror_mirror (e : ℝ) (ζ : ℂ) : mirror e (mirror e ζ) = ζ := (mirror e).left_inv ζ

private theorem mirror_re (e : ℝ) (ζ : ℂ) : (mirror e ζ).re = 2 * e - ζ.re := by
  simp [mirror_apply]

private theorem mirror_eq {e : ℝ} {ζ : ℂ} (h : ζ.re = e) : mirror e ζ = ζ := by
  apply Complex.ext
  · rw [mirror_re, h]
    ring
  · simp [mirror_apply]

private theorem measurePreserving_mirror (e : ℝ) : MeasurePreserving (mirror e) volume volume :=
  (Measure.measurePreserving_sub_left volume ((2 * e : ℝ) : ℂ)).comp conjLIE.measurePreserving

variable {U : Set ℂ} {e : ℝ} {α : ℂ}

/-- The reflection of test functions. -/
private def reflect (α : ℂ) (hsym : ∀ ζ ∈ U, mirror e ζ ∈ U) :
    continuousTests ℂ U →ₗ[ℝ] continuousTests ℂ U where
  toFun f := ⟨fun ζ => α * conj ((f : ℂ → ℂ) (mirror e ζ)),
    continuous_const.mul (continuous_conj.comp (f.2.1.comp (mirror e).continuous)), by
      have h1 : HasCompactSupport fun ζ => conj ((f : ℂ → ℂ) (mirror e ζ)) :=
        (f.2.2.1.comp_homeomorph (mirror e)).comp_left (g := conj) (map_zero _)
      exact h1.mul_left, fun ζ hζ => by
      have h1 : tsupport (fun ζ => conj ((f : ℂ → ℂ) (mirror e ζ))) ⊆
          mirror e ⁻¹' tsupport (f : ℂ → ℂ) :=
        (tsupport_comp_subset (g := conj) (map_zero _) _).trans
          (tsupport_comp_subset_preimage _ (mirror e).continuous)
      have h2 := hsym _ (f.2.2.2 (h1 (tsupport_mul_subset_right hζ)))
      rwa [mirror_mirror] at h2⟩
  map_add' f g := Subtype.ext (funext fun ζ => by simp [mul_add])
  map_smul' c f := Subtype.ext (funext fun ζ => by simp [mul_left_comm])

private theorem reflect_apply (hsym : ∀ ζ ∈ U, mirror e ζ ∈ U) (f : continuousTests ℂ U) (ζ : ℂ) :
    (reflect α hsym f : ℂ → ℂ) ζ = α * conj ((f : ℂ → ℂ) (mirror e ζ)) := rfl

/-- The derivative of a reflected function. -/
private theorem fderiv_reflect {χ : ℂ → ℂ} (hχ : Differentiable ℝ χ) (e : ℝ) (α ζ v : ℂ) :
    fderiv ℝ (fun ζ => α * conj (χ (mirror e ζ))) ζ v =
      α * conj (fderiv ℝ χ (mirror e ζ) (-conj v)) := by
  have h1 : HasFDerivAt (mirror e) (-(conjCLE : ℂ →L[ℝ] ℂ)) ζ :=
    (conjCLE.hasFDerivAt (x := ζ)).const_sub _
  have h2 := ((conjCLE.hasFDerivAt.comp ζ ((hχ (mirror e ζ)).hasFDerivAt.comp ζ h1)).const_mul α)
  have h3 : HasFDerivAt (fun ζ => α * conj (χ (mirror e ζ))) _ ζ := h2
  rw [h3.fderiv]
  simp

/-- Vertical lines are null sets. -/
private theorem ae_re_ne (c : ℝ) : ∀ᵐ ζ : ℂ, ζ.re ≠ c := by
  have h1 : (volume : Measure (ℝ × ℝ)) ({c} ×ˢ univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [← volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_singleton c |>.prod .univ).nullMeasurableSet] at h1
  refine measure_mono_null (fun ζ hζ => ?_) h1
  exact ⟨by simpa using hζ, trivial⟩

variable {p : ℝ≥0} {C : ℝ} {L : continuousTests ℂ U →ₗ[ℝ] ℝ}

private theorem isClosed_strip : IsClosed (verticalClosedStrip 0 1) :=
  isClosed_Icc.preimage continuous_re

/-- A functional on the strip does not see the values outside. -/
private theorem eq_zero_of_eqOn_strip
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    {f : continuousTests ℂ U} (h : ∀ ζ ∈ verticalClosedStrip 0 1, (f : ℂ → ℂ) ζ = 0) :
    L f = 0 := by
  have h1 := hL f
  rw [eLpNorm_congr_ae (g := 0) ((ae_restrict_mem isClosed_strip.measurableSet).mono h),
    eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at h1
  exact abs_nonpos_iff.1 h1

/-- Cutoffs of the open strip. -/
private theorem exists_cutoffs : ∃ ψ : ℕ → ℂ → ℝ, (∀ n, Continuous (ψ n)) ∧ (∀ n ζ, 0 ≤ ψ n ζ) ∧
    (∀ n ζ, ψ n ζ ≤ 1) ∧ (∀ n, ∀ ζ ∉ verticalStrip 0 1, ψ n ζ = 0) ∧
      ∀ᵐ ζ ∂volume.restrict (verticalClosedStrip 0 1), Tendsto (fun n => ψ n ζ) atTop (𝓝 1) := by
  refine ⟨fun n ζ => min 1 (max 0 (n * min ζ.re (1 - ζ.re))), fun n => by fun_prop,
    fun n ζ => le_min zero_le_one (le_max_left _ _), fun n ζ => min_le_left _ _,
    fun n ζ hζ => ?_, ?_⟩
  · have h1 : min ζ.re (1 - ζ.re) ≤ 0 := by
      by_contra! h2
      exact hζ ⟨(lt_min_iff.1 h2).1, by linarith [(lt_min_iff.1 h2).2]⟩
    simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg h1)]
  · filter_upwards [ae_restrict_mem isClosed_strip.measurableSet, ae_restrict_of_ae (ae_re_ne 0),
      ae_restrict_of_ae (ae_re_ne 1)] with ζ hζ h0 h1
    have h2 : 0 < min ζ.re (1 - ζ.re) :=
      lt_min (hζ.1.lt_of_ne' h0) (sub_pos.2 (hζ.2.lt_of_ne h1))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ζ.re (1 - ζ.re))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h3 : 1 ≤ (n : ℝ) * min ζ.re (1 - ζ.re) :=
      (div_le_iff₀ h2).1 (hN.le.trans (by exact_mod_cast hn))
    exact (min_eq_left (h3.trans (le_max_right _ _))).symm

/-- A functional on the strip is continuous along cutoffs. -/
private theorem tendsto_of_cutoffs (hp : p ≠ 0)
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    {ψ : ℕ → ℂ → ℝ} (hψ0 : ∀ n ζ, 0 ≤ ψ n ζ) (hψ1 : ∀ n ζ, ψ n ζ ≤ 1)
    (hlim : ∀ᵐ ζ ∂volume.restrict (verticalClosedStrip 0 1),
      Tendsto (fun n => ψ n ζ) atTop (𝓝 1)) {f : continuousTests ℂ U} {g : ℕ → continuousTests ℂ U}
    (hg : ∀ n ζ, (g n : ℂ → ℂ) ζ = ψ n ζ • (f : ℂ → ℂ) ζ) :
    Tendsto (fun n => L (g n)) atTop (𝓝 (L f)) := by
  have h2 : Tendsto (fun n => eLpNorm ((g n - f : continuousTests ℂ U) : ℂ → ℂ) p
      (volume.restrict (verticalClosedStrip 0 1))) atTop (𝓝 0) := by
    have h3 (n ζ) : ((g n - f : continuousTests ℂ U) : ℂ → ℂ) ζ =
        (ψ n ζ - 1) • (f : ℂ → ℂ) ζ := by
      rw [sub_smul, one_smul, ← hg]
      rfl
    refine LP.tendsto_eLpNorm_zero_of_dominated (g := (f : ℂ → ℂ)) (by exact_mod_cast hp)
      ENNReal.coe_ne_top (fun n => (g n - f).2.1.aestronglyMeasurable)
      (f.2.1.memLp_of_hasCompactSupport f.2.2.1) (fun n => .of_forall fun ζ => ?_) ?_
    · rw [h3, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [hψ0 n ζ]
      · linarith [hψ1 n ζ]
    · filter_upwards [hlim] with ζ hζ
      simp only [h3]
      have h4 := (hζ.sub_const 1).smul_const ((f : ℂ → ℂ) ζ)
      rwa [sub_self, zero_smul] at h4
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).const_mul C
  rw [ENNReal.toReal_zero, mul_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
  rw [← map_sub]
  exact hL _

/-- A density on the test functions that vanish outside the open strip is one on the strip. -/
private theorem eq_of_forall_cutoff (hp : p ≠ 0)
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    {η : ℂ → ℂ} (hη : ContinuousOn η U)
    (h : ∀ f : continuousTests ℂ U, (∀ ζ ∉ verticalStrip 0 1, (f : ℂ → ℂ) ζ = 0) →
      L f = ∫ ζ, (η ζ * (f : ℂ → ℂ) ζ).re) (f : continuousTests ℂ U) :
    L f = ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hout, hlim⟩ := exists_cutoffs
  have hs (n) : tsupport (fun ζ => ψ n ζ • (f : ℂ → ℂ) ζ) ⊆ tsupport (f : ℂ → ℂ) :=
    tsupport_smul_subset_right (ψ n) _
  let g (n : ℕ) : continuousTests ℂ U := ⟨fun ζ => ψ n ζ • (f : ℂ → ℂ) ζ, (hψ n).smul f.2.1,
    f.2.2.1.of_isClosed_subset (isClosed_tsupport _) (hs n), (hs n).trans f.2.2.2⟩
  have hg (n ζ) : (g n : ℂ → ℂ) ζ = ψ n ζ • (f : ℂ → ℂ) ζ := rfl
  have h2 : Tendsto (fun n => ∫ ζ, (η ζ * (g n : ℂ → ℂ) ζ).re) atTop
      (𝓝 (∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re)) := by
    have h3 := integrableOn_mul_test isClosed_univ (hη.mono inter_subset_left) f
    rw [integrableOn_univ] at h3
    have h4 (n) : ∫ ζ, (η ζ * (g n : ℂ → ℂ) ζ).re =
        ∫ ζ in verticalClosedStrip 0 1, ψ n ζ * (η ζ * (f : ℂ → ℂ) ζ).re := by
      simp only [hg, mul_smul_comm, smul_re, smul_eq_mul]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_).symm
      rw [hout n ζ fun h => hζ ⟨h.1.le, h.2.le⟩, zero_mul]
    simp only [h4]
    refine tendsto_integral_of_dominated_convergence (fun ζ => ‖η ζ * (f : ℂ → ℂ) ζ‖) (fun n => ?_)
      h3.norm.integrableOn (fun n => .of_forall fun ζ => ?_) ?_
    · exact ((hψ n).aestronglyMeasurable.mul (reCLM.integrable_comp h3).1).restrict
    · rw [norm_mul, Real.norm_of_nonneg (hψ0 n ζ)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ1 n ζ)).trans (abs_re_le_norm _)
    · filter_upwards [hlim] with ζ hζ
      have h5 := hζ.mul_const (η ζ * (f : ℂ → ℂ) ζ).re
      rwa [one_mul] at h5
  refine tendsto_nhds_unique (tendsto_of_cutoffs hp hL hψ0 hψ1 hlim hg)
    (h2.congr fun n => (h (g n) fun ζ hζ => ?_).symm)
  rw [hg, hout n ζ hζ, zero_smul]

/-- **Densities near an edge.** -/
private theorem exists_density_of_mirror (hU : IsOpen U) (hα : ‖α‖ = 1)
    (hsym : ∀ ζ ∈ U, mirror e ζ ∈ U)
    (hside : ∀ ζ ∈ U, ζ ∈ verticalClosedStrip 0 1 → mirror e ζ ∉ verticalStrip 0 1)
    (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      (∀ ζ : ℂ, ζ.re = e → α * conj (χ ζ) = χ ζ) → ∀ f : continuousTests ℂ U,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0) :
    ∃ η : ℂ → ℂ, DifferentiableOn ℂ η U ∧
      (∀ ζ ∈ U, ζ.re = e → conj (α * η ζ) = -η ζ) ∧
      (∀ f : continuousTests ℂ U,
        L f = ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re) ∧
      ∃ l : continuousTests ℂ U →ₗ[ℝ] ℝ,
        (∀ f, |l f| ≤ 2 * C * (eLpNorm (f : ℂ → ℂ) p volume).toReal) ∧
        ∀ f, l f = ∫ ζ, (η ζ * (f : ℂ → ℂ) ζ).re := by
  have hαα : α * conj α = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hα]
    norm_num
  let l : continuousTests ℂ U →ₗ[ℝ] ℝ := L.comp (LinearMap.id - reflect α hsym)
  have hl (f) : l f = L f - L (reflect α hsym f) := by simp [l]
  have hrr (f) : reflect α hsym (reflect α hsym f) = f := Subtype.ext (funext fun ζ => by
    rw [reflect_apply, reflect_apply, mirror_mirror, map_mul, conj_conj, ← mul_assoc, hαα, one_mul])
  have hlb (f) : |l f| ≤ 2 * C * (eLpNorm (f : ℂ → ℂ) p volume).toReal := by
    have h1 (g : continuousTests ℂ U) : |L g| ≤ C * (eLpNorm (g : ℂ → ℂ) p volume).toReal :=
      (hL g).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
        (g.2.1.memLp_of_hasCompactSupport g.2.2.1).eLpNorm_ne_top
          (eLpNorm_mono_measure _ Measure.restrict_le_self)) hC)
    have h2 : eLpNorm (reflect α hsym f : ℂ → ℂ) p volume = eLpNorm (f : ℂ → ℂ) p volume := by
      rw [← eLpNorm_comp_measurePreserving f.2.1.aestronglyMeasurable (measurePreserving_mirror e)]
      refine eLpNorm_congr_norm_ae (.of_forall fun ζ => ?_)
      rw [reflect_apply, norm_mul, hα, one_mul, norm_conj]
      rfl
    have h3 := h1 (reflect α hsym f)
    rw [h2] at h3
    rw [hl]
    refine (abs_sub _ _).trans ?_
    linarith [h1 f]
  obtain ⟨η, hη, hrep⟩ := exists_holomorphic_density hU hp hlb fun χ hχ hχc hχs f hf => by
    have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
    have h1 : ContDiff ℝ ∞ fun ζ => α * conj (χ (mirror e ζ)) :=
      contDiff_const.mul (conjCLE.contDiff.comp (hχ.comp
        (contDiff_const.sub conjCLE.contDiff)))
    have h2 : HasCompactSupport fun ζ => α * conj (χ (mirror e ζ)) :=
      ((hχc.comp_homeomorph (mirror e)).comp_left (g := conj) (map_zero _)).mul_left
    have h3 : tsupport (fun ζ => α * conj (χ (mirror e ζ))) ⊆ U := fun ζ hζ => by
      have h4 := hsym _ (hχs (tsupport_comp_subset_preimage _ (mirror e).continuous
        (tsupport_comp_subset (g := conj) (map_zero _) _ (tsupport_mul_subset_right hζ))))
      rwa [mirror_mirror] at h4
    rw [hl, ← map_sub]
    refine hker (fun ζ => χ ζ + α * conj (χ (mirror e ζ))) (hχ.add h1) (hχc.add h2)
      ((tsupport_add _ _).trans (union_subset hχs h3)) (fun ζ hζ => ?_) _ fun ζ => ?_
    · rw [mirror_eq hζ, map_add, map_mul, conj_conj, mul_add, ← mul_assoc α (conj α), hαα, one_mul,
        add_comm]
    · have h4 (v : ℂ) : fderiv ℝ (fun ζ => χ ζ + α * conj (χ (mirror e ζ))) ζ v =
          fderiv ℝ χ ζ v + α * conj (fderiv ℝ χ (mirror e ζ) (-conj v)) := by
        rw [fderiv_fun_add (hd ζ) (h1.differentiable (by simp) ζ), add_apply,
          fderiv_reflect hd]
      show (f : ℂ → ℂ) ζ - α * conj ((f : ℂ → ℂ) (mirror e ζ)) = _
      rw [h4, h4, hf, hf]
      simp
      ring
  have hanti : EqOn (fun ζ => conj (α * η (mirror e ζ))) (fun ζ => -η ζ) U := by
    refine eqOn_of_integral_eq hU (continuous_conj.comp_continuousOn (continuousOn_const.mul
      (hη.continuousOn.comp (mirror e).continuous.continuousOn hsym))) hη.continuousOn.neg
      fun f => ?_
    have h1 : l (reflect α hsym f) = -l f := by rw [hl, hl, hrr, neg_sub]
    rw [hrep, hrep, ← (measurePreserving_mirror e).integral_comp (mirror e).measurableEmbedding,
      ← integral_neg] at h1
    refine Eq.trans (integral_congr_ae (.of_forall fun ζ => ?_)) (h1.trans
      (integral_congr_ae (.of_forall fun ζ => ?_)))
    · show (conj (α * η (mirror e ζ)) * (f : ℂ → ℂ) ζ).re =
        (η (mirror e ζ) * (α * conj ((f : ℂ → ℂ) (mirror e (mirror e ζ))))).re
      rw [mirror_mirror, ← conj_re, map_mul, conj_conj]
      ring_nf
    · simp
  refine ⟨η, hη, fun ζ hζ he => by simpa [mirror_eq he] using hanti hζ,
    eq_of_forall_cutoff (zero_lt_two.trans_le hp).ne' hL hη.continuousOn fun f hf => ?_, l, hlb,
    hrep⟩
  have h1 : ∀ ζ ∈ verticalClosedStrip 0 1, (reflect α hsym f : ℂ → ℂ) ζ = 0 := fun ζ hζ => by
    have h2 : (f : ℂ → ℂ) (mirror e ζ) = 0 := by
      by_cases hU : ζ ∈ U
      · exact hf _ (hside ζ hU hζ)
      · refine image_eq_zero_of_notMem_tsupport fun h => hU ?_
        rw [← mirror_mirror e ζ]
        exact hsym _ (f.2.2.2 h)
    rw [reflect_apply, h2, map_zero, mul_zero]
  rw [← hrep, hl, eq_zero_of_eqOn_strip hL h1, sub_zero]

variable {O V : Set ℂ} {L : continuousTests ℂ O →ₗ[ℝ] ℝ} {η η' : ℂ → ℂ}

/-- Two densities agree inside the strip. -/
private theorem eqOn_of_densities (hU : IsOpen U) (hV : IsOpen V) (hUO : U ⊆ O)
    (hη : ContinuousOn η U) (hη' : ContinuousOn η' V)
    (h : ∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ U →
      L f = ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re)
    (h' : ∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ V →
      L f = ∫ ζ in verticalClosedStrip 0 1, (η' ζ * (f : ℂ → ℂ) ζ).re) :
    EqOn η η' (U ∩ V ∩ verticalStrip 0 1) := by
  refine eqOn_of_integral_eq ((hU.inter hV).inter (isOpen_Ioo.preimage continuous_re))
    (hη.mono (inter_subset_left.trans inter_subset_left))
    (hη'.mono (inter_subset_left.trans inter_subset_right)) fun f => ?_
  have h1 (η : ℂ → ℂ) : ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re =
      ∫ ζ, (η ζ * (f : ℂ → ℂ) ζ).re :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hζ ⟨(f.2.2.2 h).2.1.le, (f.2.2.2 h).2.2.le⟩,
        mul_zero, zero_re]
  have h2 : tsupport (f : ℂ → ℂ) ⊆ U ∩ V := f.2.2.2.trans inter_subset_left
  let g : continuousTests ℂ O := ⟨f, f.2.1, f.2.2.1, (h2.trans inter_subset_left).trans hUO⟩
  exact (h1 η).symm.trans ((h g (h2.trans inter_subset_left)).symm.trans
    ((h' g (h2.trans inter_subset_right)).trans (h1 η')))

/-- The part of `O` near the edge `re ζ = e` that is symmetric. -/
private def edgeSet (O : Set ℂ) (e : ℝ) : Set ℂ := {ζ | ζ ∈ O ∧ mirror e ζ ∈ O ∧ |ζ.re - e| < 1}

private theorem isOpen_edgeSet (hO : IsOpen O) (e : ℝ) : IsOpen (edgeSet O e) :=
  hO.inter ((hO.preimage (mirror e).continuous).inter
    (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const))

/-- The density near an edge. -/
private theorem exists_density_near_edge (hO : IsOpen O) (he : e = 0 ∨ e = 1) (hα : ‖α‖ = 1)
    (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ edgeSet O e →
      (∀ ζ : ℂ, ζ.re = e → α * conj (χ ζ) = χ ζ) → ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0) :
    ∃ η : ℂ → ℂ, DifferentiableOn ℂ η (edgeSet O e) ∧
      (∀ ζ ∈ O, ζ.re = e → conj (α * η ζ) = -η ζ) ∧
      (∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ edgeSet O e →
        L f = ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re) ∧
      ∃ K, ∀ ζ, closedBall ζ (1 / 8) ⊆ edgeSet O e → ‖η ζ‖ ≤ K := by
  have hU := isOpen_edgeSet hO e
  have hsub : continuousTests ℂ (edgeSet O e) ≤ continuousTests ℂ O :=
    fun f hf => ⟨hf.1, hf.2.1, hf.2.2.trans fun ζ hζ => hζ.1⟩
  obtain ⟨η, hη, h1, h2, l, h3, h4⟩ := exists_density_of_mirror (U := edgeSet O e)
    (L := L.comp (Submodule.inclusion hsub)) hU hα (e := e) (fun ζ hζ => ⟨hζ.2.1, by
      rw [mirror_mirror]
      exact hζ.1, by
      rw [mirror_re, abs_sub_comm]
      convert hζ.2.2 using 2
      ring⟩) (fun ζ _ hζ h => by
      have h5 := h.1
      have h6 := h.2
      rw [mirror_re] at h5 h6
      obtain rfl | rfl := he
      · linarith [hζ.1]
      · linarith [hζ.2]) hp hC (fun f => hL _) fun χ h5 h6 h7 h8 f hf => hker χ h5 h6 h7 h8 _ hf
  obtain ⟨K, hK⟩ := exists_norm_density_le p (r := 1 / 8) (by norm_num)
  refine ⟨η, hη, fun ζ hζ he => h1 ζ ⟨hζ, by rwa [mirror_eq he], by simp [he]⟩ he,
    fun f hf => h2 ⟨f, f.2.1, f.2.2.1, hf⟩, 2 * C * K,
    hK (by positivity) h3 hη h4⟩

/-- The density inside the strip. -/
private theorem exists_density_inside (hO : IsOpen O) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ O ∩ verticalStrip 0 1 → ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0) :
    ∃ η : ℂ → ℂ, DifferentiableOn ℂ η (O ∩ verticalStrip 0 1) ∧
      (∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ O ∩ verticalStrip 0 1 →
        L f = ∫ ζ in verticalClosedStrip 0 1, (η ζ * (f : ℂ → ℂ) ζ).re) ∧
      ∃ K, ∀ ζ, closedBall ζ (1 / 8) ⊆ O ∩ verticalStrip 0 1 → ‖η ζ‖ ≤ K := by
  have hsub : continuousTests ℂ (O ∩ verticalStrip 0 1) ≤ continuousTests ℂ O :=
    fun f hf => ⟨hf.1, hf.2.1, hf.2.2.trans inter_subset_left⟩
  have h1 (f) : |L.comp (Submodule.inclusion hsub) f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p volume).toReal :=
    (hL _).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (f.2.1.memLp_of_hasCompactSupport f.2.2.1).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)) hC)
  obtain ⟨η, hη, h2⟩ := exists_holomorphic_density
    (hO.inter (isOpen_Ioo.preimage continuous_re)) hp h1
    fun χ h5 h6 h7 f hf => hker χ h5 h6 h7 _ hf
  obtain ⟨K, hK⟩ := exists_norm_density_le p (r := 1 / 8) (by norm_num)
  refine ⟨η, hη, fun f hf => (h2 ⟨f, f.2.1, f.2.2.1, hf⟩).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_).symm, C * K,
    hK hC h1 hη h2⟩
  rw [image_eq_zero_of_notMem_tsupport fun h => hζ ⟨(hf h).2.1.le, (hf h).2.2.le⟩, mul_zero,
    zero_re]

/-- Discs near an edge. -/
private theorem closedBall_subset_edgeSet {ζ : ℂ} (h : ball ζ 1 ⊆ O) (he : |ζ.re - e| < 1 / 4) :
    closedBall ζ (1 / 8) ⊆ edgeSet O e := fun z hz => by
  have h1 : dist (mirror e z) (mirror e ζ) = dist z ζ := by
    rw [mirror_apply, mirror_apply, dist_sub_left, dist_conj_conj]
  have h2 : dist (mirror e ζ) ζ = 2 * |ζ.re - e| := by
    have h3 : mirror e ζ - ζ = ((-2 * (ζ.re - e) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [sub_re, mirror_re, ofReal_re]
        ring
      · simp [mirror_apply]
    rw [dist_eq_norm, h3, norm_real, norm_mul, norm_neg, Real.norm_two, Real.norm_eq_abs]
  have h3 := mem_closedBall.1 hz
  have h4 := dist_triangle (mirror e z) (mirror e ζ) ζ
  refine ⟨h (mem_ball.2 (by linarith)), h (mem_ball.2 (by linarith)), ?_⟩
  have h5 : |z.re - ζ.re| ≤ 1 / 8 := by
    rw [← sub_re]
    exact (abs_re_le_norm _).trans (dist_eq_norm z ζ ▸ h3)
  have h6 := abs_sub_le z.re ζ.re e
  linarith

/-- Densities which are given on some open sets. -/
private theorem glue_densities {ι : Type*} {V : ι → Set ℂ} {η : ι → ℂ → ℂ} {w : ℂ → ℂ}
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hV : ∀ i, IsOpen (V i)) (hη : ∀ i, ContinuousOn (η i) (V i))
    (hw : ∀ i, EqOn w (η i) (V i ∩ verticalClosedStrip 0 1))
    (hd : ∀ i, ∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ V i →
      L f = ∫ ζ in verticalClosedStrip 0 1, (η i ζ * (f : ℂ → ℂ) ζ).re)
    (hcover : ∀ ζ ∈ O ∩ verticalClosedStrip 0 1, ∃ i, ζ ∈ V i) :
    ContinuousOn w (O ∩ verticalClosedStrip 0 1) ∧ ∀ f : continuousTests ℂ O,
      L f = ∫ ζ in verticalClosedStrip 0 1, (w ζ * (f : ℂ → ℂ) ζ).re := by
  have h1 : ContinuousOn w (O ∩ verticalClosedStrip 0 1) := fun ζ hζ => by
    obtain ⟨i, hi⟩ := hcover ζ hζ
    refine (((hη i).continuousAt ((hV i).mem_nhds hi)).continuousWithinAt).congr_of_eventuallyEq ?_
      (hw i ⟨hi, hζ.2⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hV i).mem_nhds hi)] with
      z hz hzi using hw i ⟨hzi, hz.2⟩
  obtain ⟨m, hm⟩ := exists_linearMap_density isClosed_strip h1
  refine ⟨h1, fun f => ?_⟩
  rw [← hm, ← sub_eq_zero, ← LinearMap.sub_apply]
  refine LinearMap.congr_fun (eq_zero_of_forall_vanishesNear (l := L - m) fun ζ hζ => ?_) f
  by_cases hS : ζ ∈ verticalClosedStrip 0 1
  · obtain ⟨i, hi⟩ := hcover ζ ⟨hζ, hS⟩
    obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.mem_iff.1 ((hV i).mem_nhds hi)
    refine ⟨δ, hδ, fun f hf => ?_⟩
    rw [LinearMap.sub_apply, hm, hd i f (hf.trans h2), sub_eq_zero]
    refine setIntegral_congr_fun isClosed_strip.measurableSet fun z hz => ?_
    by_cases hzf : z ∈ tsupport (f : ℂ → ℂ)
    · simp only [hw i ⟨h2 (hf hzf), hz⟩]
    · simp only [image_eq_zero_of_notMem_tsupport hzf, mul_zero]
  · obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.mem_iff.1 (isClosed_strip.isOpen_compl.mem_nhds hS)
    refine ⟨δ, hδ, fun f hf => ?_⟩
    have h3 : ∀ z ∈ verticalClosedStrip 0 1, (f : ℂ → ℂ) z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => h2 (hf h) hz
    rw [LinearMap.sub_apply, hm, eq_zero_of_eqOn_strip hL h3,
      setIntegral_congr_fun (g := fun _ => 0) isClosed_strip.measurableSet fun z hz => by
        simp only [h3 z hz, mul_zero, zero_re]]
    simp

/-- **A functional that kills the Cauchy-Riemann operator with real edges** has a holomorphic
density which is continuous up to the edges. -/
theorem exists_edge_density {O : Set ℂ} (hO : IsOpen O) {p : ℝ≥0} (hp : 2 ≤ p) {θ C : ℝ}
    {L : continuousTests ℂ O →ₗ[ℝ] ℝ}
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ t : ℝ, (χ (1 + t * I)).im = 0) → (∀ t : ℝ, (χ (t * I) * exp (-(θ * I))).im = 0) →
      ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0) :
    ∃ w : ℂ → ℂ, ContinuousOn w (O ∩ verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ w (O ∩ verticalStrip 0 1) ∧
      (∀ t : ℝ, 1 + t * I ∈ O → (w (1 + t * I)).re = 0) ∧
      (∀ t : ℝ, t * I ∈ O → (w (t * I) * exp (θ * I)).re = 0) ∧
      (∃ K, ∀ ζ ∈ verticalClosedStrip 0 1, ball ζ 1 ⊆ O → ‖w ζ‖ ≤ K) ∧
      ∀ f : continuousTests ℂ O,
        L f = ∫ ζ in verticalClosedStrip 0 1, (w ζ * (f : ℂ → ℂ) ζ).re := by
  have hL' (f) : |L f| ≤ |C| *
      (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal :=
    (hL f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ENNReal.toReal_nonneg)
  have hz {χ : ℂ → ℂ} {e : ℝ} (hχ : tsupport χ ⊆ edgeSet O e) {ζ : ℂ} (hζ : |ζ.re - e| = 1) :
      χ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => (hζ ▸ (hχ h).2.2).false
  obtain ⟨w₁, hw₁, hd₁, K₁, hK₁⟩ := exists_density_inside hO hp (abs_nonneg C) hL'
    fun χ h5 h6 h7 f hf => hker χ h5 h6 (h7.trans inter_subset_left)
      (fun t => by
        rw [image_eq_zero_of_notMem_tsupport (f := χ) (x := 1 + t * I) fun h => by
          simpa using (h7 h).2.2, zero_im])
      (fun t => by
        rw [image_eq_zero_of_notMem_tsupport (f := χ) (x := t * I) fun h => by
          simpa using (h7 h).2.1, zero_mul, zero_im]) f hf
  obtain ⟨w₂, hw₂, he₂, hd₂, K₂, hK₂⟩ := exists_density_near_edge (e := 1) (α := 1) hO (.inr rfl)
    norm_one hp (abs_nonneg C) hL' fun χ h5 h6 h7 h8 f hf => hker χ h5 h6
      (h7.trans fun ζ hζ => hζ.1) (fun t => by
        rw [← conj_eq_iff_im]
        simpa using h8 (1 + t * I) (by simp))
      (fun t => by rw [hz h7 (by simp), zero_mul, zero_im]) f hf
  obtain ⟨w₀, hw₀, he₀, hd₀, K₀, hK₀⟩ := exists_density_near_edge (e := 0)
    (α := exp (θ * I) * exp (θ * I)) hO (.inl rfl) (by simp [norm_exp_ofReal_mul_I]) hp
    (abs_nonneg C) hL' fun χ h5 h6 h7 h8 f hf => hker χ h5 h6
      (h7.trans fun ζ hζ => hζ.1) (fun t => by rw [hz h7 (by simp), zero_im])
      (fun t => by
        have h9 := h8 (t * I) (by simp)
        have h10 : conj (exp (-(θ * I))) = exp (θ * I) := by
          rw [← exp_conj, map_neg, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg]
        rw [← conj_eq_iff_im, map_mul, h10]
        nth_rw 2 [← h9]
        rw [exp_neg]
        field_simp [exp_ne_zero (θ * I)]) f hf
  have hmem {ζ : ℂ} {e : ℝ} (hζ : ζ ∈ O) (he : ζ.re = e) : ζ ∈ edgeSet O e :=
    ⟨hζ, by rwa [mirror_eq he], by simp [he]⟩
  let w (ζ : ℂ) : ℂ := if ζ.re = 1 then w₂ ζ else if ζ.re = 0 then w₀ ζ else w₁ ζ
  have hi : EqOn w w₁ (O ∩ verticalStrip 0 1 ∩ verticalClosedStrip 0 1) := fun ζ hζ => by
    simp only [w, if_neg hζ.1.2.1.ne', if_neg hζ.1.2.2.ne]
  have h1 : EqOn w w₂ (edgeSet O 1 ∩ verticalClosedStrip 0 1) := fun ζ hζ => by
    by_cases h : ζ.re = 1
    · simp only [w, if_pos h]
    · have h2 : ζ ∈ verticalStrip 0 1 :=
        ⟨by linarith [(abs_lt.1 hζ.1.2.2).1], hζ.2.2.lt_of_ne h⟩
      exact (hi ⟨⟨hζ.1.1, h2⟩, hζ.2⟩).trans (eqOn_of_densities
        (hO.inter (isOpen_Ioo.preimage continuous_re)) (isOpen_edgeSet hO 1) inter_subset_left
        hw₁.continuousOn hw₂.continuousOn hd₁ hd₂ ⟨⟨⟨hζ.1.1, h2⟩, hζ.1⟩, h2⟩)
  have h0 : EqOn w w₀ (edgeSet O 0 ∩ verticalClosedStrip 0 1) := fun ζ hζ => by
    by_cases h : ζ.re = 0
    · simp only [w, if_pos h, if_neg (h.trans_ne zero_ne_one)]
    · have h2 : ζ ∈ verticalStrip 0 1 :=
        ⟨hζ.2.1.lt_of_ne' h, by linarith [(abs_lt.1 hζ.1.2.2).2]⟩
      exact (hi ⟨⟨hζ.1.1, h2⟩, hζ.2⟩).trans (eqOn_of_densities
        (hO.inter (isOpen_Ioo.preimage continuous_re)) (isOpen_edgeSet hO 0) inter_subset_left
        hw₁.continuousOn hw₀.continuousOn hd₁ hd₀ ⟨⟨⟨hζ.1.1, h2⟩, hζ.1⟩, h2⟩)
  obtain ⟨hwc, hwd⟩ := glue_densities (L := L) (w := w)
    (V := fun i : Fin 3 => ![O ∩ verticalStrip 0 1, edgeSet O 1, edgeSet O 0] i)
    (η := fun i => ![w₁, w₂, w₀] i) hL
    (by
      intro i
      fin_cases i
      exacts [hO.inter (isOpen_Ioo.preimage continuous_re), isOpen_edgeSet hO 1,
        isOpen_edgeSet hO 0])
    (by
      intro i
      fin_cases i
      exacts [hw₁.continuousOn, hw₂.continuousOn, hw₀.continuousOn])
    (by
      intro i
      fin_cases i
      exacts [hi, h1, h0])
    (by
      intro i
      fin_cases i
      exacts [hd₁, hd₂, hd₀])
    (by
      intro ζ hζ
      by_cases h : ζ.re = 1
      · exact ⟨1, hmem hζ.1 h⟩
      by_cases h' : ζ.re = 0
      · exact ⟨2, hmem hζ.1 h'⟩
      · exact ⟨0, hζ.1, hζ.2.1.lt_of_ne' h', hζ.2.2.lt_of_ne h⟩)
  refine ⟨w, hwc, hw₁.congr fun ζ hζ => hi ⟨hζ, hζ.2.1.le, hζ.2.2.le⟩, fun t ht => ?_,
    fun t ht => ?_, ⟨max K₁ (max K₂ K₀), fun ζ hζ hb => ?_⟩, hwd⟩
  · have h2 := he₂ _ ht (by simp)
    rw [h1 ⟨hmem ht (by simp), by simp [verticalClosedStrip]⟩]
    have h3 := congrArg re h2
    simp only [one_mul, conj_re, neg_re] at h3
    linarith
  · have h2 := he₀ _ ht (by simp)
    rw [h0 ⟨hmem ht (by simp), by simp [verticalClosedStrip]⟩]
    have h3 : conj (w₀ (t * I) * exp (θ * I)) = -(w₀ (t * I) * exp (θ * I)) := by
      rw [← neg_mul, ← h2, map_mul, map_mul, map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I,
        mul_neg, exp_neg]
      field_simp [exp_ne_zero (θ * I)]
    have h4 := congrArg re h3
    rw [conj_re, neg_re] at h4
    linarith
  · rcases lt_or_ge (|ζ.re - 1|) (1 / 4) with h2 | h2
    · have h3 := closedBall_subset_edgeSet hb h2
      rw [h1 ⟨h3 (mem_closedBall_self (by norm_num)), hζ⟩]
      exact (hK₂ ζ h3).trans ((le_max_left _ _).trans (le_max_right _ _))
    rcases lt_or_ge (|ζ.re - 0|) (1 / 4) with h4 | h4
    · have h3 := closedBall_subset_edgeSet hb h4
      rw [h0 ⟨h3 (mem_closedBall_self (by norm_num)), hζ⟩]
      exact (hK₀ ζ h3).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [abs_of_nonpos (sub_nonpos.2 hζ.2)] at h2
    rw [sub_zero, abs_of_nonneg hζ.1] at h4
    have h3 : closedBall ζ (1 / 8) ⊆ O ∩ verticalStrip 0 1 := fun z hz => by
      have h5 : |z.re - ζ.re| ≤ 1 / 8 := by
        rw [← sub_re]
        exact (abs_re_le_norm _).trans (dist_eq_norm z ζ ▸ mem_closedBall.1 hz)
      exact ⟨hb (closedBall_subset_ball (by norm_num) hz), by linarith [(abs_le.1 h5).1],
        by linarith [(abs_le.1 h5).2]⟩
    rw [hi ⟨h3 (mem_closedBall_self (by norm_num)), hζ⟩]
    exact (hK₁ ζ h3).trans (le_max_left _ _)

end FloerAnalysis.GenericCurves
