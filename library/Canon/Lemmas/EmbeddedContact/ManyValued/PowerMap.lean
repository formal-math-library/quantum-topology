/-
Areas and null sets under a power of the variable.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Areas under a power of the variable

The map `x ↦ x ^ n` takes each value at most `n` times, so integrals over the plane grow at most by
the factor `n` under it, and inverse images of null sets are null sets.

## Main results

* `EmbeddedContact.lintegral_comp_pow_le`: the bound of integrals.
* `EmbeddedContact.quasiMeasurePreserving_pow`: null sets.
* `EmbeddedContact.exists_smooth_root`: smooth inverses off the origin.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

variable {n : ℕ}

/-- A sector of the angle `2 π / n`. -/
private def sector (n : ℕ) (j : Fin n) : Set ℂ :=
  {x | x ≠ 0 ∧ 2 * Real.pi * j < n * (arg x + Real.pi) ∧
    n * (arg x + Real.pi) ≤ 2 * Real.pi * (j + 1)}

/-- The power is injective on a sector. -/
private theorem injOn_pow_sector (hn : n ≠ 0) (j : Fin n) :
    InjOn (fun x => x ^ n) (sector n j) := by
  rintro x ⟨hx, hx1, hx2⟩ y ⟨hy, hy1, hy2⟩ h
  have hnorm : ‖x‖ = ‖y‖ := by
    have h1 := congrArg norm h
    simp only [norm_pow] at h1
    exact (pow_left_inj₀ (norm_nonneg x) (norm_nonneg y) hn).1 h1
  have hpow : ∀ z : ℂ, z ^ n = (‖z‖ : ℂ) ^ n * exp (((n * arg z : ℝ) : ℂ) * I) := fun z => by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← exp_nat_mul]
    push_cast
    ring_nf
  have h1 : exp (((n * arg x : ℝ) : ℂ) * I) = exp (((n * arg y : ℝ) : ℂ) * I) := by
    refine mul_left_cancel₀ (pow_ne_zero n (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))) ?_
    rw [← hpow, hnorm, ← hpow]
    exact h
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hk' : (n * arg x : ℝ) = n * arg y + k * (2 * Real.pi) := by
    have h2 : ((n * arg x : ℝ) : ℂ) * I = ((n * arg y + k * (2 * Real.pi) : ℝ) : ℂ) * I := by
      rw [hk]
      push_cast
      ring
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero h2)
  have hk0 : k = 0 := by
    have h3 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos]
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  have harg : arg x = arg y := by
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk'
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) hk'
  exact ext_norm_arg hnorm harg

/-- The sectors cover the plane without the origin. -/
private theorem exists_mem_sector (hn : n ≠ 0) {x : ℂ} (hx : x ≠ 0) : ∃ j, x ∈ sector n j := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : 0 < arg x + Real.pi := by linarith [neg_pi_lt_arg x]
  set t : ℝ := n * (arg x + Real.pi) / (2 * Real.pi)
  have ht : 0 < t := by positivity
  have h2 : t * (2 * Real.pi) = n * (arg x + Real.pi) := div_mul_cancel₀ _ (by positivity)
  have htn : t ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [arg_le_pi x]) hn'.le
  have hc := Nat.ceil_pos.2 ht
  have hj : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = ⌈t⌉₊ - 1 := by
    rw [Nat.cast_sub hc, Nat.cast_one]
  refine ⟨⟨⌈t⌉₊ - 1, ?_⟩, hx, ?_, ?_⟩
  · have := Nat.ceil_le.2 htn
    omega
  · simp only [hj, ← h2]
    nlinarith [Nat.ceil_lt_add_one ht.le, Real.pi_pos]
  · simp only [hj, ← h2]
    nlinarith [Nat.le_ceil t, Real.pi_pos]

/-- Sectors are measurable. -/
private theorem measurableSet_sector (j : Fin n) : MeasurableSet (sector n j) := by
  have h : Measurable fun x : ℂ => (n : ℝ) * (arg x + Real.pi) :=
    (measurable_arg.add_const _).const_mul _
  exact (measurableSet_singleton 0).compl.inter
    ((measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const))

/-- **Integrals under a power of the variable.** -/
theorem lintegral_comp_pow_le (hn : n ≠ 0) (G : ℂ → ℝ≥0∞) {B C : Set ℂ} (hB : MeasurableSet B)
    (hBC : ∀ x ∈ B, x ^ n ∈ C) :
    ∫⁻ x in B, ENNReal.ofReal (‖n * x ^ (n - 1)‖ ^ 2) * G (x ^ n) ≤ n * ∫⁻ w in C, G w := by
  have h1 : ∀ j, ∫⁻ x in B ∩ sector n j, ENNReal.ofReal (‖n * x ^ (n - 1)‖ ^ 2) * G (x ^ n) ≤
      ∫⁻ w in C, G w := fun j => by
    have hdet : ∀ x : ℂ, |(fderiv ℝ (fun x : ℂ => x ^ n) x).det| = ‖n * x ^ (n - 1)‖ ^ 2 :=
      fun x => by
        obtain ⟨e1, e2⟩ := StableMappingClass.Moduli.wirtinger_of_differentiableAt
          (hasDerivAt_pow n x).differentiableAt
        rw [StableMappingClass.Moduli.det_fderiv, e1, e2, normSq_zero, sub_zero,
          (hasDerivAt_pow n x).deriv, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hB.inter (measurableSet_sector j)) (f := fun x : ℂ => x ^ n) (f' := fderiv ℝ fun x => x ^ n)
      (fun x _ => DifferentiableAt.hasFDerivAt (by fun_prop) |>.hasFDerivWithinAt)
      ((injOn_pow_sector hn j).mono inter_subset_right) G
    simp only [hdet] at h2
    rw [← h2]
    exact lintegral_mono_set (image_subset_iff.2 fun x hx => hBC x hx.1)
  have h2 : (B : Set ℂ) ⊆ ({0} ∪ ⋃ j, B ∩ sector n j : Set ℂ) := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · exact .inl rfl
    · obtain ⟨j, hj⟩ := exists_mem_sector hn h0
      exact .inr (mem_iUnion.2 ⟨j, hx, hj⟩)
  calc _ ≤ ∫⁻ x in ({0} ∪ ⋃ j, B ∩ sector n j : Set ℂ),
          ENNReal.ofReal (‖n * x ^ (n - 1)‖ ^ 2) * G (x ^ n) := lintegral_mono_set h2
    _ ≤ 0 + ∑ _j : Fin n, ∫⁻ w in C, G w := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ((lintegral_iUnion_le _ _).trans ?_))
        · simp
        · rw [tsum_fintype]
          exact Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by simp

/-- Inverse images of null sets are null sets. -/
theorem quasiMeasurePreserving_pow (hn : n ≠ 0) :
    Measure.QuasiMeasurePreserving (fun x : ℂ => x ^ n) := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (by fun_prop) hN]
  have h1 := lintegral_comp_pow_le hn (N.indicator 1) (C := univ) MeasurableSet.univ
    fun _ _ => mem_univ _
  rw [setLIntegral_univ, setLIntegral_univ, lintegral_indicator_one hN, h0, mul_zero,
    nonpos_iff_eq_zero, lintegral_eq_zero_iff ?_] at h1
  · refine measure_mono_null (t := {x | ¬ENNReal.ofReal (‖n * x ^ (n - 1)‖ ^ 2) *
      N.indicator 1 (x ^ n) = 0} ∪ {0}) (fun x hx => ?_)
        (measure_union_null (ae_iff.1 h1) (by simp))
    rcases eq_or_ne x 0 with rfl | h2
    · exact .inr rfl
    · refine .inl (mul_ne_zero ?_ ?_)
      · have : 0 < ‖n * x ^ (n - 1)‖ := norm_pos_iff.2
          (mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h2))
        exact (ENNReal.ofReal_pos.2 (pow_pos this 2)).ne'
      · rw [indicator_of_mem (mem_preimage.1 hx)]
        exact one_ne_zero
  · exact Measurable.mul (by fun_prop) ((measurable_one.indicator hN).comp (by fun_prop))

/-- Near a point other than the origin the power has an inverse that extends to a smooth map. -/
theorem exists_smooth_root (hn : n ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) {U V : Set ℂ} (hU : U ∈ 𝓝 x₀)
    (hV : V ∈ 𝓝 (x₀ ^ n)) : ∃ (ρ : ℝ) (F : ℂ → ℂ) (W : Set ℂ), 0 < ρ ∧ ContDiff ℝ ∞ F ∧ IsOpen W ∧
      x₀ ∈ W ∧ W ⊆ U ∧ ball (x₀ ^ n) ρ ⊆ V ∧
      (∀ x ∈ W, x ≠ 0 ∧ x ^ n ∈ ball (x₀ ^ n) ρ ∧ F (x ^ n) = x) ∧
      ∀ w ∈ ball (x₀ ^ n) ρ, F w ∈ W ∧ F w ^ n = w := by
  have hd : ∀ x : ℂ, x ≠ 0 → (n : ℂ) * x ^ (n - 1) ≠ 0 := fun x hx =>
    mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ hx)
  set e := ((hasStrictDerivAt_pow n x₀).hasStrictFDerivAt_equiv (hd x₀ hx₀)).toOpenPartialHomeomorph
    (fun x : ℂ => x ^ n)
  have he : x₀ ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hec : ∀ x, e x = x ^ n := fun x => rfl
  set U' := e.source ∩ (interior U ∩ {0}ᶜ)
  have hU' : IsOpen U' := e.open_source.inter (isOpen_interior.inter isOpen_compl_singleton)
  have hxU' : x₀ ∈ U' := ⟨he, mem_interior_iff_mem_nhds.2 hU, hx₀⟩
  have hT : e '' U' ∈ 𝓝 (x₀ ^ n) :=
    (e.isOpen_image_of_subset_source hU' inter_subset_left).mem_nhds (mem_image_of_mem e hxU')
  obtain ⟨δ, hδ, hδT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hT hV)
  set θ : ContDiffBump (x₀ ^ n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hθ1 : ∀ w ∈ ball (x₀ ^ n) (δ / 2), θ w = 1 := fun w hw =>
    θ.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hball : ball (x₀ ^ n) (δ / 2) ⊆ closedBall (x₀ ^ n) δ :=
    (ball_subset_ball (half_le_self hδ.le)).trans ball_subset_closedBall
  refine ⟨δ / 2, fun w => θ w * e.symm w, U' ∩ (fun x => x ^ n) ⁻¹' ball (x₀ ^ n) (δ / 2),
    half_pos hδ, contDiff_iff_contDiffAt.2 fun w => ?_,
    hU'.inter (isOpen_ball.preimage (by fun_prop)), ⟨hxU', mem_ball_self (half_pos hδ)⟩,
    fun x hx => interior_subset hx.1.2.1,
    hball.trans (hδT.trans inter_subset_right), fun x hx => ⟨hx.1.2.2, hx.2, ?_⟩, fun w hw => ?_⟩
  · by_cases hw : w ∈ closedBall (x₀ ^ n) δ
    · obtain ⟨⟨x, hx, rfl⟩, -⟩ := hδT hw
      refine (ofRealCLM.contDiff.comp θ.contDiff).contDiffAt.mul (ContDiffAt.restrict_scalars ℝ
        (e.contDiffAt_symm_deriv (hd x hx.2.2) (e.map_source hx.1) ?_ ?_))
      · rw [e.left_inv hx.1]
        exact hasDerivAt_pow n x
      · exact contDiff_id.pow n |>.contDiffAt
    · rw [← show θ.rOut = δ from rfl, ← θ.tsupport_eq] at hw
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with z hz
      rw [hz, Pi.zero_apply, ofReal_zero, zero_mul]
  · simp only [hθ1 _ hx.2, ofReal_one, one_mul]
    exact e.left_inv hx.1.1
  · obtain ⟨⟨x, hx, rfl⟩, -⟩ := hδT (hball hw)
    simp only [hθ1 _ hw, ofReal_one, one_mul, e.left_inv hx.1]
    exact ⟨⟨hx, hw⟩, rfl⟩

end EmbeddedContact
