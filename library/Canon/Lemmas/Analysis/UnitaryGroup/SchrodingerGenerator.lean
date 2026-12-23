/-
Derivatives of the phase and translation groups on L²(ℝ^I).
-/
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Derivatives of phases and translations

The group `t ↦ exp (i t φ)` of phases and the group of translations along a vector are
differentiable at the images of Schwartz functions, with derivatives `i φ f` and `∂_v f`.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology SchwartzMap

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- A family in L² with a quadratic pointwise bound on its first order error is differentiable. -/
theorem hasDerivAt_zero_of_ae_bound {F : ℝ → L2 I} {a : L2 I} {K : (I → ℝ) → ℝ}
    (hK : MemLp K 2 (volume : Measure (I → ℝ)))
    (h : ∀ t : ℝ, |t| ≤ 1 → ∀ᵐ x ∂(volume : Measure (I → ℝ)),
      ‖F t x - F 0 x - (t : ℂ) * a x‖ ≤ t ^ 2 * K x) :
    HasDerivAt F a 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add]
  have hbound : ∀ t : ℝ, |t| ≤ 1 → ‖F t - F 0 - t • a‖ ≤ t ^ 2 * ‖hK.toLp K‖ := by
    intro t ht
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h t ht, hK.coeFn_toLp, Lp.coeFn_sub (F t - F 0) (t • a),
      Lp.coeFn_sub (F t) (F 0), Lp.coeFn_smul t a] with x h1 h2 h3 h4 h5
    rw [h3, Pi.sub_apply, h4, Pi.sub_apply, h5, Pi.smul_apply, Complex.real_smul, h2,
      Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t))
  refine Asymptotics.IsBigO.trans_isLittleO
    (Asymptotics.IsBigO.of_bound ‖hK.toLp K‖ ?_)
    (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  simpa [mul_comm] using hbound t ht

/-- The first order error of `θ ↦ exp (i θ)` is at most quadratic. -/
theorem norm_exp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp
  rcases le_or_gt |θ| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (hn ▸ h)).trans ?_
    rw [hn, sq_abs]
    nlinarith [sq_nonneg θ]
  · refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, norm_one, hn]
    nlinarith [sq_abs θ]

/-- The group of phases `t ↦ exp (i t φ)` has derivative `i φ f` at a vector `f` for which `φ f`
and `φ² f` are square integrable. -/
theorem hasDerivAt_phase {φ : C(I → ℝ, ℝ)} {f a b : L2 I}
    (ha : (a : (I → ℝ) → ℂ) =ᵐ[volume] fun x => Complex.I * (φ x : ℂ) * f x)
    (hb : (b : (I → ℝ) → ℂ) =ᵐ[volume] fun x => (φ x : ℂ) ^ 2 * f x) :
    HasDerivAt (fun t : ℝ => phase ⟨fun x => t * φ x, by fun_prop⟩ f) a 0 := by
  refine hasDerivAt_zero_of_ae_bound ((Lp.memLp b).norm.const_mul 3) fun t _ => ?_
  filter_upwards [coeFn_phase ⟨fun x => t * φ x, by fun_prop⟩ f,
    coeFn_phase ⟨fun x => (0 : ℝ) * φ x, by fun_prop⟩ f, ha, hb] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [ContinuousMap.coe_mk, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show Complex.exp (((t * φ x : ℝ) : ℂ) * Complex.I) * f x - f x -
      (t : ℂ) * (Complex.I * (φ x : ℂ) * f x) =
      (Complex.exp (((t * φ x : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * φ x : ℝ) : ℂ) * Complex.I) * f x by push_cast; ring, norm_mul]
  calc _ ≤ 3 * (t * φ x) ^ 2 * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_mul_I_sub_one_sub_le _) (norm_nonneg _)
    _ = t ^ 2 * (3 * ((φ x) ^ 2 * ‖f x‖)) := by ring

/-- Translations along `v` have derivative `∂_v f` at the image of a Schwartz function `f`. -/
theorem hasDerivAt_translation (f : 𝓢(I → ℝ, ℂ)) (v : I → ℝ) :
    HasDerivAt (fun t : ℝ => translation (t • v) (f.toLp 2 volume))
      ((LineDeriv.lineDerivOp v f).toLp 2 volume) 0 := by
  set g := LineDeriv.lineDerivOp v f
  set h := LineDeriv.lineDerivOp v g
  set N : ℕ := Fintype.card I + 1
  obtain ⟨C, hC, hdec⟩ : ∃ C, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ N * ‖h x‖ ≤ C :=
    ⟨_, mul_nonneg (pow_nonneg zero_le_two _) (apply_nonneg _ _), fun x => by
      simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
        (k := N) (n := 0) le_rfl le_rfl h x⟩
  set K : (I → ℝ) → ℝ := fun x => C * (1 + ‖v‖) ^ N * ((1 + ‖x‖) ^ N)⁻¹
  have hKc : Continuous K := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => ?_)
    positivity
  have hK : MemLp K 2 (volume : Measure (I → ℝ)) := by
    rw [memLp_two_iff_integrable_sq hKc.aestronglyMeasurable]
    refine ((integrable_one_add_norm (E := I → ℝ) (r := ((2 * N : ℕ) : ℝ))
      (by simp [N]; linarith [(Fintype.card I).cast_nonneg (α := ℝ)])).const_mul
      ((C * (1 + ‖v‖) ^ N) ^ 2)).congr (.of_forall fun x => ?_)
    simp only [K, mul_pow]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    ring_nf
  have hline : ∀ (u : 𝓢(I → ℝ, ℂ)) (x : I → ℝ) (s : ℝ),
      HasDerivAt (fun s : ℝ => u (x + s • v)) (LineDeriv.lineDerivOp v u (x + s • v)) s := by
    intro u x s
    have := (u.hasFDerivAt (x + s • v)).comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const v).const_add x)
    simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
  refine hasDerivAt_zero_of_ae_bound hK fun t ht => ?_
  filter_upwards [coeFn_translation (t • v) (f.toLp 2 volume),
    coeFn_translation ((0 : ℝ) • v) (f.toLp 2 volume),
    (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2 volume), f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume]
    with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, h5, zero_smul, add_zero, h4]
  have hhbound : ∀ s : ℝ, |s| ≤ 1 → ‖h (x + s • v)‖ ≤ K x := by
    intro s hs
    have h1x : 1 + ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖x + s • v‖) := by
      have hsv : ‖s • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg v) hs
      have := norm_sub_le (x + s • v) (s • v)
      rw [add_sub_cancel_right] at this
      nlinarith [norm_nonneg v, norm_nonneg (x + s • v)]
    simp only [K]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖h (x + s • v)‖ * (1 + ‖x‖) ^ N
        ≤ ‖h (x + s • v)‖ * ((1 + ‖v‖) * (1 + ‖x + s • v‖)) ^ N := by gcongr
      _ = (1 + ‖v‖) ^ N * ((1 + ‖x + s • v‖) ^ N * ‖h (x + s • v)‖) := by rw [mul_pow]; ring
      _ ≤ (1 + ‖v‖) ^ N * C := by gcongr; exact hdec _
      _ = C * (1 + ‖v‖) ^ N := mul_comm _ _
  have hg : ∀ s : ℝ, |s| ≤ |t| → ‖g (x + s • v) - g x‖ ≤ K x * |t| := by
    intro s hs
    have := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => g (x + s • v)) (C := K x) (x := 0) (y := s)
      (fun u _ => (hline g x u).hasDerivWithinAt)
      (fun u hu => hhbound u ((abs_le.2 hu).trans ht))
      ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩ (abs_le.1 hs)
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs
      (le_trans (norm_nonneg _) (hhbound 0 (by simp))))
  have := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (x + s • v) - (s : ℂ) * g x) (f' := fun s => g (x + s • v) - g x)
    (C := K x * |t|) (x := 0) (y := t)
    (fun u _ => ((hline f x u).sub (by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const (g x)))).hasDerivWithinAt)
    (fun u hu => hg u (abs_le.2 hu))
    ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
  simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
  rw [sub_right_comm]
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, sq_abs, mul_comm]

end Schrodinger
