/-
The differential of a cutoff near its zero set, and substitutions by contractions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cutoffs of a sum of squares at small scales

The differential of `θ ((∑ x_i ^ 2) / ε ^ 2)` on a vector along which the `x_i` move at velocities
`y_i` is bounded by `‖y‖ / ε` and converges when `x / ε` and `y / ε` do.  Along a ray the limit has
integral one.

* `BVBFV.cutoffSlope`: the derivative of the cutoff at scale one.
* `BVBFV.exists_cutoffDifferential_bound`, `BVBFV.tendsto_cutoffDifferential`: bound and limit.
* `BVBFV.integral_cutoffSlope_radial`: the integral along a ray.
* `BVBFV.exists_fderivWithin_lipschitz`: derivatives of `C²` maps on compact convex sets.
* `BVBFV.setIntegral_scaling`: the substitution of a linear map of positive determinant.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The derivative of the cutoff at scale one. -/
def cutoffSlope (a : ℝ) : ℝ :=
  deriv Real.smoothTransition (a - 1)

theorem continuous_cutoffSlope : Continuous cutoffSlope :=
  ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    (continuous_id.sub continuous_const)

theorem hasDerivAt_faceCutoff (ε a : ℝ) :
    HasDerivAt (faceCutoff ε) (cutoffSlope (a / ε ^ 2) / ε ^ 2) a := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (a / ε ^ 2 - 1)).hasDerivAt.comp a (((hasDerivAt_id a).div_const (ε ^ 2)).sub_const 1)
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl)
  simp [cutoffSlope, div_eq_mul_inv]

theorem deriv_faceCutoff (ε a : ℝ) :
    deriv (faceCutoff ε) a = cutoffSlope (a / ε ^ 2) / ε ^ 2 :=
  (hasDerivAt_faceCutoff ε a).deriv

theorem cutoffSlope_eq_zero {a : ℝ} (h : 2 < a) : cutoffSlope a = 0 := by
  refine Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ)) ?_ |>.trans (deriv_const _ _)
  filter_upwards [eventually_gt_nhds (show (1 : ℝ) < a - 1 by linarith)] with b hb
  exact Real.smoothTransition.one_of_one_le hb.le

theorem cutoffSlope_nonneg (a : ℝ) : 0 ≤ cutoffSlope a :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- The derivative of the cutoff is bounded. -/
theorem exists_cutoffSlope_le : ∃ C, ∀ a, cutoffSlope a ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_cutoffSlope.continuousOn
  refine ⟨max C 0, fun a => ?_⟩
  by_cases h2 : 2 < a
  · rw [cutoffSlope_eq_zero h2]; exact le_max_right _ _
  · by_cases h0 : 0 ≤ a
    · exact (le_abs_self _).trans ((hC a ⟨h0, not_lt.1 h2⟩).trans (le_max_left _ _))
    · refine le_of_eq_of_le ?_ (le_max_right C 0)
      refine Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _)
      filter_upwards [eventually_lt_nhds (show a - 1 < (0 : ℝ) by linarith [not_le.1 h0])] with b hb
      exact Real.smoothTransition.zero_of_nonpos hb.le

variable {r : ℕ}

/-- **The bound** of the differential of the cutoff of a sum of squares. -/
theorem exists_cutoffDifferential_bound (r : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ x y : Fin r → ℝ,
      |deriv (faceCutoff ε) (∑ i, x i ^ 2) * ∑ i, 2 * x i * y i| ≤ C / ε * ‖y‖ := by
  obtain ⟨C, hC⟩ := exists_cutoffSlope_le
  have hC0 : 0 ≤ C := (cutoffSlope_nonneg 0).trans (hC 0)
  refine ⟨C * (4 * r), by positivity, fun ε hε x y => ?_⟩
  rw [deriv_faceCutoff]
  by_cases h2 : 2 < (∑ i, x i ^ 2) / ε ^ 2
  · rw [cutoffSlope_eq_zero h2, zero_div, zero_mul, abs_zero]
    positivity
  have hx : ∀ i, |x i| ≤ 2 * ε := fun i => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 (not_lt.1 h2)
    nlinarith [sq_nonneg ε]
  rw [abs_mul, abs_div, abs_of_nonneg (cutoffSlope_nonneg _), abs_of_pos (by positivity : 0 < ε ^ 2)]
  calc cutoffSlope ((∑ i, x i ^ 2) / ε ^ 2) / ε ^ 2 * |∑ i, 2 * x i * y i|
      ≤ C / ε ^ 2 * ∑ _i : Fin r, 4 * ε * ‖y‖ := by
        refine mul_le_mul (by gcongr; exact hC _) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _) (by positivity)
        rw [abs_mul, abs_mul, abs_two]
        calc 2 * |x i| * |y i| ≤ 2 * (2 * ε) * ‖y‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hx i) zero_le_two) (norm_le_pi_norm y i)
                (abs_nonneg _) (by positivity)
          _ = 4 * ε * ‖y‖ := by ring
    _ = C * (4 * r) / ε * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The limit** of the differential of the cutoff of a sum of squares. -/
theorem tendsto_cutoffDifferential {γ : Type*} {l : Filter γ} {e : γ → ℝ}
    (he : ∀ᶠ a in l, 0 < e a) {x y : γ → Fin r → ℝ} {p v : Fin r → ℝ}
    (hx : Tendsto (fun a => (e a)⁻¹ • x a) l (𝓝 p))
    (hy : Tendsto (fun a => (e a)⁻¹ • y a) l (𝓝 v)) :
    Tendsto (fun a => deriv (faceCutoff (e a)) (∑ i, x a i ^ 2) * ∑ i, 2 * x a i * y a i) l
      (𝓝 (cutoffSlope (∑ i, p i ^ 2) * ∑ i, 2 * p i * v i)) := by
  have hc : Continuous fun z : (Fin r → ℝ) × (Fin r → ℝ) =>
      cutoffSlope (∑ i, z.1 i ^ 2) * ∑ i, 2 * z.1 i * z.2 i :=
    (continuous_cutoffSlope.comp (by fun_prop)).mul (by fun_prop)
  refine ((hc.tendsto (p, v)).comp (hx.prodMk_nhds hy)).congr' ?_
  filter_upwards [he] with a ha
  simp only [comp_apply, deriv_faceCutoff, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, ((e a)⁻¹ * x a i) ^ 2 = (∑ i, x a i ^ 2) / e a ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by field_simp,
    show ∑ i, 2 * ((e a)⁻¹ * x a i) * ((e a)⁻¹ * y a i) = (∑ i, 2 * x a i * y a i) / e a ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by field_simp]
  ring

/-- **The integral along a ray** of the limit. -/
theorem integral_cutoffSlope_radial {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s => cutoffSlope (s ^ 2 * q) * (2 * s * q)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), cutoffSlope (s ^ 2 * q) * (2 * s * q) = 1 := by
  let F : ℝ → ℝ := fun s => Real.smoothTransition (s ^ 2 * q - 1)
  have hd : ∀ s, HasDerivAt F (cutoffSlope (s ^ 2 * q) * (2 * s * q)) s := fun s => by
    have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (s ^ 2 * q - 1)).hasDerivAt.comp s (((hasDerivAt_pow 2 s).mul_const q).sub_const 1)
    simpa [F, cutoffSlope, Function.comp_def] using h
  have hlim : Tendsto F atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_pow_atTop two_ne_zero).atTop_mul_const hq).eventually_ge_atTop 2]
      with s hs
    exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ cutoffSlope (s ^ 2 * q) * (2 * s * q) := fun s hs =>
    mul_nonneg (cutoffSlope_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (mem_Ioi.1 hs).le) hq.le)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hpos hlim]
  simp [F, Real.smoothTransition.zero_of_nonpos]

/-- The derivative of a `C²` map on a compact convex set with interior is Lipschitz. -/
theorem exists_fderivWithin_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Set V} (hconv : Convex ℝ B) (hcomp : IsCompact B) (hint : (interior B).Nonempty)
    {g : V → Fin r → ℝ} (hg : ContDiffOn ℝ 2 g B) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ v ∈ B, ∀ v₀ ∈ B, ∀ ξ,
      ‖fderivWithin ℝ g B v ξ - fderivWithin ℝ g B v₀ ξ‖ ≤ Λ * ‖v - v₀‖ * ‖ξ‖ := by
  obtain ⟨Λ, hΛ⟩ := (hg.fderivWithin (m := 1) (uniqueDiffOn_convex hconv hint)
    (by norm_num)).exists_lipschitzOnWith one_ne_zero hconv hcomp
  refine ⟨Λ, Λ.2, fun v hv v₀ hv₀ ξ => ?_⟩
  rw [← sub_apply]
  refine ((fderivWithin ℝ g B v - fderivWithin ℝ g B v₀).le_opNorm ξ).trans ?_
  exact mul_le_mul_of_nonneg_right (hΛ.norm_sub_le hv hv₀) (norm_nonneg _)

/-- **Substitution of a linear map of positive determinant** in the coefficient of forms of top
degree. -/
theorem setIntegral_scaling {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {D : ℕ} (e : Basis (Fin D) ℝ V) (T : V →L[ℝ] V) (hT : 0 < T.det)
    (Ω : V → (Fin D → V) → ℝ) (hΩ : ∀ v, ∃ ζ : V [⋀^Fin D]→ₗ[ℝ] ℝ, ∀ w, Ω v w = ζ w)
    {A : Set V} (hA : MeasurableSet A) :
    ∫ v in A, Ω v e ∂μ = ∫ v in T ⁻¹' A, Ω (T v) (⇑T ∘ ⇑e) ∂μ := by
  have hinj : Injective T := (LinearMap.equivOfDetNeZero (T : V →ₗ[ℝ] V) hT.ne').injective
  have hsurj : Surjective T := (LinearMap.equivOfDetNeZero (T : V →ₗ[ℝ] V) hT.ne').surjective
  conv_lhs => rw [← image_preimage_eq A hsurj]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ (T.continuous.measurable hA)
    (fun v _ => T.hasFDerivWithinAt) hinj.injOn]
  refine setIntegral_congr_fun (T.continuous.measurable hA) fun v _ => ?_
  obtain ⟨ζ, hζ⟩ := hΩ (T v)
  rw [hζ, hζ, abs_of_pos hT]
  exact (Manifold.alternatingMap_apply_comp_basis e ζ (T : V →ₗ[ℝ] V)).symm

end BVBFV
