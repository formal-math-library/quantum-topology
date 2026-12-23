/-
The graph of a function of finite differentiability over the two-sphere is no smooth sphere.
-/
import Canon.Lemmas.Links3.Analysis.MulAbs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Graphs over the two-sphere that are not smooth

The function `t ^ k * |t|` is `k` times continuously differentiable, but not smooth. Its graph in
the height `x₀` over the two-sphere is the image of the sphere under a map of the same
differentiability, with a smooth inverse, but under no smooth map with a smooth inverse.

## Main results

* `Checks.SphereKink.contDiff_pow_mul_abs`, `Checks.SphereKink.not_contDiffAt_pow_mul_abs`
* `Checks.SphereKink.not_exists_smooth_graph`
-/

open Set Metric Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace Checks.SphereKink

/-- The derivative of `t ^ (k + 1) * |t|` is `(k + 2) * (t ^ k * |t|)`. -/
theorem hasDerivAt_pow_mul_abs (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (k + 1) * |t|) ((k + 2) * (t ^ k * |t|)) t := by
  have h := (hasDerivAt_pow k t).mul (Published3.hasDerivAt_mul_abs t)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  · simp only [Pi.mul_apply]
    ring

/-- The function `t ^ k * |t|` is `k` times continuously differentiable. -/
theorem contDiff_pow_mul_abs (k : ℕ) : ContDiff ℝ k fun t : ℝ => t ^ k * |t| := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact contDiff_zero.2 continuous_abs
  | succ k ih =>
    have h : deriv (fun t : ℝ => t ^ (k + 1) * |t|) = fun t => ((k : ℝ) + 2) * (t ^ k * |t|) :=
      funext fun t => (hasDerivAt_pow_mul_abs k t).deriv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, h]
    exact ⟨fun t => (hasDerivAt_pow_mul_abs k t).differentiableAt, by simp,
      contDiff_const.mul ih⟩

/-- The function `t ^ k * |t|` is not smooth at zero. -/
theorem not_contDiffAt_pow_mul_abs (k : ℕ) :
    ¬ ContDiffAt ℝ ∞ (fun t : ℝ => t ^ k * |t|) 0 := by
  induction k with
  | zero =>
    intro h
    exact not_differentiableAt_abs_zero (by simpa using h.differentiableAt (by simp))
  | succ k ih =>
    intro h
    refine ih ?_
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ (fun t : ℝ => t ^ (k + 1) * |t|) t 1) 0 :=
      (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h2 : (fun t : ℝ => t ^ k * |t|) = fun t : ℝ => ((k : ℝ) + 2)⁻¹ *
        fderiv ℝ (fun t : ℝ => t ^ (k + 1) * |t|) t 1 := funext fun t => by
      have hk : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [fderiv_apply_one_eq_deriv, (hasDerivAt_pow_mul_abs k t).deriv, inv_mul_cancel_left₀ hk]
    rw [h2]
    exact contDiffAt_const.mul h1

/-- If `s` and `s ^ k * |s|` are smooth functions on the line and `s` vanishes at zero, so does
its derivative. -/
theorem deriv_eq_zero_of_eq_pow_mul_abs {s H : ℝ → ℝ} {a : ℝ} (hs : ContDiff ℝ ∞ s)
    (hH : ContDiff ℝ ∞ H) (h0 : s 0 = 0) (ha : HasDerivAt s a 0) (k : ℕ)
    (h : ∀ t, H t = s t ^ k * |s t|) : a = 0 := by
  by_contra hne
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a hne)
  have he : HasFDerivAt s (e : ℝ →L[ℝ] ℝ) 0 := by
    refine ha.hasFDerivAt.congr_fderiv ?_
    ext
    simp [e]
  have hs0 : ContDiffAt ℝ ∞ s 0 := hs.contDiffAt
  let ψ : ℝ → ℝ := hs0.localInverse he (by simp)
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have := hs0.to_localInverse he (by simp)
    rwa [h0] at this
  have hsψ : ∀ᶠ x in 𝓝 (0 : ℝ), s (ψ x) = x := by
    have := (hs0.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
    rwa [h0] at this
  refine not_contDiffAt_pow_mul_abs k ((hH.contDiffAt.comp (0 : ℝ) hψ).congr_of_eventuallyEq ?_)
  filter_upwards [hsψ] with x hx
  rw [Function.comp_apply, h, hx]

/-- The graph of `x₀ ^ k * |x₀|` over the two-sphere is not the image of the sphere under a smooth
map that has a smooth inverse. -/
theorem not_exists_smooth_graph (k : ℕ) :
    let L : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      (fun x => (x, x 0 ^ k * |x 0|)) '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    ¬ ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ)
      (g : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ BijOn f (sphere 0 1) L ∧ LeftInvOn g f (sphere 0 1) := by
  rintro L ⟨f, g, hf, hg, hb, hgf⟩
  let z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hz : (z, (0 : ℝ)) ∈ L := ⟨z, by simp [z], by simp [z]⟩
  obtain ⟨p, hpS, hfp⟩ := hb.surjOn hz
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hpS
  let A := fderiv ℝ f p
  let B := fderiv ℝ g (f p)
  have key : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ⟪p, u⟫ = 0 →
      B (A u) = u ∧ (A u).2 = 0 ∧ (A u).1 0 = 0 ∧ (A u).1 1 = 0 := by
    intro u hu hpu
    let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Real.cos t • p + Real.sin t • u
    have hc0 : c 0 = p := by simp [c]
    have hcs : ∀ t, c t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t => by
      have h2 : ‖c t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpu, norm_smul,
          norm_smul, hp, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
        linarith [Real.sin_sq_add_cos_sq t]
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (c t)]
    have hcd : ContDiff ℝ ∞ c :=
      (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
    have hc : HasDerivAt c u 0 := by
      simpa using ((Real.hasDerivAt_cos 0).smul_const p).fun_add
        ((Real.hasDerivAt_sin 0).smul_const u)
    have hq : HasDerivAt (fun t => f (c t)) (A u) 0 :=
      ((hf.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq 0 hc hc0.symm
    have hB : B (A u) = u := by
      have h1 : HasDerivAt (fun t => g (f (c t))) (B (A u)) 0 :=
        ((hg.differentiable (by simp) (f p)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hq
          (by simp only [hc0])
      simp only [fun t => hgf (hcs t)] at h1
      exact h1.unique hc
    have hk : ∀ t, ‖(f (c t)).1‖ = 1 ∧ (f (c t)).2 = (f (c t)).1 0 ^ k * |(f (c t)).1 0| :=
      fun t => by
        obtain ⟨x, hx, hxe⟩ := hb.mapsTo (hcs t)
        rw [← hxe]
        exact ⟨mem_sphere_zero_iff_norm.1 hx, rfl⟩
    have hq1 : ∀ i, HasDerivAt (fun t => (f (c t)).1 i) ((A u).1 i) 0 := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp_hasDerivAt 0 hq
    have hq2 : HasDerivAt (fun t => (f (c t)).2) (A u).2 0 :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have hs0 : (f (c 0)).1 0 = 0 := by simp [hc0, hfp, z]
    have h0 : (A u).1 0 = 0 :=
      deriv_eq_zero_of_eq_pow_mul_abs
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp (hf.comp hcd)))
        (contDiff_snd.comp (hf.comp hcd)) hs0 (hq1 0) k fun t => (hk t).2
    refine ⟨hB, hq2.unique ?_, h0, ?_⟩
    · have h3 : HasDerivAt (fun t => |(f (c t)).1 0|) 0 0 := by
        have h4 := hq1 0
        rw [h0, hasDerivAt_iff_isLittleO] at h4
        rw [hasDerivAt_iff_isLittleO]
        refine (Asymptotics.isLittleO_norm_left.2 h4).congr_left fun t => ?_
        simp [hs0]
      refine (((hq1 0).pow k).mul h3).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hk t).2)
      simp [hs0]
    · refine IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun t => ?_) (hq1 1)
      show (f (c t)).1 1 ≤ (f (c 0)).1 1
      rw [hc0, hfp]
      refine ((le_abs_self _).trans (PiLp.norm_apply_le (f (c t)).1 1)).trans ?_
      simp [(hk t).1, z]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ p)ᗮ
  let Φ : K →ₗ[ℝ] ℝ :=
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp A)).toLinearMap.comp K.subtype
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    by_contra hne
    have hun : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := by simpa using hne
    have hu2 : (A u).1 2 = 0 := hu
    let v : EuclideanSpace ℝ (Fin 3) := ‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (u : _)
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (by simpa using hne)
    have hpv : ⟪p, v⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2, mul_zero]
    obtain ⟨h1, h2, h3, h4⟩ := key v hv hpv
    have h0 : A v = 0 := Prod.ext (by
      ext i
      fin_cases i
      · exact h3
      · exact h4
      · show (A v).1 2 = 0
        simp [v, hu2]) h2
    rw [h0, map_zero] at h1
    rw [← h1, norm_zero] at hv
    exact zero_ne_one hv
  have hdim : Module.finrank ℝ K = 2 := by
    have h := (ℝ ∙ p).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)),
      finrank_euclideanSpace_fin] at h
    show Module.finrank ℝ ↥(ℝ ∙ p)ᗮ = 2
    omega
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hdim, Module.finrank_self] at this
  omega

end Checks.SphereKink
