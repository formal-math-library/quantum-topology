/-
The radial primitive of a closed two-form on a normed space.
-/
import Canon.Lemmas.Analysis.Hadamard

/-!
# The radial primitive of a closed two-form

A two-form on a real normed space `V` is a map `W : V → V →L[ℝ] V →L[ℝ] ℝ` with alternating
values, and it is closed when the cyclic sum of its differential vanishes.

* `RadialPrimitive.primitive W x y = ∫ t in 0..1, t * W (t • x) x y`.
* `RadialPrimitive.fderiv_primitive_sub`: for a closed two-form the exterior differential of the
  primitive is `W`, the Poincaré lemma.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace RadialPrimitive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integral over `t ∈ [0, 1]` of `t • W (t • x) x`. -/
def primitive (W : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) : V →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, t • W (t • x) x

variable {W : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- The integrand of the primitive is smooth in the point and the parameter together. -/
theorem contDiff_integrand (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (Function.uncurry fun (x : V) (t : ℝ) => t • W (t • x) x) :=
  contDiff_snd.smul ((hW.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst)

/-- The primitive of a smooth form is smooth. -/
theorem contDiff_primitive (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (primitive W) :=
  contDiff_intervalIntegral_of_contDiff (contDiff_integrand hW)

/-- The value of the primitive on a vector. -/
theorem primitive_apply (hW : ContDiff ℝ ∞ W) (x y : V) :
    primitive W x y = ∫ t in (0 : ℝ)..1, t * W (t • x) x y := by
  have hc : Continuous fun t : ℝ => t • W (t • x) x :=
    (contDiff_integrand hW).continuous.comp (continuous_const.prodMk continuous_id)
  rw [primitive, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  rfl

/-- The differential of the primitive, applied to two vectors. -/
theorem fderiv_primitive_apply (hW : ContDiff ℝ ∞ W) (x u v : V) :
    fderiv ℝ (primitive W) x u v =
      ∫ t in (0 : ℝ)..1, (t * t) * fderiv ℝ W (t • x) u x v + t * W (t • x) u v := by
  let L : V → ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun p t =>
    t • ((t • fderiv ℝ W (t • p)).flip p + W (t • p))
  have hdW : ∀ p : V, ∀ t : ℝ, HasFDerivAt (fun q => t • W (t • q) q) (L p t) p := by
    intro p t
    have h1 : HasFDerivAt (fun q : V => W (t • q)) (t • fderiv ℝ W (t • p)) p := by
      have h0 : HasFDerivAt (fun q : V => t • q) (t • ContinuousLinearMap.id ℝ V) p :=
        (hasFDerivAt_id p).fun_const_smul t
      have h2 := ((hW.differentiable (by simp)) (t • p)).hasFDerivAt.comp p h0
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h2
      exact h2
    have h3 := (h1.clm_apply (hasFDerivAt_id p)).fun_const_smul t
    simp only [ContinuousLinearMap.comp_id] at h3
    rw [add_comm] at h3
    exact h3
  have hLc : Continuous (Function.uncurry L) := by
    have hp : Continuous fun z : V × ℝ => z.2 • z.1 := continuous_snd.smul continuous_fst
    have h1 : Continuous fun z : V × ℝ => z.2 • fderiv ℝ W (z.2 • z.1) :=
      continuous_snd.smul ((hW.continuous_fderiv (by simp)).comp hp)
    exact continuous_snd.smul
      ((((ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous.comp h1).clm_apply
        continuous_fst).add (hW.continuous.comp hp))
  have hcont : ∀ p : V, ContinuousOn (fun t : ℝ => t • W (t • p) p) (Icc (0 : ℝ) 1) := fun p =>
    ((contDiff_integrand hW).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have key : HasFDerivAt (primitive W) (∫ t in (0 : ℝ)..1, L x t) x :=
    hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_intervalIntegral_of_convex (K := univ)
      convex_univ (fun p _ => hcont p) (fun p _ t _ => (hdW p t).hasFDerivWithinAt)
      hLc.continuousOn (mem_univ x))
  rw [key.fderiv]
  have hLx : Continuous (L x) := hLc.comp (continuous_const.prodMk continuous_id)
  rw [ContinuousLinearMap.intervalIntegral_apply (hLx.intervalIntegrable 0 1),
    ContinuousLinearMap.intervalIntegral_apply
      ((hLx.clm_apply continuous_const).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [L, smul_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

/-- The Poincaré lemma for two-forms: the exterior differential of the radial primitive of a
smooth closed alternating form is the form. -/
theorem fderiv_primitive_sub (hW : ContDiff ℝ ∞ W) (halt : ∀ p u, W p u u = 0)
    (hclosed : ∀ p u v z,
      fderiv ℝ W p u v z + fderiv ℝ W p v z u + fderiv ℝ W p z u v = 0) (x u v : V) :
    fderiv ℝ (primitive W) x u v - fderiv ℝ (primitive W) x v u = W x u v := by
  have hanti : ∀ p a b, W p a b = -W p b a := by
    intro p a b
    have h := halt p (a + b)
    simp only [map_add, add_apply, halt, zero_add, add_zero] at h
    linarith
  have hfd : ∀ a b p, HasFDerivAt (fun q => W q a b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) a).comp (fderiv ℝ W p))) p := by
    intro a b p
    have h1 := (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) a).hasFDerivAt (x := W p)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt (x := W p a)
    exact h2.comp p (h1.comp p ((hW.differentiable (by simp)) p).hasFDerivAt)
  have hantiD : ∀ p z a b, fderiv ℝ W p z a b = -fderiv ℝ W p z b a := by
    intro p z a b
    have h1 : HasFDerivAt (fun q => W q a b)
        (-((ContinuousLinearMap.apply ℝ ℝ a).comp
          ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) b).comp (fderiv ℝ W p)))) p :=
      (hfd b a p).fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hanti q a b)
    exact congrArg (fun f : V →L[ℝ] ℝ => f z) ((hfd a b p).unique h1)
  rw [fderiv_primitive_apply hW, fderiv_primitive_apply hW]
  have hc : ∀ a b, IntervalIntegrable
      (fun t : ℝ => (t * t) * fderiv ℝ W (t • x) a x b + t * W (t • x) a b) volume 0 1 := by
    intro a b
    have hp : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
    exact (((continuous_id.mul continuous_id).mul
      (((((hW.continuous_fderiv (by simp)).comp hp).clm_apply continuous_const).clm_apply
        continuous_const).clm_apply continuous_const)).add
      (continuous_id.mul (((hW.continuous.comp hp).clm_apply continuous_const).clm_apply
        continuous_const))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub (hc u v) (hc v u)]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s * s) * W (s • x) u v)
      ((t * t) * fderiv ℝ W (t • x) u x v + t * W (t • x) u v -
        ((t * t) * fderiv ℝ W (t • x) v x u + t * W (t • x) v u)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).fun_mul
      ((hfd u v (t • x)).comp_hasDerivAt t h1)).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, one_mul, mul_one]
    have h2 := hclosed (t • x) x u v
    have h3 := hantiD (t • x) u v x
    have h4 := hanti (t • x) v u
    simp only [Function.comp_apply]
    linear_combination (t * t) * h2 - (t * t) * h3 + t * h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hc u v).sub (hc v u))]
  simp

end RadialPrimitive
