/-
Integration of Schwartz functions over the fibres of a projection.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Fibre integrals of Schwartz functions

The integral of a Schwartz function of two variables over the second one is a Schwartz function of
the first, and depends continuously on the given function.

## Main definitions

* `SchwartzMap.fibreIntegralCLM`: integration over the second variable.
-/

open ContinuousLinearMap Filter MeasureTheory Measure
open scoped ContDiff SchwartzMap Topology

noncomputable section

namespace SchwartzMap

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in the first variable, as a Schwartz function of both. -/
def fderivFst (f : 𝓢(E × F, V)) : 𝓢(E × F, E →L[ℝ] V) :=
  postcompCLM ((compL ℝ E (E × F) V).flip (inl ℝ E F)) (fderivCLM ℝ (E × F) V f)

theorem norm_iteratedFDeriv_fderivFst_le (f : 𝓢(E × F, V)) (n : ℕ) (p : E × F) :
    ‖iteratedFDeriv ℝ n (fderivFst f) p‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f p‖ := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := (f.smooth ⊤).fderiv_right (mod_cast le_top)
  have h2 : ‖(compL ℝ E (E × F) V).flip (inl ℝ E F)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun A => ?_
    rw [one_mul]
    exact (opNorm_comp_le A (inl ℝ E F)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ℝ E F))
  have h3 := ((compL ℝ E (E × F) V).flip (inl ℝ E F)).norm_iteratedFDeriv_comp_left
    (f := fderiv ℝ f) (x := p) (n := n) h1.contDiffAt le_rfl
  rw [← norm_iteratedFDeriv_fderiv]
  exact h3.trans (mul_le_of_le_one_left (norm_nonneg _) h2)

variable [MeasurableSpace F] (μ : Measure F)

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] in
/-- The decay in both variables. -/
theorem pow_mul_norm_iteratedFDeriv_prod_le (f : 𝓢(E × F, V)) (k n : ℕ) (x : E) (z : F) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x, z)‖ ≤ 2 ^ (k + μ.integrablePower) *
      (Finset.Iic (k + μ.integrablePower, n)).sup (schwartzSeminormFamily 𝕜 (E × F) V) f *
        (1 + ‖z‖) ^ (-(μ.integrablePower : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ (one_add_le_sup_seminorm_apply (𝕜 := 𝕜)
    (m := (k + μ.integrablePower, n)) le_rfl le_rfl f (x, z))
  rw [pow_add, mul_right_comm]
  gcongr
  · exact (norm_fst_le (x, z)).trans (le_add_of_nonneg_left zero_le_one)
  · exact norm_snd_le (x, z)

variable [μ.HasTemperateGrowth] [BorelSpace F] [SecondCountableTopology F]

/-- A Schwartz function is integrable over the second variable. -/
theorem integrable_prodMk (f : 𝓢(E × F, V)) (x : E) : Integrable (fun z => f (x, z)) μ := by
  refine Integrable.mono' (μ.integrable_pow_neg_integrablePower.const_mul
    (2 ^ (0 + μ.integrablePower) * (Finset.Iic (0 + μ.integrablePower, 0)).sup
      (schwartzSeminormFamily ℝ (E × F) V) f))
    (f.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simpa using! pow_mul_norm_iteratedFDeriv_prod_le μ ℝ f 0 0 x z

/-- Differentiation under the integral. -/
theorem hasFDerivAt_integral_prodMk (f : 𝓢(E × F, V)) (x : E) :
    HasFDerivAt (fun x => ∫ z, f (x, z) ∂μ) (∫ z, fderivFst f (x, z) ∂μ) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun x z => fderivFst f (x, z)) univ_mem
    (Eventually.of_forall fun y => (integrable_prodMk μ f y).aestronglyMeasurable)
    (integrable_prodMk μ f x) (integrable_prodMk μ (fderivFst f) x).aestronglyMeasurable
    (Eventually.of_forall fun z y _ => ?_)
    (μ.integrable_pow_neg_integrablePower.const_mul (2 ^ (0 + μ.integrablePower) *
      (Finset.Iic (0 + μ.integrablePower, 0)).sup (schwartzSeminormFamily ℝ (E × F) (E →L[ℝ] V))
        (fderivFst f)))
    (Eventually.of_forall fun z y _ => ?_)
  · simpa using! pow_mul_norm_iteratedFDeriv_prod_le μ ℝ (fderivFst f) 0 0 y z
  · exact (f.differentiableAt (x := (y, z))).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y z)

/-- The derivatives are integrable over the second variable. -/
theorem integrable_iteratedFDeriv_prodMk (f : 𝓢(E × F, V)) (n : ℕ) (x : E) :
    Integrable (fun z => iteratedFDeriv ℝ n f (x, z)) μ := by
  refine Integrable.mono' (μ.integrable_pow_neg_integrablePower.const_mul
    (2 ^ (0 + μ.integrablePower) * (Finset.Iic (0 + μ.integrablePower, n)).sup
      (schwartzSeminormFamily ℝ (E × F) V) f))
    (((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
      (Continuous.prodMk_right x)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simpa using! pow_mul_norm_iteratedFDeriv_prod_le μ ℝ f 0 n x z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a fibre integral. -/
theorem norm_iteratedFDeriv_integral_prodMk_le (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : 𝓢(E × F, V)),
      ContDiff ℝ n (fun x => ∫ z, f (x, z) ∂μ) ∧ ∀ x,
        ‖iteratedFDeriv ℝ n (fun x => ∫ z, f (x, z) ∂μ) x‖ ≤
          ∫ z, ‖iteratedFDeriv ℝ n f (x, z)‖ ∂μ := by
  induction n with
  | zero =>
    refine fun {V} _ _ f => ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_integral_prodMk μ f x).continuousAt), fun x => ?_⟩
    simpa using norm_integral_le_integral_norm (fun z => f (x, z))
  | succ n ih =>
    intro V _ _ f
    have h1 := hasFDerivAt_integral_prodMk μ f
    have h2 : fderiv ℝ (fun x => ∫ z, f (x, z) ∂μ) = fun x => ∫ z, fderivFst f (x, z) ∂μ :=
      funext fun x => (h1 x).fderiv
    obtain ⟨h3, h4⟩ := ih (fderivFst f)
    refine ⟨?_, fun x => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv, h2]
      exact ⟨fun x => (h1 x).differentiableAt, by simp, h3⟩
    · rw [← norm_iteratedFDeriv_fderiv, h2]
      exact (h4 x).trans (integral_mono (integrable_iteratedFDeriv_prodMk μ _ n x).norm
        (integrable_iteratedFDeriv_prodMk μ f (n + 1) x).norm
        fun z => norm_iteratedFDeriv_fderivFst_le f n (x, z))

/-- **Integration over the second variable** takes Schwartz functions to Schwartz functions,
continuously. -/
def fibreIntegralCLM : 𝓢(E × F, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  mkCLM (fun f x => ∫ z, f (x, z) ∂μ)
    (fun f g x => integral_add (integrable_prodMk μ f x) (integrable_prodMk μ g x))
    (fun a f x => integral_const_mul a fun z => f (x, z))
    (fun f => contDiff_infty.2 fun n => (norm_iteratedFDeriv_integral_prodMk_le μ n f).1)
    fun n => ⟨Finset.Iic (n.1 + μ.integrablePower, n.2), 2 ^ (n.1 + μ.integrablePower) *
      ∫ z, (1 + ‖z‖) ^ (-(μ.integrablePower : ℝ)) ∂μ,
      mul_nonneg (by positivity) (integral_nonneg fun z => by positivity), fun f x => by
        refine (mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_integral_prodMk_le μ n.2 f).2 x)
          (by positivity)).trans ?_
        rw [← integral_const_mul, mul_right_comm, ← integral_const_mul]
        exact integral_mono ((integrable_iteratedFDeriv_prodMk μ f n.2 x).norm.const_mul _)
          (μ.integrable_pow_neg_integrablePower.const_mul _)
          fun z => pow_mul_norm_iteratedFDeriv_prod_le μ ℂ f n.1 n.2 x z⟩

end SchwartzMap
