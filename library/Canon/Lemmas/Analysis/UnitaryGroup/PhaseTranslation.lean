import Canon.Lemmas.Analysis.UnitaryGroup.InvariantCore
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Schwartz functions form a core of the phase-translation groups

For a linear form `φ` and a vector `v` with `φ v = 2 c` the generator of the group
`t ↦ exp (i (t φ + t² c)) f (· + t v)` is the closure of `f ↦ φ f - i ∂_v f` on Schwartz functions.

## Main results

* `Schrodinger.hasDerivAt_phase_translation`: the derivative of the group at a Schwartz function.
* `Schrodinger.closure_eq_generator_phase_translation`: the closure is the generator.
-/

open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate ContDiff SchwartzMap InnerProductSpace LinearPMap

noncomputable section

namespace Schrodinger

variable {I : Type*} [Fintype I] {φ : (I → ℝ) →L[ℝ] ℝ} {v : I → ℝ} {c : ℝ}

/-- The orbit of a function under a phase-translation group, almost everywhere. -/
theorem coeFn_phase_translation (f : L2 I) (g : (I → ℝ) → ℂ) (hfg : f =ᵐ[volume] g) (t : ℝ) :
    ((phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v)) f : (I → ℝ) → ℂ)
      =ᵐ[volume] fun x => exp ((t * φ x + t ^ 2 * c : ℝ) * Complex.I) * g (x + t • v) := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ)) (t • v)).quasiMeasurePreserving
  filter_upwards [coeFn_phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ (translation (t • v) f),
    coeFn_translation (t • v) f, hq.ae_eq_comp hfg] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3]
  rfl

/-- The pointwise derivative of an orbit. -/
theorem hasDerivAt_orbit (hc : φ v = 2 * c) (f g : 𝓢(I → ℝ, ℂ))
    (hg : ∀ x, g x = Complex.I * φ x * f x + fderiv ℝ f x v) (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s * φ x + s ^ 2 * c : ℝ) * Complex.I) * f (x + s • v))
      (exp ((t * φ x + t ^ 2 * c : ℝ) * Complex.I) * g (x + t • v)) t := by
  have h1 := (((((hasDerivAt_id t).mul_const (φ x)).add
    ((hasDerivAt_pow 2 t).mul_const c)).ofReal_comp).mul_const Complex.I).cexp
  have h2 : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (f.hasFDerivAt _).comp_hasDerivAt t hl
  refine (h1.mul h2).congr_deriv ?_
  rw [hg]
  simp only [id, Pi.add_apply, map_add, map_smul, smul_eq_mul, hc]
  push_cast
  ring



/-- Pairings with smooth functions of compact support are differentiable along an orbit. -/
theorem hasDerivAt_inner_orbit (hc : φ v = 2 * c) (f g : 𝓢(I → ℝ, ℂ))
    (hg : ∀ x, g x = Complex.I * φ x * f x + fderiv ℝ f x v) (h : L2 I) (k : (I → ℝ) → ℂ)
    (hk : h =ᵐ[volume] k) (hk₁ : HasCompactSupport k) (hk₂ : Continuous k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪h,
        (phase ⟨fun x => s * φ x + s ^ 2 * c, by fun_prop⟩ * translation (s • v)) (f.toLp 2)⟫_ℂ)
      ⟪h, (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v))
        (g.toLp 2)⟫_ℂ t := by
  set F : 𝓢(I → ℝ, ℂ) → ℝ → (I → ℝ) → ℂ := fun f s x =>
    conj (k x) * (exp ((s * φ x + s ^ 2 * c : ℝ) * Complex.I) * f (x + s • v)) with hF
  have e : ∀ (f : 𝓢(I → ℝ, ℂ)) (s : ℝ), ⟪h, (phase ⟨fun x => s * φ x + s ^ 2 * c, by fun_prop⟩ *
      translation (s • v)) (f.toLp 2)⟫_ℂ = ∫ x, F f s x := fun f s => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk, coeFn_phase_translation (φ := φ) (v := v) (c := c) (f.toLp 2) f
      (f.coeFn_toLp 2 volume) s] with x h1 h2
    rw [RCLike.inner_apply, h1, h2, mul_comm]
  simp only [e]
  have hcont : ∀ (f : 𝓢(I → ℝ, ℂ)) (s : ℝ), Continuous (F f s) := fun f s => by
    have := f.continuous
    simp only [hF]
    fun_prop
  have hint : Integrable fun x => ‖k x‖ * SchwartzMap.seminorm ℝ 0 0 g :=
    ((hk₂.integrable_of_hasCompactSupport hk₁).norm).mul_const _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F g)
    (bound := fun x => ‖k x‖ * SchwartzMap.seminorm ℝ 0 0 g) univ_mem
    (.of_forall fun s => (hcont f s).aestronglyMeasurable)
    ((hcont f t).integrable_of_hasCompactSupport
      ((hk₁.comp_left (g := conj) (map_zero _)).mul_right))
    (hcont g t).aestronglyMeasurable (.of_forall fun x s _ => ?_) hint
    (.of_forall fun x s _ => (hasDerivAt_orbit hc f g hg x s).const_mul _)).2
  simp only [hF, norm_mul, RCLike.norm_conj, norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (norm_nonneg _)

/-- **The derivative of a phase-translation group at a Schwartz function.** -/
theorem hasDerivAt_phase_translation (hc : φ v = 2 * c) (f g : 𝓢(I → ℝ, ℂ))
    (hg : ∀ x, g x = Complex.I * φ x * f x + fderiv ℝ f x v) :
    HasDerivAt (fun t : ℝ =>
      (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v)) (f.toLp 2))
      (g.toLp 2 : L2 I) 0 := by
  refine (unitaryGroup_phase_translation φ v c hc).hasDerivAt_of_inner
    (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (I → ℝ))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) fun h ⟨k, hk, hk₁, hk₂⟩ s => ?_
  exact hasDerivAt_inner_orbit hc f g hg h k hk hk₁ hk₂.continuous s

/-- **The Schwartz functions are a core**: the operator `f ↦ φ f - i ∂_v f` on them has the
generator of the phase-translation group as closure. -/
theorem closure_eq_generator_phase_translation (hc : φ v = 2 * c)
    (A : 𝓢(I → ℝ, ℂ) →ₗ[ℂ] 𝓢(I → ℝ, ℂ))
    (hA : ∀ f x, Complex.I * A f x = Complex.I * φ x * f x + fderiv ℝ f x v)
    {T : L2 I →ₗ.[ℂ] L2 I}
    (hT : T = ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ A)).range.toLinearPMap) :
    T.IsClosable ∧ T.closure = UnitaryGroup.generator fun t : ℝ =>
      phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v) := by
  have hU := unitaryGroup_phase_translation φ v c hc
  have hderiv : ∀ p ∈ ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ A)).range,
      HasDerivAt (fun t : ℝ =>
        (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v)) p.1)
        (Complex.I • p.2) 0 := by
    rintro p ⟨f, rfl⟩
    have h := hasDerivAt_phase_translation hc f (Complex.I • A f) fun x => by
      rw [smul_apply, smul_eq_mul, hA]
    refine HasDerivAt.congr_deriv h ?_
    exact ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).map_smul Complex.I (A f)).symm
  have hgraph := hT ▸ Submodule.toLinearPMap_graph_eq _ fun p hp hp0 => by
    have h := hderiv p hp
    simp only [hp0, map_zero] at h
    exact (smul_eq_zero.1 (h.unique (hasDerivAt_const _ _))).resolve_left Complex.I_ne_zero
  refine hU.closure_eq_generator_of_invariant
    (fun x => hderiv ((x : L2 I), T x) (hgraph ▸ T.mem_graph x))
    (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (I → ℝ))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top)
    (fun h ⟨k, hk, hk₁, hk₂⟩ => ?_) fun t h ⟨k, hk, hk₁, hk₂⟩ => ?_
  · refine LinearPMap.mem_domain_of_mem_graph (y := (A (hk₁.toSchwartzMap hk₂)).toLp 2) ?_
    rw [hgraph]
    refine ⟨hk₁.toSchwartzMap hk₂, Prod.ext ?_ rfl⟩
    exact Lp.ext (((hk₁.toSchwartzMap hk₂).coeFn_toLp 2 volume).trans hk.symm)
  · refine ⟨_, coeFn_phase_translation h k hk t, ?_, ?_⟩
    · exact (hk₁.comp_homeomorph (Homeomorph.addRight (t • v))).mul_left
    · exact (contDiff_exp.comp ((ofRealCLM.contDiff.comp
        ((contDiff_const.mul φ.contDiff).add contDiff_const)).mul contDiff_const)).mul
        (hk₂.comp (by fun_prop))

end Schrodinger
