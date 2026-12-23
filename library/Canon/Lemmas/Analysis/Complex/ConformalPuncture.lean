/-
Removable singularities of conformal maps.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removable singularities of conformal maps

A conformal map of a connected open part of the plane is holomorphic or the conjugate of a
holomorphic map.  An injective map which is conformal off a point and continuous there is a local
diffeomorphism.

## Main results

* `Complex.differentiableOn_or_of_conformalAt`
* `Complex.isLocalDiffeomorphAt_of_conformalAt`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Filter Function Metric Set

namespace Complex

/-- **Conformal maps** of connected open sets are holomorphic or antiholomorphic. -/
theorem differentiableOn_or_of_conformalAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : ContDiffOn ℝ 1 f U) (h : ∀ z ∈ U, ConformalAt f z) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (conj ∘ f) U := by
  have hd (z) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hD (w : ℂ) : ContinuousOn (fun z => fderiv ℝ f z w) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have h1 (z) (hz : z ∈ U) : fderiv ℝ f z I ^ 2 = (I * fderiv ℝ f z 1) ^ 2 := by
    obtain ⟨L, hL⟩ | ⟨L, hL⟩ :=
      (conformalAt_iff_isConformalMap_fderiv.1 (h z hz)).is_complex_or_conj_linear
    · have h2 := L.map_smul I 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h2
      rw [← hL]
      exact congrArg (· ^ 2) h2
    · have h2 (w : ℂ) : fderiv ℝ f z w = L (conj w) := by
        rw [show L (conj w) = L.restrictScalars ℝ (conj w) from rfl, hL]
        simp
      have h3 := L.map_smul (-I) 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h3
      rw [h2, h2, conj_I, h3, map_one conj]
      ring
  have h2 (z) (hz : z ∈ U) : I * fderiv ℝ f z 1 ≠ 0 := by
    obtain ⟨c, hc, L, hL⟩ := conformalAt_iff_isConformalMap_fderiv.1 (h z hz)
    rw [hL]
    simp [hc, ← norm_eq_zero (a := L 1)]
  obtain h3 | h3 := hc.eq_or_eq_neg_of_sq_eq (hD I) (continuousOn_const.mul (hD 1)) h1 (h2 _)
  · exact .inl fun z hz => (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd z hz, h3 hz⟩).differentiableWithinAt
  · refine .inr fun z hz => (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨conjCLE.differentiableAt.comp z (hd z hz), ?_⟩).differentiableWithinAt
    have h4 (w : ℂ) : fderiv ℝ (conjCLE ∘ f) z w = conj (fderiv ℝ f z w) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L w)
        (conjCLE.hasFDerivAt.comp z (hd z hz).hasFDerivAt).fderiv
    rw [h4, h4, show fderiv ℝ f z I = -(I * fderiv ℝ f z 1) from h3 hz]
    simp

/-- A punctured disc is connected. -/
private theorem isPreconnected_ball_sdiff (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have h : e '' {0}ᶜ = ball c r \ {c} := by
    rw [compl_eq_univ_sdiff, ← hs, e.injOn.image_sdiff_subset (by simp [hs]),
      e.image_source_eq_target, image_singleton, OpenPartialHomeomorph.univBall_target c hr,
      OpenPartialHomeomorph.univBall_apply_zero]
  exact h ▸ (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected.image _
    (OpenPartialHomeomorph.contDiff_univBall (n := 0)).continuous.continuousOn

/-- **Removable singularities.**  An injective map which is conformal off a point and continuous
there is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_conformalAt {f : ℂ → ℂ} {c : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 c)
    (hc : ContinuousAt f c) (hi : InjOn f U)
    (h : ∀ᶠ z in 𝓝[≠] c, ContDiffAt ℝ 1 f z ∧ ConformalAt f z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f c := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (eventually_nhdsWithin_iff.1 h))
  have key (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball c r \ {c})) (hgc : ContinuousAt g c)
      (hgi : InjOn g (ball c r)) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g c := by
    have ho : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
    have h1 : DifferentiableOn ℂ g (ball c r) := fun z hz => by
      obtain rfl | hzc := eq_or_ne z c
      · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
          (eventually_nhdsWithin_iff.2 ?_) hgc).differentiableAt.differentiableWithinAt
        filter_upwards [ball_mem_nhds z hr] with w hw hwz using
          hg.differentiableAt (ho.mem_nhds ⟨hw, hwz⟩)
      · exact (hg.differentiableAt (ho.mem_nhds ⟨hz, hzc⟩)).differentiableWithinAt
    have h2 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball h1 hgi
      (mem_ball_self hr)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [ball_mem_nhds c hr] with z hz
      exact ((h1.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
        |>.contMDiffAt
    · rw [mfderiv_eq_fderiv, ((h1.differentiableAt
        (ball_mem_nhds c hr)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact ⟨mul_left_injective₀ h2, mul_right_surjective₀ h2⟩
  have ho : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
  obtain h1 | h1 := differentiableOn_or_of_conformalAt ho (isPreconnected_ball_sdiff c hr)
    (fun z hz => ((hrU hz.1).2 hz.2).1.contDiffWithinAt) fun z hz => ((hrU hz.1).2 hz.2).2
  · exact key f h1 hc (hi.mono fun z hz => (hrU hz).1)
  · have h2 := key _ h1 (continuous_conj.continuousAt.comp hc)
      (conjCLE.injective.injOn.comp (hi.mono fun z hz => (hrU hz).1) (mapsTo_univ _ _))
    exact (funext fun z => conj_conj (f z) : conjCLE ∘ conj ∘ f = f) ▸
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ h2 (conjCLE.toDiffeomorph.isLocalDiffeomorph _)

end Complex
