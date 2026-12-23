/-
The normal form of a fold.
-/
import Canon.Lemmas.Checks.BrokenSurface.EvenFunction
import Canon.Lemmas.Checks.BrokenSurface.Germs
import Canon.Lemmas.Analysis.MorseLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functions of one variable near a minimum, with a parameter

A smooth function of `(s, t)` whose second derivative in `t` is positive where the first one
vanishes is, near this point, a function of `s` plus the square of a smooth function `τ` for which
`(s, τ (s, t))` are coordinates.

## Main results

* `Checks.BrokenSurface.exists_fold`: the normal form.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Checks.BrokenSurface

/-- The partial derivative of a partial derivative. -/
theorem fderiv_fderiv_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p w = fderiv ℝ (fderiv ℝ g) p w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

/-- The zeros of a function of `(s, t)` near a point where its derivative in `t` does not vanish
are the graph of a function of `s`. -/
theorem exists_zero_graph {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (h1 : fderiv ℝ h 0 (0, 1) ≠ 0) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ ∀ᶠ s in 𝓝 0, h (s, c s) = 0 := by
  let χ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, h q)
  have hχ0 : χ 0 = 0 := by simp [χ, h0]
  have hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ χ 0 := by
    refine isLocalDiffeomorphAt_of_injective rfl
      (Eventually.of_forall fun q => (contDiff_fst.prodMk hh).contDiffAt)
      (hasFDerivAt_fst.prodMk (hh.differentiable (by simp) 0).hasFDerivAt) fun z hz => ?_
    obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 hz
    have h5 : z = z.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simpa using h3) (by simp)
    have h6 : fderiv ℝ h 0 z = 0 := h4
    rw [h5, map_smul, smul_eq_mul] at h6
    rw [h5, (mul_eq_zero.1 h6).resolve_right h1, zero_smul]
  have hφ := hχ.localInverse_isLocalDiffeomorphAt
  have hright := hχ.localInverse_eventuallyEq_right
  have hφ0 := hχ.localInverse_left_inv hχ.localInverse_mem_target
  rw [hχ0] at hφ hright hφ0
  have hline : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
    exact this.tendsto 0
  have hsm : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun s => (hχ.localInverse (s, 0)).2) s := by
    filter_upwards [hline.eventually (eventually_contDiffAt hφ)] with s hs
    exact contDiffAt_snd.comp s (hs.comp s (contDiffAt_id.prodMk contDiffAt_const))
  obtain ⟨c, hc, hce⟩ := MorseLemma.exists_contDiff_eventuallyEq hsm
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hce.self_of_nhds]
    exact congrArg Prod.snd hφ0
  · filter_upwards [hce, hline.eventually hright] with s h2 h3
    have h4 : χ (hχ.localInverse (s, 0)) = (s, 0) := h3
    have h5 : (hχ.localInverse (s, 0)).1 = s := congrArg Prod.fst h4
    have h6 : h (hχ.localInverse (s, 0)) = 0 := congrArg Prod.snd h4
    have h7 : (s, c s) = hχ.localInverse (s, 0) := Prod.ext h5.symm h2
    rw [h7, h6]

/-- **The normal form of a fold.** -/
theorem exists_fold {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : fderiv ℝ g 0 (0, 1) = 0)
    (h1 : 0 < fderiv ℝ (fderiv ℝ g) 0 (0, 1) (0, 1)) :
    ∃ (α : ℝ → ℝ) (τ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ α ∧ (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ τ q) ∧
      τ 0 = 0 ∧ fderiv ℝ τ 0 (0, 1) ≠ 0 ∧ ∀ᶠ q in 𝓝 0, g q = α q.1 + τ q ^ 2 := by
  have hd := contDiff_fderiv_apply hg (0, 1)
  obtain ⟨c, hc, hc0, hce⟩ := exists_zero_graph hd h0 (by
    rw [fderiv_fderiv_apply hg]
    exact h1.ne')
  -- the function with its critical points moved to the axis
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => g (q.1, q.2 + c q.1) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.add (hc.comp contDiff_fst)))
  obtain ⟨k, hk, hGk⟩ := exists_eq_add_mul hG
  obtain ⟨m, hm, hkm⟩ := exists_eq_add_mul hk
  simp only [zero_add] at hGk
  have hk0 : ∀ s, k (s, 0) = fderiv ℝ g (s, c s) (0, 1) := fun s => by
    have e1 : HasDerivAt (fun t => g (s, t + c s)) (fderiv ℝ g (s, c s) (0, 1)) 0 := by
      have := (hasDerivAt_snd hg s (0 + c s)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const (c s))
      simpa [comp_def] using this
    have e2 : HasDerivAt (fun t => g (s, c s) + t * k (s, t)) (k (s, 0)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_snd hk s 0)).const_add (g (s, c s))
      simpa using this
    refine e2.unique ?_
    have e3 : (fun t => g (s, c s) + t * k (s, t)) = fun t => g (s, t + c s) :=
      funext fun t => (hGk s t).symm
    rw [e3]
    exact e1
  have hform : ∀ s t, fderiv ℝ g (s, c s) (0, 1) = 0 →
      g (s, t + c s) = g (s, c s) + t ^ 2 * m (s, t) := fun s t h => by
    rw [hGk, hkm, hk0, h]
    ring
  -- the coefficient of the square
  have hm0 : 0 < m 0 := by
    have e1 : ∀ t, g (0, t) = g 0 + t ^ 2 * m (0, t) := fun t => by
      have := hform 0 t (by rw [hc0]; exact h0)
      rwa [hc0, add_zero] at this
    have e2 : ∀ t, fderiv ℝ g (0, t) (0, 1) =
        t * (2 * m (0, t) + t * fderiv ℝ m (0, t) (0, 1)) := fun t => by
      have := ((hasDerivAt_pow 2 t).mul (hasDerivAt_snd hm 0 t)).const_add (g 0)
      refine (hasDerivAt_snd hg 0 t).unique ?_
      have e3 : (fun t => g (0, t)) = fun t => g 0 + t ^ 2 * m (0, t) := funext e1
      rw [e3]
      refine this.congr_deriv ?_
      simp
      ring
    have e4 : HasDerivAt (fun t => t * (2 * m (0, t) + t * fderiv ℝ m (0, t) (0, 1)))
        (2 * m (0, 0)) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).mul (((hasDerivAt_snd hm 0 0).const_mul 2).add
        ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_snd (contDiff_fderiv_apply hm (0, 1)) 0 0)))
      exact this.congr_deriv (by simp)
    have e5 := hasDerivAt_snd hd 0 0
    rw [funext e2] at e5
    have e6 : _ = 2 * m 0 := e5.unique e4
    have e7 : fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) (0, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ g) 0 (0, 1) (0, 1) := fderiv_fderiv_apply hg 0 _ _
    rw [e7] at e6
    linarith
  set ρ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 - c q.1) with hρ
  have hρs : ContDiff ℝ ∞ ρ := contDiff_fst.prodMk (contDiff_snd.sub (hc.comp contDiff_fst))
  have hρ0 : ρ 0 = 0 := by simp [ρ, hc0]
  have hpos : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 < m (ρ q) := by
    refine (hm.continuous.comp hρs.continuous).continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < m (ρ 0)
    rwa [hρ0]
  have hτs : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ (fun q => (ρ q).2 * √(m (ρ q))) q := by
    filter_upwards [hpos] with q hq
    exact (contDiffAt_snd.comp q hρs.contDiffAt).mul
      ((hm.comp hρs).contDiffAt.sqrt hq.ne')
  refine ⟨fun s => g (s, c s), fun q => (ρ q).2 * √(m (ρ q)), hg.comp (contDiff_id.prodMk hc), hτs,
    by simp [hρ0], ?_, ?_⟩
  · have e1 : HasDerivAt (fun t : ℝ => (ρ (0, t)).2 * √(m (ρ (0, t))))
        (fderiv ℝ (fun q => (ρ q).2 * √(m (ρ q))) 0 (0, 1)) 0 :=
      (hτs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    have e2 : HasDerivAt (fun t : ℝ => t * √(m (0, t))) (√(m (0, 0))) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_snd hm 0 0).sqrt hm0.ne')
      exact this.congr_deriv (by simp)
    have e3 : (fun t : ℝ => (ρ (0, t)).2 * √(m (ρ (0, t)))) = fun t => t * √(m (0, t)) :=
      funext fun t => by simp [ρ, hc0]
    rw [e3] at e1
    rw [e1.unique e2]
    exact (Real.sqrt_pos.2 hm0).ne'
  · filter_upwards [hpos, continuous_fst.continuousAt.eventually hce] with q hq hq'
    have e1 := hform q.1 (q.2 - c q.1) hq'
    rw [sub_add_cancel] at e1
    rw [mul_pow, Real.sq_sqrt hq.le]
    exact e1

end Checks.BrokenSurface
