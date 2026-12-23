/-
Semicubical cusps of plane curves, and the cusps of fronts.
-/
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.Checks.GenericFront.EvenFunctions
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Semicubical cusps

A plane curve has a semicubical cusp at a parameter if it is `s ↦ (s ^ 2, s ^ 3)` there, in suitable
coordinates of the line and of the plane.  The front `(x, z)` of a curve in space with
`z' = y x'` has a semicubical cusp at a critical parameter of `x` exactly when `x'' ≠ 0` there.

## Main definitions and results

* `Checks.GenericFront.IsSemicubicalCusp`
* `Checks.GenericFront.isSemicubicalCusp_iff`: the cusps of a front.
-/

open Set Filter Function
open scoped ContDiff Topology

namespace Checks.GenericFront

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The curve `γ` in the plane `V` has a **semicubical cusp** at the parameter `t₀`: there are a
smooth change of parameter `φ` with `φ 0 = t₀` and smooth coordinates of the plane, given by a map
`Ψ` with invertible differential at `0`, in which `γ` is the curve `s ↦ (s ^ 2, s ^ 3)` near
`s = 0`. -/
def IsSemicubicalCusp (γ : ℝ → V) (t₀ : ℝ) : Prop :=
  ∃ (φ : ℝ → ℝ) (Ψ : ℝ × ℝ → V), ContDiff ℝ ∞ φ ∧ φ 0 = t₀ ∧ deriv φ 0 ≠ 0 ∧
    ContDiff ℝ ∞ Ψ ∧ Bijective (fderiv ℝ Ψ 0) ∧ ∀ᶠ s in 𝓝 0, γ (φ s) = Ψ (s ^ 2, s ^ 3)

/-- A linear change of the plane keeps semicubical cusps. -/
theorem IsSemicubicalCusp.comp {γ : ℝ → V} {t₀ : ℝ} (h : IsSemicubicalCusp γ t₀) (e : V ≃L[ℝ] W) :
    IsSemicubicalCusp (e ∘ γ) t₀ := by
  obtain ⟨φ, Ψ, hφ, h0, h1, hΨ, hb, h⟩ := h
  refine ⟨φ, e ∘ Ψ, hφ, h0, h1, e.contDiff.comp hΨ, ?_, h.mono fun s hs => congrArg e hs⟩
  rw [e.comp_fderiv]
  exact e.bijective.comp hb

/-- A linear change of the plane neither makes nor removes semicubical cusps. -/
theorem isSemicubicalCusp_comp_iff (e : V ≃L[ℝ] W) {γ : ℝ → V} {t₀ : ℝ} :
    IsSemicubicalCusp (e ∘ γ) t₀ ↔ IsSemicubicalCusp γ t₀ :=
  ⟨fun h => by simpa [← comp_assoc] using h.comp e.symm, fun h => h.comp e⟩

/-- Near a critical point at which its second derivative does not vanish a function is a multiple
of a square. -/
theorem exists_isIncrDiffeo_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ : ℝ} (hc : deriv f t₀ = 0)
    (h2 : deriv (deriv f) t₀ ≠ 0) : ∃ (σ : ℝ) (a : ℝ → ℝ), σ ≠ 0 ∧ TangleB.IsIncrDiffeo a ∧
      a t₀ = 0 ∧ ∀ᶠ t in 𝓝 t₀, f t = f t₀ + σ * a t ^ 2 := by
  wlog h : 0 < deriv (deriv f) t₀ generalizing f
  · have hn : deriv (fun t => -f t) = fun t => -deriv f t := funext fun t => deriv.neg
    have hn' : deriv (deriv fun t => -f t) t₀ = -deriv (deriv f) t₀ := by
      rw [hn]
      exact deriv.neg
    obtain ⟨σ, a, hσ, ha, h0, h⟩ := this hf.neg (by simp [hn, hc]) (by simpa [hn'] using h2)
      (by rw [hn']; linarith [lt_of_le_of_ne (not_lt.1 h) h2])
    exact ⟨-σ, a, neg_ne_zero.2 hσ, ha, h0, h.mono fun t ht => by linarith⟩
  · obtain ⟨ε, hε, hs⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_sign_eq_of_deriv_pos h hc)
    have hsign : ∀ t, |t - t₀| < ε → SignType.sign (deriv f t) = SignType.sign (t - t₀) :=
      fun t ht => hs ht
    obtain ⟨a, ha, h0, hfa⟩ := MorseReparam.exists_isIncrDiffeo_sq_of_min hf
      (p := t₀ - ε / 2) (q := t₀ + ε / 2) (by linarith) (by linarith) hc h
      (fun t ht => by
        have := hsign t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rwa [sign_neg (by linarith [ht.2] : t - t₀ < 0), sign_eq_neg_one_iff] at this)
      (fun t ht => by
        have := hsign t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rwa [sign_pos (by linarith [ht.1] : 0 < t - t₀), sign_eq_one_iff] at this)
    refine ⟨1, a, one_ne_zero, ha, h0, ?_⟩
    filter_upwards [Icc_mem_nhds (by linarith : t₀ - ε / 2 < t₀) (by linarith : t₀ < t₀ + ε / 2)]
      with t ht
    rw [one_mul, hfa t ht]

/-- **The front has a semicubical cusp** where `x' = 0`, `x'' ≠ 0` and `y' ≠ 0`. -/
theorem isSemicubicalCusp_of_deriv_ne_zero {x y z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (hleg : ∀ t, deriv z t = y t * deriv x t) {t₀ : ℝ}
    (hc : deriv x t₀ = 0) (hx2 : deriv (deriv x) t₀ ≠ 0) (hy1 : deriv y t₀ ≠ 0) :
    IsSemicubicalCusp (fun t => (x t, z t)) t₀ := by
  obtain ⟨σ, a, hσ, ha, h0, hxa⟩ := exists_isIncrDiffeo_sq hx hc hx2
  obtain ⟨φ, hφ, haφ, hφ0⟩ : ∃ φ, TangleB.IsIncrDiffeo φ ∧ (∀ s, a (φ s) = s) ∧ φ 0 = t₀ :=
    ⟨_, ha.invFun, ha.apply_invFun, by rw [← h0, ha.invFun_apply]⟩
  have hxφ : (fun s => x (φ s)) =ᶠ[𝓝 0] fun s => x t₀ + σ * s ^ 2 := by
    filter_upwards [(hφ.contDiff.continuous.tendsto' 0 t₀ hφ0).eventually hxa] with s hs
    rw [hs, haφ]
  -- the second coordinate in the new parameter
  obtain ⟨g, h, hg, hh, hgh⟩ := exists_eq_add_mul (hz.comp hφ.contDiff)
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hzd : ∀ᶠ s in 𝓝 0, HasDerivAt (fun s => z (φ s)) (s * (2 * σ * y (φ s))) s := by
    filter_upwards [hxφ.deriv] with s hs
    have h1 := ((hd hx (φ s)).comp s (hd hφ.contDiff s)).deriv.symm.trans hs
    rw [deriv_const_add, deriv_const_mul_field, deriv_pow_field] at h1
    refine ((hd hz (φ s)).comp s (hd hφ.contDiff s)).congr_deriv ?_
    rw [hleg, mul_assoc, h1]
    push_cast
    ring
  have hsq : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ s,
      HasDerivAt (fun s => f (s ^ 2)) (2 * s * deriv f (s ^ 2)) s := fun hf s =>
    ((hd hf (s ^ 2)).comp s (hasDerivAt_pow 2 s)).congr_deriv (by push_cast; ring)
  have hh0 : h 0 = 0 := by
    have h1 := (hsq hg 0).fun_add ((hasDerivAt_id' 0).fun_mul (hsq hh 0))
    have h2 := hzd.self_of_nhds.congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hgh s).symm)
    simpa using h1.unique h2
  obtain ⟨k, hk, hkh⟩ : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ u, h u = u * k u :=
    ⟨_, SmoothDivision.contDiff_hadamard hh 0, fun u => by
      simpa [hh0] using (SmoothDivision.sub_mul_hadamard hh 0 u).symm⟩
  have hZ : ∀ s, z (φ s) = g (s ^ 2) + s ^ 3 * k (s ^ 2) := fun s => by
    rw [show z (φ s) = _ from hgh s, hkh]
    ring
  have hQ : ∀ᶠ s in 𝓝[≠] 0, 2 * σ * y (φ s) =
      2 * deriv g (s ^ 2) + s * (3 * k (s ^ 2) + s ^ 2 * (2 * deriv k (s ^ 2))) := by
    filter_upwards [nhdsWithin_le_nhds hzd, self_mem_nhdsWithin] with s hs hs0
    have h1 := ((hsq hg s).fun_add ((hasDerivAt_pow 3 s).fun_mul (hsq hk s))).congr_of_eventuallyEq
      (Eventually.of_forall hZ)
    refine mul_left_cancel₀ hs0 ((hs.unique h1).trans ?_)
    push_cast
    ring
  have hk0 : k 0 ≠ 0 := by
    have hP : HasDerivAt (fun s => 2 * σ * y (φ s)) (2 * σ * (deriv y (φ 0) * deriv φ 0)) 0 :=
      ((hd hy _).comp 0 (hd hφ.contDiff 0)).const_mul (2 * σ)
    have hR : ContDiff ℝ ∞ fun s => 3 * k (s ^ 2) + s ^ 2 * (2 * deriv k (s ^ 2)) := by
      have := (contDiff_infty_iff_deriv.1 hk).2
      fun_prop
    have hQ' := ((hsq (contDiff_infty_iff_deriv.1 hg).2 0).const_mul 2).fun_add
      ((hasDerivAt_id' 0).fun_mul (hd hR 0))
    have he := (hP.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hQ'.continuousAt).1 hQ
    have h1 := hP.unique (hQ'.congr_of_eventuallyEq he)
    intro h0
    rw [hφ0] at h1
    simp [h0, hσ, hy1, (hφ.deriv_pos 0).ne'] at h1
  refine ⟨φ, fun w => (x t₀ + σ * w.1, g w.1 + w.2 * k w.1), hφ.contDiff, hφ0,
    (hφ.deriv_pos 0).ne', by fun_prop, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun w : ℝ × ℝ => x t₀ + σ * w.1) (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_fst.const_mul σ).const_add (x t₀)
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => g w.1 + w.2 * k w.1)
        (deriv g 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + k 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      (((hd hg 0).comp_hasFDerivAt (0 : ℝ × ℝ) hasFDerivAt_fst).fun_add
        (hasFDerivAt_snd.fun_mul ((hd hk 0).comp_hasFDerivAt (0 : ℝ × ℝ)
          hasFDerivAt_fst))).congr_fderiv (by simp)
    rw [(h1.prodMk h2).fderiv]
    have hinj : Injective ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv g 0 •
        ContinuousLinearMap.fst ℝ ℝ ℝ + k 0 • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hw
      have e1 : w.1 = 0 := by simpa [hσ] using e1
      exact Prod.ext e1 (by simpa [e1, hk0] using e2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · filter_upwards [hxφ] with s hs
    rw [hs, hZ]

/-- If a function with vanishing first and second derivative at `φ 0` is `P (s ^ 2, s ^ 3)` in the
parameter `s`, then the first partial derivative of `P` vanishes at `0`. -/
theorem fderiv_eq_zero_of_eventually_eq {f φ : ℝ → ℝ} {P : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hP : ContDiff ℝ ∞ P) (h1 : deriv f (φ 0) = 0)
    (h2 : deriv (deriv f) (φ 0) = 0) (h : ∀ᶠ s in 𝓝 0, f (φ s) = P (s ^ 2, s ^ 3)) :
    fderiv ℝ P 0 (1, 0) = 0 := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hl := ((hd (contDiff_infty_iff_deriv.1 hf).2 (φ 0)).comp 0 (hd hφ 0)).fun_mul
    (hd (contDiff_infty_iff_deriv.1 hφ).2 0)
  have hG : ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ P (s ^ 2, s ^ 3) (2, 3 * s) :=
    ((hP.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply (by fun_prop)
  have hr := (hasDerivAt_id' (0 : ℝ)).fun_mul (hd hG 0)
  have he : (fun s => deriv f (φ s) * deriv φ s) =ᶠ[𝓝 0]
      fun s => s * fderiv ℝ P (s ^ 2, s ^ 3) (2, 3 * s) := by
    filter_upwards [EventuallyEq.deriv h] with s hs
    refine ((hd hf (φ s)).comp s (hd hφ s)).deriv.symm.trans (hs.trans ?_)
    refine ((hP.differentiable (by simp) (s ^ 2, s ^ 3)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_pow 2 s).prodMk (hasDerivAt_pow 3 s))).deriv.trans ?_
    rw [show ((((2 : ℕ) : ℝ) * s ^ (2 - 1), ((3 : ℕ) : ℝ) * s ^ (3 - 1)) : ℝ × ℝ) =
      s • (2, 3 * s) by ext <;> simp <;> ring, map_smul, smul_eq_mul]
  have h3 := hl.unique (hr.congr_of_eventuallyEq he)
  have h4 : ((2, 3 * 0) : ℝ × ℝ) = (2 : ℝ) • (1, 0) := by simp
  simp only [comp_apply, h1, h2, zero_mul, add_zero, one_mul, h4, map_smul, smul_eq_mul] at h3
  norm_num at h3
  exact h3

/-- **The cusps of fronts.**  Let `(x, y, z)` be a curve in space with `z' = y x'` and let `x'`
vanish at `t₀` and `y'` not.  The front `(x, z)` has a semicubical cusp at `t₀` exactly when
`x''` does not vanish there. -/
theorem isSemicubicalCusp_iff {x y z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hleg : ∀ t, deriv z t = y t * deriv x t) {t₀ : ℝ}
    (hc : deriv x t₀ = 0) (hy1 : deriv y t₀ ≠ 0) :
    IsSemicubicalCusp (fun t => (x t, z t)) t₀ ↔ deriv (deriv x) t₀ ≠ 0 := by
  refine ⟨?_, fun h => isSemicubicalCusp_of_deriv_ne_zero hx hy hz hleg hc h hy1⟩
  rintro ⟨φ, Ψ, hφ, rfl, -, hΨ, hbij, h⟩ hx2
  have hz2 : deriv (deriv z) (φ 0) = 0 := by
    rw [funext hleg]
    have h1 := ((hy.differentiable (by simp) (φ 0)).hasDerivAt.fun_mul
      ((contDiff_infty_iff_deriv.1 hx).2.differentiable (by simp) (φ 0)).hasDerivAt).deriv
    rw [h1, hc, hx2, mul_zero, mul_zero, add_zero]
  have hΨd := (hΨ.differentiable (by simp) 0).hasFDerivAt
  have e1 := fderiv_eq_zero_of_eventually_eq hx hφ (P := fun w => (Ψ w).1) hΨ.fst hc hx2
    (h.mono fun s hs => congrArg Prod.fst hs)
  have e2 := fderiv_eq_zero_of_eventually_eq hz hφ (P := fun w => (Ψ w).2) hΨ.snd
    (by rw [hleg, hc, mul_zero]) hz2 (h.mono fun s hs => congrArg Prod.snd hs)
  rw [hΨd.fst.fderiv] at e1
  rw [hΨd.snd.fderiv] at e2
  have h0 : fderiv ℝ Ψ 0 (1, 0) = 0 := Prod.ext e1 e2
  have := hbij.injective (h0.trans (map_zero _).symm)
  simp at this

end Checks.GenericFront
