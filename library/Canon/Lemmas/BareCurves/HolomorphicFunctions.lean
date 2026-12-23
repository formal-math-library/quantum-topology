/-
Holomorphic functions on a compact surface with boundary.
-/
import Canon.Lemmas.BareCurves.NonnegForms
import Canon.Lemmas.Manifold.MFDerivZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Holomorphic functions on a compact surface

Maximum principles for holomorphic functions on a compact surface with boundary. Each of them is
Stokes' theorem for a one-form `κ · df`, where `κ` is a function of `f`.

## Main definition

* `BareCurves.IsHolomorphicFunction`: the smooth holomorphic functions on a surface.

## Main results

* `BareCurves.eq_of_im_eq_zero`: functions that are real along the boundary are locally constant.
* `BareCurves.norm_le_or_eq`: the maximum principle.
* `BareCurves.norm_mem_Icc_or_eq_of_forall`: functions without zeros that are holomorphic outside
  an annulus and along the boundary on its circles, or real.
* `BareCurves.eq_of_norm_eq`: functions without zeros that are along the boundary on one circle, or
  real.
-/

open Complex Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

omit [BorderedRiemannSurface S] in
/-- The derivatives of a function of a map. -/
theorem partialDeriv_comp_fderiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : V → W} {f : S → V} {p : S}
    (hA : DifferentiableAt ℝ A (f p)) (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f p) (j : Fin 2) :
    partialDeriv (fun p => A (f p)) j p = fderiv ℝ A (f p) (partialDeriv f j p) :=
  DFunLike.congr_fun (hA.hasFDerivAt.hasMFDerivAt.comp p hf.hasMFDerivAt).mfderiv _

/-- The function `f` is smooth and holomorphic. -/
def IsHolomorphicFunction (f : S → ℂ) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ p, partialDeriv f 0 p = I * partialDeriv f 1 p

variable {f : S → ℂ}

/-- A smooth function that is holomorphic where it has values in an open set is constant on a
component where it has such a value, if its derivative is zero at all points with these values. -/
theorem eq_of_mem_of_forall {W : Set ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (hi : ∀ q, f q ∈ W → partialDeriv f 0 q = I * partialDeriv f 1 q) (hW : IsOpen W)
    (h : ∀ q, f q ∈ W → partialDeriv f 1 q = 0) {p : S} (hp : f p ∈ W) :
    ∀ q ∈ connectedComponent p, f q = f p := by
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (h0 : T (EuclideanSpace.single 0 1) = 0)
      (h1 : T (EuclideanSpace.single 1 1) = 0) : T = 0 := ContinuousLinearMap.ext fun v => by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [hv]
    simp [h0, h1]
  have h1 : ∀ q ∈ f ⁻¹' W, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f q = 0 := fun q hq =>
    key _ ((hi q hq).trans (by rw [h q hq, mul_zero])) (h q hq)
  have h2 : IsClopen {q | f q = f p} := ⟨isClosed_eq hf.continuous continuous_const,
    isOpen_iff_eventually.2 fun q hq => (eventually_eq_of_mfderiv_eq_zero
      (hW.preimage hf.continuous) (fun y _ => hf.mdifferentiable (by simp) y) h1
      (show f q ∈ W from (show f q = f p from hq) ▸ hp)).mono fun x hx => hx.trans hq⟩
  exact fun q hq => h2.connectedComponent_subset rfl hq

/-- A holomorphic function is constant on a component where it has a value in an open set, if its
derivative is zero at all points with values in this set. -/
theorem IsHolomorphicFunction.eq_of_mem (hf : IsHolomorphicFunction f) {W : Set ℂ}
    (hW : IsOpen W) (h : ∀ q, f q ∈ W → partialDeriv f 1 q = 0) {p : S} (hp : f p ∈ W) :
    ∀ q ∈ connectedComponent p, f q = f p :=
  eq_of_mem_of_forall hf.1 (fun q _ => hf.2 q) hW h hp

omit [BorderedRiemannSurface S] in
theorem contMDiff_im (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => (f p).im := imCLM.contDiff.contMDiff.comp hf

omit [BorderedRiemannSurface S] in
theorem partialDeriv_im (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) (j : Fin 2) (p : S) :
    partialDeriv (fun p => (f p).im) j p = (partialDeriv f j p).im :=
  (partialDeriv_comp_fderiv imCLM.differentiableAt (hf.mdifferentiableAt (by simp)) j).trans
    (by rw [imCLM.fderiv]; rfl)

variable [CompactSpace S]

/-- The derivative of a holomorphic function is zero if along the boundary its imaginary part is
constant, or its values are on a parabola. -/
theorem IsHolomorphicFunction.partialDeriv_eq_zero (hf : IsHolomorphicFunction f) (k m : ℝ)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = (f p).im) ∨
      (f p).re + k * (f p).im ^ 2 = m) (p : S) : partialDeriv f 1 p = 0 := by
  have hd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p := hf.1.mdifferentiableAt (by simp)
  let A : ℂ → ℝ →L[ℝ] ℝ := fun z => (z.re + k * z.im ^ 2 - m) • ContinuousLinearMap.id ℝ ℝ
  have hA (z : ℂ) : HasFDerivAt A
      ((reCLM + (2 * k * z.im) • imCLM).smulRight (ContinuousLinearMap.id ℝ ℝ)) z := by
    have h1 : HasFDerivAt (fun z : ℂ => z.re + k * z.im ^ 2 - m)
        (reCLM + (2 * k * z.im) • imCLM) z := by
      refine ((reCLM.hasFDerivAt.add ((imCLM.hasFDerivAt.pow 2).const_mul k)).sub_const
        m).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
      ring
    exact h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hAs : ContDiff ℝ ∞ A := ((reCLM.contDiff.add (contDiff_const.mul
    (imCLM.contDiff.pow 2))).sub contDiff_const).smul contDiff_const
  have hκ (i j : Fin 2) (p : S) : partialDeriv (fun p => A (f p)) j p
      (partialDeriv (fun p => (f p).im) i p) =
        ((partialDeriv f j p).re + 2 * k * (f p).im * (partialDeriv f j p).im) *
          (partialDeriv f i p).im := by
    rw [partialDeriv_comp_fderiv (hA _).differentiableAt (hd p), (hA _).fderiv,
      partialDeriv_im hf.1]
    simp
  have h1 (p : S) : partialDeriv (fun p => A (f p)) 1 p (partialDeriv (fun p => (f p).im) 0 p) -
      partialDeriv (fun p => A (f p)) 0 p (partialDeriv (fun p => (f p).im) 1 p) =
        normSq (partialDeriv f 1 p) := by
    rw [hκ, hκ, hf.2, normSq_apply]
    simp
    ring
  have h2 := wedge_eq_zero_of_nonneg (f := fun p => (f p).im) (κ := fun p => A (f p))
    (contMDiff_im hf.1) (hAs.contMDiff.comp hf.1) (fun p hp => ?_)
    (fun p => (h1 p).symm ▸ normSq_nonneg _) p
  · exact normSq_eq_zero.1 ((h1 p).symm.trans (sub_eq_zero.2 h2))
  · rcases hb p hp with h3 | h3
    · rw [partialDeriv_one_eq_zero hp ((contMDiff_im hf.1).mdifferentiableAt (by simp)) h3,
        map_zero]
    · simp [A, h3]

/-- **A holomorphic function that is real along the boundary** is locally constant. -/
theorem eq_of_im_eq_zero {f : S → ℂ} (hf : IsHolomorphicFunction f)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0) (p : S) : ∀ q ∈ connectedComponent p, f q = f p :=
  hf.eq_of_mem isOpen_univ (fun q _ => hf.partialDeriv_eq_zero 0 0 (fun p hp => .inl (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hb q hq, hb p hp])) q) (mem_univ _)

/-- The derivative of a function `f` is zero where the derivative of `s * G s` at `|f|²` is not, if
this derivative is nowhere negative, `f` is holomorphic unless `G` and its derivative are zero at
`|f|²`, and along the boundary `f` is real or `G (|f|²)` is zero. The one-form is
`G (|f|²) (x dy - y dx)` for `f = x + i y`. -/
theorem eq_zero_of_radial (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {G : ℝ → ℝ}
    (hi : ∀ p, partialDeriv f 0 p = I * partialDeriv f 1 p ∨
      G (normSq (f p)) = 0 ∧ deriv G (normSq (f p)) = 0)
    (hG : ∀ p, ContDiffAt ℝ ∞ G (normSq (f p)))
    (hG0 : ∀ p, 0 ≤ deriv G (normSq (f p)) * normSq (f p) + G (normSq (f p)))
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, G (normSq (f p)) = 0 ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0) (p : S) :
    partialDeriv f 1 p = 0 ∨ deriv G (normSq (f p)) * normSq (f p) + G (normSq (f p)) = 0 := by
  have hd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p := hf.mdifferentiableAt (by simp)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := reCLM.smulRight imCLM - imCLM.smulRight reCLM
  have hL (z v : ℂ) : L z v = z.re * v.im - z.im * v.re := rfl
  let A : ℂ → ℂ →L[ℝ] ℝ := fun z => G (normSq z) • L z
  have hN (z : ℂ) : HasFDerivAt (fun z : ℂ => normSq z)
      ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
    have h1 : (fun z : ℂ => normSq z) = fun z => z.re ^ 2 + z.im ^ 2 := by
      funext z
      rw [normSq_apply]
      ring
    rw [h1]
    refine ((reCLM.hasFDerivAt.pow 2).add (imCLM.hasFDerivAt.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hNs : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  have hA (p : S) : HasFDerivAt A (G (normSq (f p)) • L + ((deriv G (normSq (f p))) •
      ((2 * (f p).re) • reCLM + (2 * (f p).im) • imCLM)).smulRight (L (f p))) (f p) :=
    (((hG p).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt (f p) (hN (f p))).smul
      L.hasFDerivAt
  have hAs (p : S) : ContDiffAt ℝ ∞ A (f p) :=
    ((hG p).comp (f p) hNs.contDiffAt).smul L.contDiff.contDiffAt
  have hκ (j : Fin 2) (p : S) (v : ℂ) : partialDeriv (fun p => A (f p)) j p v =
      G (normSq (f p)) * L (partialDeriv f j p) v + deriv G (normSq (f p)) *
        (2 * (f p).re * (partialDeriv f j p).re + 2 * (f p).im * (partialDeriv f j p).im) *
          L (f p) v := by
    rw [partialDeriv_comp_fderiv (hA p).differentiableAt (hd p), (hA p).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply]
  have h1 (p : S) : partialDeriv (fun p => A (f p)) 1 p (partialDeriv f 0 p) -
      partialDeriv (fun p => A (f p)) 0 p (partialDeriv f 1 p) =
        2 * (deriv G (normSq (f p)) * normSq (f p) + G (normSq (f p))) *
          normSq (partialDeriv f 1 p) := by
    rcases hi p with h | ⟨h, h'⟩
    · simp only [hκ, hL, h, normSq_apply, mul_re, mul_im, I_re, I_im]
      ring
    · simp only [hκ, h, h']
      ring
  have h2 := wedge_eq_zero_of_nonneg (f := f) (κ := fun p => A (f p)) hf
    (fun p => (hAs p).contMDiffAt.comp p (hf p)) (fun p hp => ?_)
    (fun p => (h1 p).symm ▸ mul_nonneg (mul_nonneg zero_le_two (hG0 p)) (normSq_nonneg _)) p
  · have h3 := (h1 p).symm.trans (sub_eq_zero.2 h2)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact .inr ((mul_eq_zero.1 h4).resolve_left two_ne_zero)
    · exact .inl (normSq_eq_zero.1 h4)
  · rcases hb p hp with h3 | h3
    · simp [A, h3]
    · have h4 := h3.self_of_nhdsWithin hp
      have h5 : (partialDeriv f 1 p).im = 0 := by
        rw [← partialDeriv_im hf]
        exact partialDeriv_one_eq_zero hp ((contMDiff_im hf).mdifferentiableAt (by simp))
          (h3.mono fun q hq => hq.trans h4.symm)
      simp [A, hL, h4, h5]

private theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- **The maximum principle.** -/
theorem norm_le_or_eq {f : S → ℂ} (hf : IsHolomorphicFunction f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ ≤ M) (p : S) :
    ‖f p‖ ≤ M ∨ ∀ q ∈ connectedComponent p, f q = f p := by
  have hG (s : ℝ) : HasDerivAt (fun s => expNegInvGlue (s - M ^ 2))
      ((s - M ^ 2)⁻¹ ^ 2 * expNegInvGlue (s - M ^ 2)) s :=
    (hasDerivAt_expNegInvGlue _).comp_sub_const s (M ^ 2)
  have h1 (s : ℝ) : 0 ≤ (s - M ^ 2)⁻¹ ^ 2 * expNegInvGlue (s - M ^ 2) :=
    mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have h2 := eq_zero_of_radial hf.1 (fun p => .inl (hf.2 p))
    (G := fun s => expNegInvGlue (s - M ^ 2))
    (fun p => (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)
    (fun p => by
      rw [(hG _).deriv]
      exact add_nonneg (mul_nonneg (h1 _) (normSq_nonneg _)) (expNegInvGlue.nonneg _))
    fun p hp => .inl (expNegInvGlue.zero_of_nonpos (by
      rw [normSq_eq_norm_sq]
      exact sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) (hb p hp) 2)))
  refine or_iff_not_imp_left.2 fun h => hf.eq_of_mem (W := {z | M < ‖z‖})
    (isOpen_lt continuous_const continuous_norm) (fun q hq => (h2 q).resolve_right ?_) (not_le.1 h)
  rw [(hG _).deriv]
  refine (add_pos_of_nonneg_of_pos (mul_nonneg (h1 _) (normSq_nonneg _))
    (expNegInvGlue.pos_of_pos ?_)).ne'
  rw [normSq_eq_norm_sq]
  exact sub_pos.2 (pow_lt_pow_left₀ hq hM two_ne_zero)

/-- **The height of a function** without zeros that is holomorphic outside an annulus: if along the
boundary it is on the two circles or real, then it stays in the annulus. -/
theorem norm_mem_Icc_or_eq_of_forall {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : ∀ p, f p ≠ 0) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hi : ∀ p, ‖f p‖ ∉ Icc r R → partialDeriv f 0 p = I * partialDeriv f 1 p)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = R ∨ ‖f p‖ = r ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0) (p : S) :
    ‖f p‖ ∈ Icc r R ∨ ∀ q ∈ connectedComponent p, f q = f p := by
  let φ : ℝ → ℝ := fun s => expNegInvGlue (s - R ^ 2) - expNegInvGlue (r ^ 2 - s)
  let φ' : ℝ → ℝ := fun s => (s - R ^ 2)⁻¹ ^ 2 * expNegInvGlue (s - R ^ 2) +
    (r ^ 2 - s)⁻¹ ^ 2 * expNegInvGlue (r ^ 2 - s)
  have hφ (s : ℝ) : HasDerivAt φ (φ' s) s := by
    refine (((hasDerivAt_expNegInvGlue _).comp_sub_const s (R ^ 2)).sub
      ((hasDerivAt_expNegInvGlue _).comp_const_sub (r ^ 2) s)).congr_deriv ?_
    simp [φ']
  have hφ0 (s : ℝ) : 0 ≤ φ' s := add_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
    (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  have hN (p : S) : normSq (f p) ≠ 0 := fun h => h0 p (normSq_eq_zero.1 h)
  have h1 (p : S) : deriv (fun s => φ s / s) (normSq (f p)) * normSq (f p) +
      φ (normSq (f p)) / normSq (f p) = φ' (normSq (f p)) := by
    rw [((hφ _).fun_div (hasDerivAt_id' _) (hN p)).deriv]
    have := hN p
    field_simp
    ring
  have h5 (q : S) (hq : ‖f q‖ ∈ Icc r R) : φ (normSq (f q)) = 0 ∧ φ' (normSq (f q)) = 0 := by
    have h6 : ‖f q‖ ^ 2 - R ^ 2 ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hq.2 2)
    have h7 : r ^ 2 - ‖f q‖ ^ 2 ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ hr.le hq.1 2)
    simp [φ, φ', normSq_eq_norm_sq, expNegInvGlue.zero_of_nonpos h6,
      expNegInvGlue.zero_of_nonpos h7]
  have h2 := eq_zero_of_radial hf (G := fun s => φ s / s)
    (fun q => or_iff_not_imp_left.2 fun h => ?_)
    (fun p => (((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).contDiffAt).div
        contDiffAt_id (hN p)) (fun p => (h1 p).symm ▸ hφ0 _) fun p hp => ?_
  · refine or_iff_not_imp_left.2 fun h => eq_of_mem_of_forall (W := {z | ‖z‖ ∈ Icc r R}ᶜ) hf hi
      (isClosed_Icc.preimage continuous_norm).isOpen_compl
      (fun q hq => (h2 q).resolve_right ?_) h
    have h3 (s : ℝ) : 0 ≤ s⁻¹ ^ 2 * expNegInvGlue s :=
      mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
    have h4 {s : ℝ} (hs : 0 < s) : 0 < s⁻¹ ^ 2 * expNegInvGlue s :=
      mul_pos (by positivity) (expNegInvGlue.pos_of_pos hs)
    rw [h1, normSq_eq_norm_sq]
    rcases lt_or_ge ‖f q‖ r with h5 | h5
    · exact (add_pos_of_nonneg_of_pos (h3 _)
        (h4 (sub_pos.2 (pow_lt_pow_left₀ h5 (norm_nonneg _) two_ne_zero)))).ne'
    · exact (add_pos_of_pos_of_nonneg (h4 (sub_pos.2 (pow_lt_pow_left₀
        (lt_of_not_ge fun h6 => hq ⟨h5, h6⟩) (hr.le.trans hrR) two_ne_zero))) (h3 _)).ne'
  · obtain ⟨h6, h7⟩ := h5 q (not_not.1 (mt (hi q) h))
    have h8 := h1 q
    rw [h6, h7, zero_div, add_zero] at h8
    exact ⟨by rw [h6, zero_div], (mul_eq_zero.1 h8).resolve_right (hN q)⟩
  · rcases hb p hp with h4 | h4 | h4
    · exact .inl (by rw [(h5 p ⟨hrR.trans h4.ge, h4.le⟩).1, zero_div])
    · exact .inl (by rw [(h5 p ⟨h4.ge, h4.le.trans hrR⟩).1, zero_div])
    · exact .inr h4

/-- **The height of a holomorphic function** without zeros: between the circles of its boundary
values, up to the parts of the boundary where it is real. -/
theorem norm_mem_Icc_or_eq {f : S → ℂ} (hf : IsHolomorphicFunction f) (h0 : ∀ p, f p ≠ 0) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = 1 ∨ ‖f p‖ = r ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0) (p : S) :
    ‖f p‖ ∈ Icc r 1 ∨ ∀ q ∈ connectedComponent p, f q = f p :=
  norm_mem_Icc_or_eq_of_forall hf.1 h0 hr hr1 (fun p _ => hf.2 p) hb p

/-- A holomorphic function without zeros is locally constant if along the boundary it is real or on
one circle. -/
theorem eq_of_norm_eq (hf : IsHolomorphicFunction f) (h0 : ∀ p, f p ≠ 0) {c : ℝ}
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = c ∨ ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary S] p, (f q).im = 0)
    (p : S) : ∀ q ∈ connectedComponent p, f q = f p := by
  have hN (p : S) : normSq (f p) ≠ 0 := fun h => h0 p (normSq_eq_zero.1 h)
  have h1 (p : S) : deriv (fun s => (Real.log s - Real.log (c ^ 2)) / s) (normSq (f p)) *
      normSq (f p) + (Real.log (normSq (f p)) - Real.log (c ^ 2)) / normSq (f p) =
        (normSq (f p))⁻¹ := by
    rw [(((Real.hasDerivAt_log (hN p)).sub_const _).fun_div (hasDerivAt_id' _) (hN p)).deriv]
    have := hN p
    field_simp
    ring
  refine hf.eq_of_mem isOpen_univ (fun q _ => (eq_zero_of_radial hf.1 (fun p => .inl (hf.2 p))
    (G := fun s => (Real.log s - Real.log (c ^ 2)) / s) (fun p => ?_) (fun p => ?_)
      (fun p hp => (hb p hp).imp_left fun h => ?_) q).resolve_right ?_) (mem_univ _)
  · exact ((Real.contDiffAt_log.2 (hN p)).sub contDiffAt_const).div contDiffAt_id (hN p)
  · rw [h1]
    exact inv_nonneg.2 (normSq_nonneg _)
  · rw [normSq_eq_norm_sq, h, sub_self, zero_div]
  · rw [h1]
    exact inv_ne_zero (hN q)

section Operations

variable {g : S → ℂ}

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem IsHolomorphicFunction.add (hf : IsHolomorphicFunction f) (hg : IsHolomorphicFunction g) :
    IsHolomorphicFunction fun p => f p + g p := by
  refine ⟨hf.1.add hg.1, fun p => ?_⟩
  have h1 (j : Fin 2) : partialDeriv (fun p => f p + g p) j p =
      partialDeriv f j p + partialDeriv g j p :=
    DFunLike.congr_fun ((hf.1.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hg.1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
  rw [h1, h1, hf.2, hg.2, mul_add]

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem IsHolomorphicFunction.mul (hf : IsHolomorphicFunction f) (hg : IsHolomorphicFunction g) :
    IsHolomorphicFunction fun p => f p * g p := by
  refine ⟨(contDiff_fst.mul contDiff_snd).contMDiff.comp (hf.1.prodMk_space hg.1), fun p => ?_⟩
  have h1 (j : Fin 2) : partialDeriv (fun p => f p * g p) j p =
      f p * partialDeriv g j p + g p * partialDeriv f j p :=
    DFunLike.congr_fun ((hf.1.mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (hg.1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
  rw [h1, h1, hf.2, hg.2]
  ring

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- A holomorphic function of a holomorphic function. -/
theorem IsHolomorphicFunction.comp (hf : IsHolomorphicFunction f) {A : ℂ → ℂ}
    (hA : ∀ p, ContDiffAt ℂ ∞ A (f p)) : IsHolomorphicFunction fun p => A (f p) := by
  refine ⟨fun p => ((hA p).restrict_scalars ℝ).contMDiffAt.comp p (hf.1 p), fun p => ?_⟩
  have h1 := ((hA p).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have h2 := partialDeriv_comp_fderiv h1.differentiableAt (hf.1.mdifferentiableAt (by simp))
  rw [h2, h2, h1.fderiv, hf.2]
  simp [mul_assoc]

end Operations

end BareCurves
