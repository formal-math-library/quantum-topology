/-
Slab charts: from a band to an island.
-/
import Canon.Lemmas.Bordism.SlabChartPieces
import Mathlib.RingTheory.Complex

/-!
# Slab charts: from a band to an island

A band chart, read in the polar coordinates `z = exp (-(u + i t))` of the plane, is an island
chart: the half plane `u ≤ 0` becomes the outside of the open unit disc.

## Main results

* `BordismB.IsBandChart.exists_isIslandChart`: a band chart gives an island chart of the same
  part.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The real differential of a complex differentiable function with a nonzero derivative has a
positive determinant. -/
theorem det_fderiv_pos_of_hasDerivAt {φ : ℂ → ℂ} {z c : ℂ} (hφ : HasDerivAt φ c z)
    (hc : c ≠ 0) : 0 < (fderiv ℝ φ z).det := by
  have h1 : fderiv ℝ φ z =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 : (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    rw [h1]
    ext w
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h2, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

/-- A function of the strip coordinates `(t, u)` that is invariant under the deck translations
takes the same value at the coordinates of two complex numbers `u + i t` whose opposites have
the same exponential. -/
theorem apply_im_re_eq_of_exp_neg_eq {α : Type*} {F : ℝ × ℝ → α}
    (hF : ∀ (p : ℝ × ℝ) (k : ℤ), F (p + Knot.deck k) = F p) {w w' : ℂ}
    (h : Complex.exp (-w) = Complex.exp (-w')) : F (w.im, w.re) = F (w'.im, w'.re) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hw : w = w' + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : w = -(-w) := (neg_neg w).symm
    rw [h1, hn]
    push_cast
    ring
  have hp : ((w.im, w.re) : ℝ × ℝ) = (w'.im, w'.re) + Knot.deck (-n) := by
    rw [hw]
    ext <;> simp [Knot.deck]
  rw [hp, hF]

/-- Near a nonzero complex number `z₀` there is a branch `φ` of the opposite of the logarithm:
`exp (-φ z) = z` for every `z ≠ 0`, the function `φ` is smooth near `z₀` with a differential of
positive determinant at `z₀`, and `φ 0 = 0`. -/
theorem exists_neg_log_branch {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ φ : ℂ → ℂ, (∀ᶠ y in 𝓝 z₀, ContDiffAt ℝ ∞ φ y) ∧ 0 < (fderiv ℝ φ z₀).det ∧
      (∀ z : ℂ, z ≠ 0 → Complex.exp (-φ z) = z) ∧ φ 0 = 0 := by
  have hc : -z₀⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz₀)
  by_cases hz : z₀ ∈ Complex.slitPlane
  · -- the principal branch
    refine ⟨fun z => -Complex.log z, ?_, ?_, fun z hz' => ?_, ?_⟩
    · filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
      exact ((Complex.contDiffAt_log hy).neg).restrict_scalars ℝ
    · exact det_fderiv_pos_of_hasDerivAt (Complex.hasDerivAt_log hz).neg hc
    · rw [neg_neg, Complex.exp_log hz']
    · simp
  · -- the branch cut along the positive real axis
    have hz' : -z₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      rw [Complex.mem_slitPlane_iff, Complex.neg_re]
      refine Or.inl (neg_pos.2 (lt_of_le_of_ne hz.1 fun h0 => hz₀ ?_))
      exact Complex.ext h0 hz.2
    have hev : (fun z : ℂ => if z = 0 then (0 : ℂ)
        else -(Complex.log (-z) + Real.pi * Complex.I)) =ᶠ[𝓝 z₀]
        fun z => -(Complex.log (-z) + Real.pi * Complex.I) := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with z hzne
      exact if_neg hzne
    have hlog : HasDerivAt (fun z : ℂ => Complex.log (-z)) ((-z₀)⁻¹ * -1) z₀ :=
      (Complex.hasDerivAt_log hz').comp z₀ (hasDerivAt_neg z₀)
    have hder : HasDerivAt (fun z : ℂ => -(Complex.log (-z) + Real.pi * Complex.I))
        (-z₀⁻¹) z₀ := by
      have h1 := (hlog.add_const ((Real.pi : ℂ) * Complex.I)).neg
      have e : -((-z₀)⁻¹ * -1) = -z₀⁻¹ := by
        rw [inv_neg]
        ring
      rwa [e] at h1
    have hopen : ∀ᶠ y in 𝓝 z₀, y ≠ 0 ∧ -y ∈ Complex.slitPlane :=
      Filter.Eventually.and (isOpen_ne.mem_nhds hz₀)
        ((Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds hz')
    refine ⟨fun z => if z = 0 then 0 else -(Complex.log (-z) + Real.pi * Complex.I),
      ?_, ?_, fun z hzne => ?_, if_pos rfl⟩
    · filter_upwards [hopen] with y hy
      have hevy : (fun z : ℂ => if z = 0 then (0 : ℂ)
          else -(Complex.log (-z) + Real.pi * Complex.I)) =ᶠ[𝓝 y]
          fun z => -(Complex.log (-z) + Real.pi * Complex.I) := by
        filter_upwards [isOpen_ne.mem_nhds hy.1] with z hzne
        exact if_neg hzne
      have hsm : ContDiffAt ℂ ∞ (fun z : ℂ => -(Complex.log (-z) + Real.pi * Complex.I)) y :=
        (((Complex.contDiffAt_log hy.2).comp y contDiff_neg.contDiffAt).add contDiffAt_const).neg
      exact (hsm.restrict_scalars ℝ).congr_of_eventuallyEq hevy
    · exact det_fderiv_pos_of_hasDerivAt (hder.congr_of_eventuallyEq hev) hc
    · change Complex.exp (-(if z = 0 then (0 : ℂ)
        else -(Complex.log (-z) + Real.pi * Complex.I))) = z
      rw [if_neg hzne, neg_neg, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hzne),
        Complex.exp_pi_mul_I]
      ring

/-- **From a band to an island.**  A band chart, read in the polar coordinates
`z = exp (-(u + i t))` of the plane, is an island chart whose height is `c₀` outside the unit
disc. -/
theorem IsBandChart.exists_isIslandChart {W : BordismB M N} {f : W.carrier → ℝ}
    {a b c₀ c₁ : ℝ} {Q : Set W.carrier} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier}
    (h : IsBandChart W f a b c₀ c₁ Q g ψ) (hc₁ : c₁ ∉ Ioo a b) :
    ∃ (G : ℂ → ℝ) (d : ℂ → W.carrier), IsIslandChart W f a b c₀ Q G d := by
  -- the height and the chart in the polar coordinates
  let G : ℂ → ℝ := fun z =>
    if z = 0 then c₁ else g ((-Complex.log z).im, (-Complex.log z).re)
  let d : ℂ → W.carrier := fun z => ψ ((-Complex.log z).im, (-Complex.log z).re)
  have hG0 : G 0 = c₁ := if_pos rfl
  have hGne : ∀ z : ℂ, z ≠ 0 → G z = g ((-Complex.log z).im, (-Complex.log z).re) :=
    fun z hz => if_neg hz
  -- the two functions along a branch of the logarithm
  have hGbranch : ∀ (z : ℂ) (w : ℂ), z ≠ 0 → Complex.exp (-w) = z → G z = g (w.im, w.re) := by
    intro z w hz hw
    rw [hGne z hz]
    refine apply_im_re_eq_of_exp_neg_eq h.add_deck ?_
    rw [neg_neg, Complex.exp_log hz, hw]
  have hdbranch : ∀ (z : ℂ) (w : ℂ), z ≠ 0 → Complex.exp (-w) = z → d z = ψ (w.im, w.re) := by
    intro z w hz hw
    refine apply_im_re_eq_of_exp_neg_eq h.apply_add_deck ?_
    rw [neg_neg, Complex.exp_log hz, hw]
  -- the window does not contain the origin
  have hne : ∀ z : ℂ, G z ∈ Ioo a b → z ≠ 0 := by
    rintro z hz rfl
    rw [hG0] at hz
    exact hc₁ hz
  -- near the origin the height is constant
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-1) → G z = c₁ := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hG0]
    · rw [hGne z hz0]
      refine h.eq_of_ge _ ?_
      have h1 : Real.log ‖z‖ ≤ -1 := (Real.log_le_iff_le_exp (norm_pos_iff.2 hz0)).2 hz
      simp only [Complex.neg_re, Complex.log_re]
      linarith
  refine ⟨G, d, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- smoothness
    refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
    by_cases hz₀ : z₀ = 0
    · have hev : G =ᶠ[𝓝 z₀] fun _ => c₁ := by
        rw [hz₀]
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-1))] with z hz
        exact hsmall z (by simpa using hz)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · obtain ⟨φ, hφ', -, hexp, -⟩ := exists_neg_log_branch hz₀
      have hφ : ContDiffAt ℝ ∞ φ z₀ := hφ'.self_of_nhds
      have hev : G =ᶠ[𝓝 z₀] fun z => g ((φ z).im, (φ z).re) := by
        filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
        exact hGbranch z (φ z) hz (hexp z hz)
      have hpair : ContDiffAt ℝ ∞ (fun z : ℂ => ((φ z).im, (φ z).re)) z₀ :=
        (Complex.imCLM.contDiff.contDiffAt.comp z₀ hφ).prodMk
          (Complex.reCLM.contDiff.contDiffAt.comp z₀ hφ)
      exact (h.contDiff.contDiffAt.comp z₀ hpair).congr_of_eventuallyEq hev
  · -- outside the unit disc
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      linarith
    rw [hGne z hz0]
    refine h.eq_of_le _ ?_
    have h1 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz
    simp only [Complex.neg_re, Complex.log_re]
    linarith
  · -- the values
    intro z
    by_cases hz0 : z = 0
    · rw [hz0, hG0, ← h.eq_of_ge (0, 1) le_rfl]
      exact h.mem_Ioo _
    · rw [hGne z hz0]
      exact h.mem_Ioo _
  · -- the chart carries the height to the function
    intro z hz
    have hz0 := hne z hz
    rw [hGne z hz0] at hz ⊢
    exact h.apply_eq _ hz
  · -- injectivity
    intro z hz z' hz' hzz'
    have hz0 := hne z hz
    have hz0' := hne z' hz'
    have hz1 : G z ∈ Ioo a b := hz
    have hz1' : G z' ∈ Ioo a b := hz'
    rw [hGne z hz0] at hz1
    rw [hGne z' hz0'] at hz1'
    obtain ⟨k, hk⟩ := h.exists_eq_add_deck _ _ hz1 hz1' hzz'
    have hlog : -Complex.log z = -Complex.log z' + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have him := congrArg Prod.fst hk
      have hre := congrArg Prod.snd hk
      simp only [Prod.fst_add, Prod.snd_add, Knot.deck] at him hre
      apply Complex.ext
      · rw [hre]
        simp
      · rw [him]
        simp
    have hexp : Complex.exp (-(-Complex.log z)) = Complex.exp (-(-Complex.log z')) := by
      rw [hlog, neg_add, Complex.exp_add, Complex.exp_neg ((k : ℂ) * _),
        Complex.exp_int_mul_two_pi_mul_I]
      simp
    rwa [neg_neg, neg_neg, Complex.exp_log hz0, Complex.exp_log hz0'] at hexp
  · -- the image
    rw [← h.image_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : G z ∈ Ioo a b := hz
      rw [hGne z (hne z hz)] at hz1
      exact ⟨_, hz1, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp1 : g p ∈ Ioo a b := hp
      have hw : (((p.2 : ℂ) + p.1 * Complex.I).im, ((p.2 : ℂ) + p.1 * Complex.I).re) = p := by
        ext <;> simp
      refine ⟨Complex.exp (-((p.2 : ℂ) + p.1 * Complex.I)), ?_, ?_⟩
      · show G _ ∈ Ioo a b
        rw [hGbranch _ _ (Complex.exp_ne_zero _) rfl, hw]
        exact hp1
      · rw [hdbranch _ _ (Complex.exp_ne_zero _) rfl, hw]
  · -- the chart is an oriented local diffeomorphism
    intro z₀ hz
    have hz₀ := hne z₀ hz
    obtain ⟨φ, hφ, hdet, hexp, hφ0⟩ := exists_neg_log_branch hz₀
    have hdφ : d = (fun w : ℂ => ψ (w.im, w.re)) ∘ φ := by
      funext z
      by_cases hz0 : z = 0
      · show ψ ((-Complex.log z).im, (-Complex.log z).re) = ψ ((φ z).im, (φ z).re)
        rw [hz0, hφ0]
        simp
      · exact hdbranch z (φ z) hz0 (hexp z hz0)
    have hmem : g ((φ z₀).im, (φ z₀).re) ∈ Ioo a b := by
      rw [← hGbranch z₀ (φ z₀) hz₀ (hexp z₀ hz₀)]
      exact hz
    have hstrip := h.isStripDiffeoAt _ hmem
    unfold IsStripDiffeoAt at hstrip
    simp only [Complex.re_add_im] at hstrip
    rw [hdφ]
    exact IsPlaneDiffeoAt.comp hstrip hφ hdet

end BordismB
