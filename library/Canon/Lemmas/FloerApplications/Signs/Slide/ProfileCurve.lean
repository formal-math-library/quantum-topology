/-
Circles with a prescribed profile over their diameter.
-/
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles over a diameter

Scaling the heights over each real `x` by `√(k x)` carries the round circle with diameter `[l, r]`
to the curve `im² = (re - l) (r - re) k (re)`.  For a positive smooth `k` the scaling is a
diffeomorphism over the interval, so under a disc the curve is a smoothly embedded circle, and
profiles that vary linearly move it by isotopy.  The thin circle of a handleslide is such a curve.

## Main results

* `FarFloer.Signs.profileMap`: the scaling of the heights.
* `FarFloer.Signs.isDisc_comp_profileMap`: composed with a disc it is a disc.
* `FarFloer.Signs.mem_range_profileCurve_iff`: the equation of the curve.
* `FarFloer.Signs.contMDiff_comp_profileCurve_family`: moving profiles give smooth families.
-/

open Set Complex FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The scaling of the heights by the square root of `k` at the abscissa. -/
def profileMap (k : ℝ → ℝ) (z : ℂ) : ℂ :=
  z.re + (z.im * √(k z.re) : ℝ) * I

/-- The abscissa is kept. -/
@[simp]
theorem profileMap_re (k : ℝ → ℝ) (z : ℂ) : (profileMap k z).re = z.re := by simp [profileMap]

/-- The height is scaled. -/
@[simp]
theorem profileMap_im (k : ℝ → ℝ) (z : ℂ) : (profileMap k z).im = z.im * √(k z.re) := by
  simp [profileMap]

/-- Where `k` is one, nothing moves. -/
theorem profileMap_of_eq_one {k : ℝ → ℝ} {z : ℂ} (h : k z.re = 1) : profileMap k z = z :=
  Complex.ext (by simp) (by simp [h])

/-- The scaling is jointly smooth where `k` is positive. -/
theorem contDiffOn_profileMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → ℝ → ℝ}
    (hk : ContDiff ℝ ∞ fun p : E × ℝ => k p.1 p.2) :
    ContDiffOn ℝ ∞ (fun p : E × ℂ => profileMap (k p.1) p.2) {p | 0 < k p.1 p.2.re} := by
  have hre : ContDiff ℝ ∞ fun p : E × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : E × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have hs : ContDiffOn ℝ ∞ (fun p : E × ℂ => √(k p.1 p.2.re)) {p | 0 < k p.1 p.2.re} :=
    (hk.comp (contDiff_fst.prodMk hre)).contDiffOn.sqrt fun p hp => ne_of_gt hp
  exact (ofRealCLM.contDiff.comp hre).contDiffOn.add
    ((ofRealCLM.contDiff.comp_contDiffOn (him.contDiffOn.mul hs)).mul contDiffOn_const)

/-- The scaling of the heights is smooth where `k` is positive. -/
theorem contDiffOn_profileMap' {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiffOn ℝ ∞ (profileMap k) {z | 0 < k z.re} :=
  (contDiffOn_profileMap (k := fun _ : ℝ => k) (hk.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn fun _ hz => hz

/-- The derivative of the scaling has the scale as determinant. -/
theorem det_fderiv_profileMap {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {z : ℂ} (hz : 0 < k z.re) :
    0 < (fderiv ℝ (profileMap k) z).det := by
  have hs : DifferentiableAt ℝ (fun x => √(k x)) z.re :=
    (hk.differentiable (by simp) z.re).sqrt hz.ne'
  have hd : HasFDerivAt (profileMap k) (ofRealCLM.comp reCLM + I • ofRealCLM.comp
      (z.im • (fderiv ℝ (fun x => √(k x)) z.re).comp reCLM + √(k z.re) • imCLM)) z := by
    have h1 := imCLM.hasFDerivAt (x := z)
    have h2 := hs.hasFDerivAt.comp z (reCLM.hasFDerivAt (x := z))
    have h := (ofRealCLM.comp reCLM).hasFDerivAt (x := z) |>.add
      ((ofRealCLM.hasFDerivAt.comp z (h1.mul h2)).const_smul I)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [profileMap, mul_comm]
  rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Real.sqrt_pos.2 hz]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ψ : ℂ → S} {O : Set ℂ}

/-- **A disc composed with the scaling is a disc**, where `k` is positive. -/
theorem isDisc_comp_profileMap (h : BP.IsDisc ψ O) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    BP.IsDisc (ψ ∘ profileMap k) ({z | 0 < k z.re} ∩ profileMap k ⁻¹' O) := by
  have hopen : IsOpen {z : ℂ | 0 < k z.re} :=
    isOpen_lt continuous_const (hk.continuous.comp continuous_re)
  refine ⟨(contDiffOn_profileMap' hk).continuousOn.isOpen_inter_preimage hopen h.isOpen,
    h.contMDiffOn.comp ((contDiffOn_profileMap' hk).contMDiffOn.mono inter_subset_left)
      fun z hz => hz.2, ?_, ?_⟩
  · intro z hz w hw he
    have he' := h.injOn hz.2 hw.2 he
    have hre : z.re = w.re := by simpa using congrArg Complex.re he'
    have him : z.im * √(k z.re) = w.im * √(k w.re) := by simpa using congrArg Complex.im he'
    rw [← hre] at him
    exact Complex.ext hre (mul_right_cancel₀ (Real.sqrt_pos.2 hz.1).ne' him)
  · rintro z ⟨hz, hzO⟩
    have hd : DifferentiableAt ℝ (profileMap k) z :=
      ((contDiffOn_profileMap' hk).differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hz)
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ profileMap k) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (profileMap k z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (profileMap k) z) :=
      mfderiv_comp z (h.mdifferentiableAt hzO) hd.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h1
    rw [h1]
    show 0 < ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (profileMap k z) : ℂ →L[ℝ] ℂ).comp
      (fderiv ℝ (profileMap k) z)).det
    exact lt_of_lt_of_eq (mul_pos (h.det_pos _ hzO) (det_fderiv_profileMap hk hz))
      (BP.det_comp _ _).symm

/-- **The equation of the curve** over a profile that is positive on the diameter. -/
theorem mem_range_profileCurve_iff {k : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hk : ∀ x ∈ Icc l r, 0 < k x) (z : ℂ) :
    z ∈ range (profileMap k ∘ roundCurve l r) ↔
      z.re ∈ Icc l r ∧ z.im ^ 2 = (z.re - l) * (r - z.re) * k z.re := by
  rw [range_comp, range_roundCurve hlr]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (w.re - l) * (w.re - r) + w.im ^ 2 = 0 := (roundForm_eq l r w).symm.trans hw
    have hwI : w.re ∈ Icc l r := ⟨by nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩
    rw [profileMap_re, profileMap_im, mul_pow, Real.sq_sqrt (hk _ hwI).le]
    exact ⟨hwI, by linear_combination (k w.re) * hw'⟩
  · rintro ⟨hzI, hz⟩
    have hs : 0 < √(k z.re) := Real.sqrt_pos.2 (hk _ hzI)
    refine ⟨⟨z.re, z.im / √(k z.re)⟩, ?_, Complex.ext (by simp) (by simp [hs.ne'])⟩
    have hne : k z.re ≠ 0 := (hk _ hzI).ne'
    show roundForm l r _ = 0
    rw [roundForm_eq]
    simp only [div_pow, Real.sq_sqrt (hk _ hzI).le]
    field_simp
    linear_combination hz

/-- A round circle scaled by a profile that is positive on its diameter lies where it is. -/
theorem range_roundCurve_subset_of_profile {k : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hk : ∀ x ∈ Icc l r, 0 < k x) (hO : range (profileMap k ∘ roundCurve l r) ⊆ O) :
    range (roundCurve l r) ⊆ {z | 0 < k z.re} ∩ profileMap k ⁻¹' O := by
  rintro _ ⟨u, rfl⟩
  refine ⟨hk _ ?_, hO ⟨u, rfl⟩⟩
  have h := (mem_range_profileCurve_iff hlr hk _).1 ⟨u, rfl⟩
  simpa using h.1

/-- A smooth family of profiles and diameters moves the curve in a smooth family under a disc. -/
theorem contMDiff_comp_profileCurve_family (h : BP.IsDisc ψ O) {a b : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => k p.1 p.2)
    (hpos : ∀ τ u, 0 < k τ (roundCurve (a τ) (b τ) u).re)
    (hin : ∀ τ, range (profileMap (k τ) ∘ roundCurve (a τ) (b τ)) ⊆ O) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => ψ (profileMap (k p.1) (roundCurve (a p.1) (b p.1) p.2)) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, (((a q.1 + b q.1) / 2 : ℝ) : ℂ) +
      (((b q.1 - a q.1) / 2 : ℝ) : ℂ) * q.2) :=
    contDiff_fst.prodMk ((ofRealCLM.contDiff.comp
      (((ha.comp contDiff_fst).add (hb.comp contDiff_fst)).div_const 2)).add
      ((ofRealCLM.contDiff.comp (((hb.comp contDiff_fst).sub (ha.comp contDiff_fst)).div_const
        2)).mul contDiff_snd))
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ∞
      fun p : ℝ × Circle => (p.1, roundCurve (a p.1) (b p.1) p.2) :=
    hg.contMDiff.comp (contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      contMDiff_snd))
  have hF := ((contDiffOn_profileMap hk).contMDiffOn.comp (hc.contMDiffOn (s := univ))
    fun p _ => hpos p.1 p.2)
  exact contMDiffOn_univ.1 (h.contMDiffOn.comp hF fun p _ => hin p.1 ⟨p.2, rfl⟩)

end FarFloer.Signs
