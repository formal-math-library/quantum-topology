/-
Compactly supported diffeomorphisms of the plane are isotopic to the identity.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Shear
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Trapped
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.WaveMap
import Canon.Lemmas.CobordismLow.Winding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smale's theorem

A diffeomorphism `f` of the plane which is the identity outside a compact set is the end of a
smooth isotopy of diffeomorphisms with one compact support.  The velocity of the images under `f`
of the horizontal lines is `exp θ`, where `θ` vanishes outside a square.  No orbit of the fields
`exp (κ θ)`, `0 ≤ κ ≤ 1`, is trapped, so their wave maps form a path of diffeomorphisms from the
identity to `f`; two shears undo their scattering to the right of the square.

## Main results

* `BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported`: the isotopy.
-/

open Complex Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.PlaneSmale

/-- A smooth function without zeros on the plane that is one outside a square has a smooth
logarithm that vanishes there. -/
theorem exists_smoothLog {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hv0 : ∀ z, v z ≠ 0) {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → v z = 1) :
    ∃ θ : ℂ → ℂ, ContDiff ℝ ∞ θ ∧ (∀ z, exp (θ z) = v z) ∧
      ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → θ z = 0 := by
  obtain ⟨L, hL, hLe⟩ := CobordismLow.exists_continuous_lift hv.continuous hv0
  set a : ℂ := (R : ℂ) + (R : ℂ) * I with ha
  have hexp : exp (L a) = 1 := by rw [hLe, hout a (.inl (by simp [ha, le_abs_self]))]
  refine ⟨fun z => L z - L a, contDiff_iff_contDiffAt.2 fun z₀ => ?_,
    fun z => by rw [exp_sub, hexp, div_one, hLe], fun z hz => sub_eq_zero.2 ?_⟩
  · -- near a point the logarithm differs from the principal one by a constant
    have hone : v z₀ / v z₀ ∈ slitPlane := by simp [hv0 z₀]
    have hsm : ContDiffAt ℝ ∞ (fun z => log (v z / v z₀) + (L z₀ - L a)) z₀ :=
      (((contDiffAt_log hone).restrict_scalars ℝ).comp z₀
        (hv.contDiffAt.div_const _)).add contDiffAt_const
    refine hsm.congr_of_eventuallyEq ?_
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hv.continuous.div_const (v z₀)).continuousAt.eventually
        (isOpen_slitPlane.mem_nhds hone))
    filter_upwards [Metric.ball_mem_nhds z₀ he] with z hz
    have h := CobordismLow.lift_sub_eq_of_eqOn (L' := fun z => log (v z / v z₀) + L z₀)
      (convex_ball z₀ e).isPreconnected hL.continuousOn
      (((hv.continuous.div_const _).continuousOn.clog hball).add continuousOn_const)
      (fun w hw => by
        rw [exp_add, exp_log (slitPlane_ne_zero (hball w hw)), hLe, hLe,
          div_mul_cancel₀ _ (hv0 z₀)])
      hz (Metric.mem_ball_self he)
    simp [hv0 z₀] at h
    linear_combination h
  · -- on each of the four half-planes the logarithm is constant
    have key : ∀ s : Set ℂ, Convex ℝ s → (∀ w ∈ s, R ≤ |w.re| ∨ R ≤ |w.im|) → ∀ x ∈ s, ∀ y ∈ s,
        L x = L y := fun s hs hsub x hx y hy => by
      have := CobordismLow.lift_sub_eq_of_eqOn (L' := fun _ => 0) hs.isPreconnected hL.continuousOn
        continuousOn_const (fun w hw => by rw [exp_zero, hLe, hout w (hsub w hw)]) hx hy
      simpa using this
    have hre : Convex ℝ {w : ℂ | R ≤ w.re} := convex_halfSpace_re_ge R
    have him : Convex ℝ {w : ℂ | R ≤ w.im} := convex_halfSpace_im_ge R
    have har : R ≤ a.re ∧ R ≤ a.im := by simp [ha]
    have top : ∀ w : ℂ, R ≤ w.im → L w = L a := fun w hw =>
      key _ him (fun u hu => .inr (le_abs.2 (.inl hu))) w hw a har.2
    have right : ∀ w : ℂ, R ≤ w.re → L w = L a := fun w hw =>
      key _ hre (fun u hu => .inl (le_abs.2 (.inl hu))) w hw a har.1
    rcases hz with hz | hz <;> rcases le_abs.1 hz with h | h
    · exact right z h
    · rw [key _ (convex_halfSpace_re_le (-R)) (fun u hu => .inl (le_abs.2 (.inr (le_neg.1 hu))))
        z (le_neg.1 h) (-(R : ℂ) + (R : ℂ) * I) (by change Complex.re _ ≤ _; simp)]
      exact top _ (by simp)
    · exact top z h
    · rw [key _ (convex_halfSpace_im_le (-R)) (fun u hu => .inr (le_abs.2 (.inr (le_neg.1 hu))))
        z (le_neg.1 h) ((R : ℂ) - (R : ℂ) * I) (by change Complex.im _ ≤ _; simp)]
      exact right _ (by simp)

/-- **Smale's theorem.** A diffeomorphism of the plane equal to the identity outside a compact
set, given with a smooth left inverse, is joined to the identity by a smooth family of
diffeomorphisms with one compact support. -/
theorem exists_isotopy_to_compactlySupported {f fi : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfi : ContDiff ℝ ∞ fi) (hl : LeftInverse fi f) {K : Set ℂ}
    (hK : IsCompact K) (hfK : ∀ z ∉ K, f z = z) :
    ∃ G Gi : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => G p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Gi p.1 p.2) ∧ (∀ t z, Gi t (G t z) = z) ∧
      (∀ t z, G t (Gi t z) = z) ∧ (∀ z, G 0 z = z) ∧ G 1 = f ∧
      ∃ L, IsCompact L ∧ ∀ t, ∀ z ∉ L, G t z = z := by
  -- a square with the support well inside
  obtain ⟨r, hr0, hr⟩ := hK.isBounded.subset_ball_lt 0 0
  have hfar : ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → f z = z ∧ fi z = z := fun z hz => by
    have hfz : f z = z := hfK z fun h => by
      have := mem_ball_zero_iff.1 (hr h)
      rcases hz with hz | hz
      · linarith [abs_re_le_norm z]
      · linarith [abs_im_le_norm z]
    exact ⟨hfz, by conv_lhs => rw [← hfz]; exact hl z⟩
  set R := r + 1 with hR
  let box : Set ℂ := Icc (-R) R ×ℂ Icc (-R) R
  have hfd : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hf.differentiable (by simp) z).hasFDerivAt
  -- the velocity of the images of the horizontal lines
  let v : ℂ → ℂ := fun z => fderiv ℝ f (fi z) 1
  have hv : ContDiff ℝ ∞ v :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp hfi).clm_apply contDiff_const
  have hv0 : ∀ z, v z ≠ 0 := fun z e => by
    have h := ((hfi.differentiable (by simp) (f (fi z))).hasFDerivAt.comp (fi z)
      (hfd (fi z))).congr_of_eventuallyEq (f₁ := id) (.of_forall fun w => (hl w).symm)
    have h1 := DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    exact one_ne_zero (h1.symm.trans ((congrArg _ e).trans (map_zero _)))
  have hv1 : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → v z = 1 := fun z hz => by
    have hev : f =ᶠ[𝓝 z] id := by
      have hopen : IsOpen {w : ℂ | r < |w.re| ∨ r < |w.im|} :=
        (isOpen_lt (continuous_const (y := r)) (continuous_abs.comp continuous_re)).union
          (isOpen_lt (continuous_const (y := r)) (continuous_abs.comp continuous_im))
      filter_upwards [hopen.mem_nhds (hz.imp (fun h => by linarith) fun h => by linarith)]
        with w hw using (hfar w (hw.imp le_of_lt le_of_lt)).1
    change fderiv ℝ f (fi z) 1 = 1
    rw [(hfar z (hz.imp (fun h => by linarith) fun h => by linarith)).2, hev.fderiv_eq, fderiv_id]
    rfl
  obtain ⟨θ, hθ, hexp, hθ0⟩ := exists_smoothLog hv hv0 hv1
  -- the fields joining the constant one to the velocity
  let κ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hκ0 : κ (0 : ℝ) = 0 := κ.zero_of_le_dist (by norm_num [Real.dist_eq, κ])
  have hκ1 : κ (1 : ℝ) = 1 := κ.one_of_mem_closedBall (by norm_num [κ])
  let W : ℝ → ℂ → ℂ := fun s z => exp ((κ s : ℝ) * θ z)
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℂ => W p.1 p.2 :=
    contDiff_exp.comp ((ofRealCLM.contDiff.comp (κ.contDiff.comp contDiff_fst)).mul
      (hθ.comp contDiff_snd))
  have hout : ∀ s z, s ∉ tsupport κ ∨ R ≤ |z.re| ∨ R ≤ |z.im| → W s z = 1 := fun s z h => by
    rcases h with h | h
    · simp [W, image_eq_zero_of_notMem_tsupport h]
    · simp [W, hθ0 z h]
  obtain ⟨Φ, hΦ, h0, hadd, hd, huniq⟩ := exists_familyFlow hW κ.hasCompactSupport hout
  have hbox : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have hslice : ∀ s, ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ s p.1 p.2 := fun s =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g, k, S, Si, hg, hk, hS, hSi, hkg, hSinv, hgt, hSt, hgfix, hSfix, hgS, hSid, hgP⟩ :=
    exists_waveMap hout hΦ h0 hadd huniq
      (fun s z => exists_orbit_notMem (θ := fun w => (κ s : ℝ) * θ w) (hslice s) (h0 s) (hadd s)
        (fun x t => hd s t x) (continuous_const.mul hθ.continuous) hbox z)
      fun s z => by
        -- backwards, the velocity is `exp (θ + π I)`
        obtain ⟨t, ht, hmem⟩ := exists_orbit_notMem (Φ := fun t w => Φ s (-t) w)
          (θ := fun w => (κ s : ℝ) * θ w + Real.pi * I)
          ((hslice s).comp (contDiff_fst.neg.prodMk contDiff_snd)) (fun x => by simp [h0])
          (fun a b x => by rw [neg_add, hadd])
          (fun x t => by
            have := (hd s (-t) x).scomp t (hasDerivAt_neg t)
            simpa [Function.comp_def, exp_add, W] using this)
          ((continuous_const.mul hθ.continuous).add continuous_const) hbox z
        exact ⟨-t, by linarith, hmem⟩
  -- at time one the wave map is the given map
  have hg1 : ∀ z, g 1 z = f z := fun z => by
    obtain ⟨t, hneg, ht⟩ : ∃ t : ℝ, (z - t).re ≤ -R ∧ r ≤ |(z - t).re| :=
      ⟨z.re + R, by simp, by simp [abs_of_pos (by linarith : 0 < R)]; linarith⟩
    have hcurve : ∀ u : ℝ, HasDerivAt (fun x : ℝ => f (z - t + x)) (W 1 (f (z - t + u))) u :=
      fun u => by
        have := (hfd (z - t + u)).comp_hasDerivAt u ((ofRealCLM.hasDerivAt (x := u)).const_add _)
        simpa [W, hκ1, hexp, v, hl (z - t + u), Function.comp_def] using this
    have := hgt 1 t (z - t)
    rw [sub_add_cancel, hgfix 1 _ (.inl hneg)] at this
    rw [this]
    simpa [(hfar _ (.inl ht)).1] using (huniq 1 _ 0 t fun u _ => hcurve u).symm
  have hP0 : (0 : ℝ) ∉ tsupport κ := by
    rw [κ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
    norm_num [κ]
  have hSP : ∀ s, s ∉ tsupport κ → ∀ z, S s z = z := fun s hs =>
    hSid s fun z _ => hgP s hs z
  obtain ⟨C, Ci, M, hC, hCi, hCinv, hCleft, hCfix, hCid, hCright⟩ :=
    exists_scatteringExtension hS hSi hSinv hSt hSfix κ.hasCompactSupport hSP R
  have hCi' : ∀ s z, C s z = z → Ci s z = z := fun s z e => by
    conv_lhs => rw [← e]
    exact (hCinv s z).1
  refine ⟨fun s z => Ci s (g s z), fun s z => k s (C s z), hCi.comp (contDiff_fst.prodMk hg),
    hk.comp (contDiff_fst.prodMk hC), fun s z => by simp [(hCinv s _).2, (hkg s z).1],
    fun s z => by simp [(hkg s _).2, (hCinv s z).1], fun z => ?_, funext fun z => ?_,
    Icc (-R) M ×ℂ Icc (-R) R, isCompact_Icc.reProdIm isCompact_Icc, fun s z hz => ?_⟩
  · simp only [hgP 0 hP0]
    exact hCi' 0 z (hCid 0 (hSP 0 hP0) z)
  · simp only [hg1]
    refine hCi' 1 _ (hCid 1 (hSid 1 fun w hw => ?_) _)
    rw [hg1, (hfar w (.inl (le_abs.2 (.inl (by linarith))))).1]
  · rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hz
    change Ci s (g s z) = z
    rcases hz with (hz | hz) | hz
    · rw [hgfix s z (.inl hz.le)]
      exact hCi' s z (hCleft s z (by linarith))
    · obtain ⟨hCS, hN⟩ := hCright s z hz.le
      rw [hgS s z hN, ← hCS]
      exact (hCinv s z).1
    · rw [hgfix s z (.inr hz.le)]
      exact hCi' s z (hCfix s z hz.le)

end BordismPresentation.PlaneSmale
