/-
Smooth arcs and lines in the plane are straightened by isotopies.
-/
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Flow
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Shear
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Trapped
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.WaveMap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ArcTurning
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet
import Canon.Lemmas.StableMappingClass.EarleEells.Germ

/-!
# Straightening a line

A smooth line in the plane that is horizontal at both ends is carried to the real axis by an
isotopy with compact support.  The velocity of the line has a logarithm that vanishes at both ends,
because the secants from the ends do not turn, so it extends to a field `exp θ` on the plane with
`θ` of compact support.  No orbit of the fields `exp (κ θ)`, `0 ≤ κ ≤ 1`, is trapped, and
straightening their orbits gives a family of regular functions that begins with the height and ends
with a function whose zero set is the line.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isSupportedFamily_line`: lines.
* `RefinedNotions.EmbeddedLocal.exists_isSupportedFamily_straighten`: arcs with ends on the axis.
-/

open Set Filter Function Manifold Complex Topology BordismPresentation.PlaneSmale
  FloerTheory.AbsoluteGrading FloerAnalysis.Increment Teichmuller.Umlaufsatz
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Let `H s` be a family of regular functions that begins with the height, is the height to the
left, above and below, and depends on the height alone to the right.  Then an isotopy with compact
support carries the zero set of `H 1` to the real axis. -/
theorem exists_isSupportedFamily_height {H : ℝ → ℂ → ℝ} {R : ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℂ => H p.1 p.2) (hreg : ∀ s z, fderiv ℝ (H s) z ≠ 0)
    (hH0 : ∀ z, H 0 z = z.im) (hout : ∀ s z, z.re ≤ -R ∨ R ≤ |z.im| → H s z = z.im)
    (hright : ∀ s z, R ≤ z.re → H s z = H s (R + z.im * I))
    (hpos : ∀ s y, 0 < deriv (fun y : ℝ => H s (R + y * I)) y) (hH1 : H 1 R = 0) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily univ Ψ ∧ ∀ z, (Ψ 1 z).im = 0 ↔ H 1 z = 0 := by
  let l : ℂ → ℝ := fun z => Real.smoothTransition (z.re - R)
  have hl : ContDiff ℝ ∞ l :=
    Real.smoothTransition.contDiff.comp (reCLM.contDiff.sub contDiff_const)
  have hl0 : ∀ z : ℂ, z.re ≤ R → l z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hl1 : ∀ z : ℂ, R + 1 ≤ z.re → l z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlu : ∀ z, 0 ≤ l z ∧ l z ≤ 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let G : ℝ → ℂ → ℝ := fun s z => (1 - l z) * H s z + l z * z.im
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 :=
    ((contDiff_const.sub (hl.comp contDiff_snd)).mul hH).add
      ((hl.comp contDiff_snd).mul (imCLM.contDiff.comp contDiff_snd))
  have him : ∀ s z, H s z = z.im ∨ l z = 1 → G s z = z.im := fun s z h => by
    rcases h with h | h
    · simp only [G, h]
      ring
    · simp only [G, h]
      ring
  have hGd : ∀ s z, fderiv ℝ (G s) z ≠ 0 := fun s z e => by
    rcases lt_or_ge z.re R with h | h
    · refine hreg s z ?_
      rw [← e]
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [(isOpen_lt continuous_re (continuous_const (y := R))).mem_nhds h] with w hw
      simp only [G, hl0 w (le_of_lt hw)]
      ring
    · have hy := (((hH.comp (contDiff_const.prodMk (contDiff_const.add
        (ofRealCLM.contDiff.mul contDiff_const)))).differentiable (by simp) z.im :
          DifferentiableAt ℝ (fun y : ℝ => H s (R + y * I)) z.im)).hasDerivAt
      have h1 : HasDerivAt (fun y : ℝ => G s (z.re + y * I))
          ((1 - l z) * deriv (fun y : ℝ => H s (R + y * I)) z.im + l z * 1) z.im := by
        refine ((hy.const_mul _).add ((hasDerivAt_id z.im).const_mul _)).congr_of_eventuallyEq
          (.of_forall fun y => ?_)
        have hw : H s (z.re + y * I) = H s (R + y * I) := by
          rw [hright s _ (by simpa using h)]
          simp
        simp [G, l, hw]
      have h2 : HasFDerivAt (G s) (0 : ℂ →L[ℝ] ℝ) (z.re + z.im * I) := by
        rw [re_add_im, ← e]
        exact ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
      have h3 := h2.comp_hasDerivAt z.im
        (((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ))
      have h4 := h1.unique h3
      rw [zero_apply] at h4
      have h5 := hpos s z.im
      rcases (hlu z).2.eq_or_lt with h6 | h6
      · rw [h6] at h4
        norm_num at h4
      · linarith [mul_pos (sub_pos.2 h6) h5, (hlu z).1]
  have hG1 : ∀ z, G 1 z = 0 ↔ H 1 z = 0 := fun z => by
    rcases le_total z.re R with h | h
    · simp [G, hl0 z h]
    have hm : StrictMono fun y : ℝ => H 1 (R + y * I) := strictMono_of_deriv_pos (hpos 1)
    have h0 : H 1 (R + (0 : ℝ) * I) = 0 := by simpa using hH1
    have hz := hright 1 z h
    have hl := hlu z
    rcases lt_trichotomy z.im 0 with hy | hy | hy
    · have h1 : H 1 z < 0 := by
        rw [hz, ← h0]
        exact hm hy
      have h2 := convex_Iio (0 : ℝ) h1 hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel _ _)
      exact iff_of_false (ne_of_lt h2) h1.ne
    · have h1 : H 1 z = 0 := by rw [hz, hy, h0]
      simp [G, h1, hy]
    · have h1 : 0 < H 1 z := by
        rw [hz, ← h0]
        exact hm hy
      have h2 := convex_Ioi (0 : ℝ) h1 hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel _ _)
      exact iff_of_false (ne_of_gt h2) h1.ne'
  have hG' : ContDiff ℝ ∞ fun p : ℝ × ℂ => G (1 - p.1) p.2 :=
    hG.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hfar : ∀ z ∉ Icc (-R) (R + 1) ×ℂ Icc (-R) R, ∀ s, G s z = z.im := fun z hn s => him s z <| by
    rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hn
    rcases hn with (hn | hn) | hn
    · exact Or.inl (hout s z (Or.inl hn.le))
    · exact Or.inr (hl1 z hn.le)
    · exact Or.inl (hout s z (Or.inr hn.le))
  obtain ⟨Θ, hΘ, hz⟩ := FurtherNotions.exists_isSupportedFamily_of_regular (G := fun s => G (1 - s))
    hG' isOpen_univ (isCompact_Icc.reProdIm isCompact_Icc) (subset_univ _)
    (fun t _ z hz => or_iff_not_imp_left.2 fun hn s =>
      (hfar z hn _).trans ((hfar z hn _).symm.trans hz)) fun t _ z _ _ => hGd _ z
  refine ⟨Θ, hΘ, fun z => ?_⟩
  have h := hz z
  rwa [sub_self, sub_zero, him 0 _ (Or.inl (hH0 _)), hG1] at h

section Line

variable {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hi : Injective c) (hd : ∀ t, deriv c t ≠ 0) {ε : ℝ}
  (hε : 0 < ε) (h0 : ∀ t ≤ ε, c t = c 0 + t) (h1 : ∀ t, 1 - ε ≤ t → c t = c 1 + (t - 1))

include hi hε h0 in
/-- A line does not come back to its left end. -/
theorem sub_mem_slitPlane_left {t : ℝ} (ht : 0 < t) : c t - c 0 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  have h2 := h0 (c t - c 0).re (h.1.trans hε.le)
  have h3 : c (c t - c 0).re = c t := by
    rw [h2]
    apply Complex.ext
    · simp
    · have := h.2
      simp only [sub_im] at this
      simp
      linarith
  have := hi h3
  linarith [h.1]

include hi hε h1 in
/-- A line does not come back from its right end. -/
theorem sub_mem_slitPlane_right {t : ℝ} (ht : t < 1) : c 1 - c t ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  have h2 := h1 (1 - (c 1 - c t).re) (by linarith [h.1])
  have h3 : c (1 - (c 1 - c t).re) = c t := by
    rw [h2]
    apply Complex.ext
    · simp
    · have := h.2
      simp only [sub_im] at this
      simp
      linarith
  have := hi h3
  linarith [h.1]

include hc hi hd hε h0 h1 in
/-- The velocity of a line has a smooth logarithm that vanishes near both ends. -/
theorem exists_log_velocity : ∃ θ : ℝ → ℂ, ContDiff ℝ ∞ θ ∧ (∀ t, exp (θ t) = deriv c t) ∧
    (∀ t < ε, θ t = 0) ∧ ∀ t, 1 - ε < t → θ t = 0 := by
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  have d0 : ∀ t < ε, deriv c t = 1 := fun t ht => by
    have h : c =ᶠ[𝓝 t] fun x => c 0 + x := eventually_of_mem (Iio_mem_nhds ht) fun x hx =>
      h0 x (le_of_lt hx)
    rw [h.deriv_eq]
    exact ((hasDerivAt_id t).ofReal_comp.const_add _).deriv
  have d1 : ∀ t, 1 - ε < t → deriv c t = 1 := fun t ht => by
    have h : c =ᶠ[𝓝 t] fun x => c 1 + (x - 1) := eventually_of_mem (Ioi_mem_nhds ht) fun x hx =>
      h1 x (le_of_lt hx)
    rw [h.deriv_eq]
    exact (((hasDerivAt_id t).ofReal_comp.sub_const _).const_add _).deriv
  obtain ⟨θ, hθ, he, hz⟩ := StableMappingClass.EarleEells.exists_smooth_log
    (contDiff_infty_iff_deriv.1 hc).2 hd isPreconnected_Iio (mem_Iio.2 hε) fun t ht => d0 t ht
  have hcm : ∀ s, Continuous (meanSlope c s) := fun s =>
    (continuous_meanSlope hc1).comp (continuous_const.prodMk continuous_id)
  have hscale : ∀ {r : ℝ} {w : ℂ}, 0 < r → (r : ℂ) * w ∈ slitPlane → w ∈ slitPlane :=
    fun {r w} hr h => by
      rw [mem_slitPlane_iff, re_ofReal_mul, im_ofReal_mul] at h
      exact mem_slitPlane_iff.2 (h.imp (mul_pos_iff_of_pos_left hr).1 fun h e => h (by simp [e]))
  have m0 : ∀ t ∈ uIcc (0 : ℝ) 1, meanSlope c 0 t ∈ slitPlane := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [meanSlope_self, d0 0 hε]
      exact one_mem_slitPlane
    · refine hscale h ?_
      have := sub_mul_meanSlope hc1 0 t
      rw [sub_zero] at this
      rw [this]
      exact sub_mem_slitPlane_left hi hε h0 h
  have m1 : ∀ t ∈ uIcc (0 : ℝ) 1, meanSlope c 1 t ∈ slitPlane := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rcases ht.2.eq_or_lt with rfl | h
    · rw [meanSlope_self, d1 1 (by linarith)]
      exact one_mem_slitPlane
    · rw [meanSlope_comm hc1]
      refine hscale (sub_pos.2 h) ?_
      rw [sub_mul_meanSlope hc1 t 1]
      exact sub_mem_slitPlane_right hi hε h1 h
  have hθ1 : θ 1 = 0 := by
    have h := increment_deriv_eq_secants hc1 (a := 0) (b := 1) (fun t _ => hd t) hi.injOn
    rw [increment_eq hθ.continuous.continuousOn fun t _ => he t,
      increment_eq ((hcm 0).continuousOn.clog m0) fun t ht => exp_log (slitPlane_ne_zero (m0 t ht)),
      increment_eq ((hcm 1).continuousOn.clog m1) fun t ht => exp_log (slitPlane_ne_zero (m1 t ht)),
      meanSlope_self, meanSlope_self, d0 0 hε, d1 1 (by linarith), meanSlope_comm hc1 1 0,
      hz 0 hε] at h
    simpa using h
  refine ⟨θ, hθ, he, hz, fun t ht => ?_⟩
  have : PreconnectedSpace (Ioi (1 - ε)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  exact congrFun (eq_of_forall_exp_eq_exp (f := fun s : Ioi (1 - ε) => θ s) (g := fun _ => 0)
    (hθ.continuous.comp continuous_subtype_val) continuous_const
    (fun s => by rw [he, d1 s s.2, exp_zero]) (x₀ := ⟨1, mem_Ioi.2 (by linarith)⟩) hθ1) ⟨t, ht⟩

include hc hi hd hε h0 h1 in
/-- The velocity of a line is `exp θ`, where `θ` is a smooth function on the plane that vanishes
outside a square. -/
theorem exists_log_field : ∃ (θ : ℂ → ℂ) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ θ ∧
    (∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → θ z = 0) ∧ ∀ t, exp (θ (c t)) = deriv c t := by
  obtain ⟨θ, hθ, he, hz0, hz1⟩ := exists_log_velocity hc hi hd hε h0 h1
  obtain ⟨σ, hσ, hσc⟩ := ArcInverse.exists_contDiff_leftInverse hc hi.injOn fun t _ => hd t
  obtain ⟨χ, hχ, hχs, hχU, -, W, -, hW, hχW⟩ := DiracSystem.exists_cutoff
    (A := c '' Icc ε (1 - ε)) (U := {z | z - c 0 ∈ slitPlane ∧ c 1 - z ∈ slitPlane})
    (isCompact_Icc.image hc.continuous)
    ((isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))) <| by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨sub_mem_slitPlane_left hi hε h0 (hε.trans_le ht.1),
      sub_mem_slitPlane_right hi hε h1 (ht.2.trans_lt (by linarith))⟩
  obtain ⟨R, hR, hsub⟩ := hχs.isBounded.subset_ball_lt 0 0
  refine ⟨fun z => χ z • θ (σ z), R, hR, hχ.smul (hθ.comp hσ), fun z hz => ?_, fun t => ?_⟩
  · have : z ∉ tsupport χ := fun h => by
      have := mem_ball_zero_iff.1 (hsub h)
      rcases hz with hz | hz
      · linarith [abs_re_le_norm z]
      · linarith [abs_im_le_norm z]
    simp only [image_eq_zero_of_notMem_tsupport this, zero_smul]
  · rw [← he t]
    congr 1
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [hσc t ht]
      rcases lt_or_ge t ε with h | h
      · rw [hz0 t h, smul_zero]
      rcases lt_or_ge (1 - ε) t with h' | h'
      · rw [hz1 t h', smul_zero]
      rw [hχW _ (hW ⟨t, ⟨h, h'⟩, rfl⟩), one_smul]
    · have hn : c t ∉ tsupport χ := fun h => by
        rcases not_and_or.1 ht with h' | h'
        · have := (hχU h).1
          rw [h0 t (by linarith [not_le.1 h']), add_sub_cancel_left, ofReal_mem_slitPlane] at this
          exact h' this.le
        · have := (hχU h).2
          rw [h1 t (by linarith [not_le.1 h']), sub_add_cancel_left, neg_sub,
            ← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane] at this
          linarith
      simp only [image_eq_zero_of_notMem_tsupport hn, zero_smul]
      rcases not_and_or.1 ht with h' | h'
      · exact (hz0 t (by linarith [not_le.1 h'])).symm
      · exact (hz1 t (by linarith [not_le.1 h'])).symm

include hc hi hd hε h0 h1 in
/-- A line is the zero set of the last one of a family of regular functions that begins with the
height, is the height to the left, above and below, and depends on the height alone to the right. -/
theorem exists_height (hr0 : (c 0).im = 0) : ∃ (H : ℝ → ℂ → ℝ) (R : ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => H p.1 p.2) ∧ (∀ s z, fderiv ℝ (H s) z ≠ 0) ∧
    (∀ z, H 0 z = z.im) ∧ (∀ s z, z.re ≤ -R ∨ R ≤ |z.im| → H s z = z.im) ∧
    (∀ s z, R ≤ z.re → H s z = H s (R + z.im * I)) ∧
    (∀ s y, 0 < deriv (fun y : ℝ => H s (R + y * I)) y) ∧ ∀ z, H 1 z = 0 ↔ z ∈ range c := by
  obtain ⟨θ, R, hR, hθ, hθ0, hexp⟩ := exists_log_field hc hi hd hε h0 h1
  let box : Set ℂ := Icc (-R) R ×ℂ Icc (-R) R
  have hbox : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  let κ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hκ1 : κ (1 : ℝ) = 1 := κ.one_of_mem_closedBall (by norm_num [κ])
  let W : ℝ → ℂ → ℂ := fun s z => exp ((κ s : ℝ) * θ z)
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℂ => W p.1 p.2 :=
    contDiff_exp.comp ((ofRealCLM.contDiff.comp (κ.contDiff.comp contDiff_fst)).mul
      (hθ.comp contDiff_snd))
  have hout : ∀ s z, s ∉ tsupport κ ∨ R ≤ |z.re| ∨ R ≤ |z.im| → W s z = 1 := fun s z h => by
    rcases h with h | h
    · simp [W, image_eq_zero_of_notMem_tsupport h]
    · simp [W, hθ0 z h]
  obtain ⟨Φ, hΦ, hΦ0, hadd, hΦd, huniq⟩ := exists_familyFlow hW κ.hasCompactSupport hout
  have hslice : ∀ s, ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ s p.1 p.2 := fun s =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g, k, S, Si, hg, hk, hS, hSi, hkg, hSinv, hgt, hSt, hgfix, hSfix, hgS, -, hgP⟩ :=
    exists_waveMap hout hΦ hΦ0 hadd huniq
      (fun s z => exists_orbit_notMem (θ := fun w => (κ s : ℝ) * θ w) (hslice s) (hΦ0 s) (hadd s)
        (fun x t => hΦd s t x) (continuous_const.mul hθ.continuous) hbox z)
      fun s z => by
        -- backwards, the velocity is `exp (θ + π I)`
        obtain ⟨t, ht, hmem⟩ := exists_orbit_notMem (Φ := fun t w => Φ s (-t) w)
          (θ := fun w => (κ s : ℝ) * θ w + Real.pi * I)
          ((hslice s).comp (contDiff_fst.neg.prodMk contDiff_snd)) (fun x => by simp [hΦ0])
          (fun a b x => by rw [neg_add, hadd])
          (fun x t => by
            have := (hΦd s (-t) x).scomp t (hasDerivAt_neg t)
            simpa [Function.comp_def, exp_add, W] using this)
          ((continuous_const.mul hθ.continuous).add continuous_const) hbox z
        exact ⟨-t, by linarith, hmem⟩
  have hkfix : ∀ s (z : ℂ), z.re ≤ -R ∨ R ≤ |z.im| → k s z = z := fun s z hz => by
    conv_lhs => rw [← hgfix s z hz]
    exact (hkg s z).1
  have hSit : ∀ (s t : ℝ) z, Si s (z + t) = Si s z + t := fun s t z => by
    conv_lhs => rw [← (hSinv s z).2, ← hSt, (hSinv s _).1]
  have hkR : ∀ s (z : ℂ), R ≤ z.re → k s z = Si s z := fun s z hz => by
    have h := hgS s (Si s z) (by rwa [(hSinv s z).2])
    rw [(hSinv s z).2] at h
    rw [← (hkg s (Si s z)).1, h]
  have hline : ∀ t, c t = g 1 (c 0 + t) := fun t => by
    set a := min 0 (-R - (c 0).re) with ha
    have ha0 : c a = c 0 + a := h0 a ((min_le_left _ _).trans hε.le)
    have hfix : g 1 (c a) = c a := hgfix 1 _ <| Or.inl <| by
      rw [ha0, add_re, ofReal_re]
      linarith [min_le_right 0 (-R - (c 0).re)]
    have h := hgt 1 (t - a) (c a)
    rw [hfix, ← huniq 1 c a t fun u _ => ?_, ha0] at h
    · rw [← h]
      congr 1
      push_cast
      ring
    · simp only [W, hκ1, ofReal_one, one_mul, hexp]
      exact (hc.differentiable (by simp) u).hasDerivAt
  have hHs : ∀ s, Differentiable ℝ fun z => (k s z).im := fun s =>
    imCLM.differentiable.comp
      ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
  refine ⟨fun s z => (k s z).im, R, imCLM.contDiff.comp hk, fun s z e => ?_, fun z => ?_,
    fun s z hz => congrArg im (hkfix s z hz), fun s z hz => ?_, fun s y => ?_,
    fun z => ⟨fun h => ?_, ?_⟩⟩
  · have hgs : DifferentiableAt ℝ (g s) (k s z) :=
      (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have h := ((hHs s (g s (k s z))).hasFDerivAt.comp (k s z)
      hgs.hasFDerivAt).congr_of_eventuallyEq (f₁ := im)
        (.of_forall fun w => by simp only [Function.comp_apply, (hkg s w).1])
    rw [(hkg s z).2, e, ContinuousLinearMap.zero_comp] at h
    exact one_ne_zero ((DFunLike.congr_fun (imCLM.hasFDerivAt.unique h) I).trans rfl)
  · have hP0 : (0 : ℝ) ∉ tsupport κ := by
      rw [κ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
      norm_num [κ]
    have h := (hkg 0 z).1
    rw [hgP 0 hP0] at h
    exact congrArg im h
  · have h : z = (R + z.im * I) + ((z.re - R : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    change (k s z).im = (k s (R + z.im * I)).im
    rw [hkR s z hz, hkR s _ (by simp)]
    conv_lhs => rw [h, hSit]
    simp
  · have hy : ContDiff ℝ ∞ fun y : ℝ => (R + y * I : ℂ) :=
      contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
    refine deriv_pos_of_leftInverse (g := fun y => (S s (R + y * I)).im) ((hHs s).comp
      (hy.differentiable (by simp))) ((imCLM.contDiff.comp (hS.comp (contDiff_const.prodMk
        hy))).differentiable (by simp)) (fun y => ?_) (R := R) (fun y hy => ?_) y
    · have h : (R + (k s (R + y * I)).im * I : ℂ) =
          Si s (R + y * I) + ((R - (Si s (R + y * I)).re : ℝ) : ℂ) := by
        rw [hkR s _ (by simp)]
        apply Complex.ext <;> simp
      change (S s (R + (k s (R + y * I)).im * I)).im = y
      rw [h, hSt, (hSinv s _).2]
      simp
    · exact (congrArg im (hkfix s (R + y * I) (Or.inr (by simpa using hy)))).trans (by simp)
  · refine ⟨(k 1 z).re - (c 0).re, ?_⟩
    rw [hline, ← (hkg 1 z).2]
    congr 1
    apply Complex.ext
    · simp [(hkg 1 z).2]
    · simp [hr0, h, (hkg 1 z).2]
  · rintro ⟨t, rfl⟩
    change (k 1 (c t)).im = 0
    rw [hline, (hkg 1 _).1]
    simp [hr0]

include hc hi hd hε h0 h1 in
/-- **Smooth lines in the plane are straightened.** -/
theorem exists_isSupportedFamily_line (hr0 : (c 0).im = 0) (hr1 : (c 1).im = 0) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily univ Ψ ∧ ∀ z, (Ψ 1 z).im = 0 ↔ z ∈ range c := by
  obtain ⟨H, R, hH, hreg, hH0, hout, hright, hpos, hH1⟩ := exists_height hc hi hd hε h0 h1 hr0
  obtain ⟨Ψ, hΨ, h⟩ := exists_isSupportedFamily_height hH hreg hH0 hout hright hpos <| by
    set t := 1 + max 0 (R - (c 1).re) with ht
    have hct : c t = c 1 + (t - 1) := h1 t (by linarith [le_max_left 0 (R - (c 1).re)])
    have him : (c t).im = 0 := by simp [hct, hr1]
    have h2 := hright 1 (c t) (by
      rw [hct]
      simp only [add_re, sub_re, ofReal_re, one_re]
      linarith [le_max_right 0 (R - (c 1).re)])
    rw [(hH1 _).2 ⟨t, rfl⟩, him, ofReal_zero, zero_mul, add_zero] at h2
    exact h2.symm
  exact ⟨Ψ, hΨ, fun z => (h z).trans (hH1 z)⟩

end Line

/-- The real part of a regular arc of the axis that begins to the right grows. -/
theorem deriv_re_pos {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 < δ)
    (hi : InjOn u (Icc 0 δ)) (hd : ∀ t ∈ Icc 0 δ, deriv u t ≠ 0)
    (hr : ∀ t ∈ Icc 0 δ, (u t).im = 0) (h0 : (u 0).re < (u δ).re) :
    StrictMonoOn (fun t => (u t).re) (Icc 0 δ) ∧ ∀ t ∈ Icc 0 δ, 0 < (deriv u t).re := by
  have hmono : StrictMonoOn (fun t => (u t).re) (Icc 0 δ) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hδ.le h0.le
      (continuous_re.comp hu.continuous).continuousOn fun s hs t ht h =>
        hi hs ht (Complex.ext h ((hr s hs).trans (hr t ht).symm))
  refine ⟨hmono, fun t ht => ?_⟩
  have hdu : HasDerivWithinAt u (deriv u t) (Icc 0 δ) t :=
    (hu.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
  have hre : HasDerivWithinAt (fun t => (u t).re) (deriv u t).re (Icc 0 δ) t :=
    reCLM.hasFDerivAt.comp_hasDerivWithinAt t hdu
  have him : HasDerivWithinAt (fun t => (u t).im) (deriv u t).im (Icc 0 δ) t :=
    imCLM.hasFDerivAt.comp_hasDerivWithinAt t hdu
  have hU := uniqueDiffOn_Icc hδ t ht
  have h1 : (deriv u t).im = 0 :=
    hU.eq_deriv _ (him.congr (fun s hs => (hr s hs).symm) (hr t ht).symm)
      (hasDerivWithinAt_const t _ 0)
  refine lt_of_le_of_ne ?_ fun e => hd t ht (Complex.ext e.symm h1)
  rw [← hre.derivWithin hU]
  exact hmono.monotoneOn.derivWithin_nonneg

/-- An arc that begins on the axis is continued to the left along the axis. -/
theorem exists_straight_start {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS0 : S ⊆ Ici 0) (hSδ : Icc 0 δ ⊆ S) (hi : InjOn u S) (hd : ∀ t ∈ S, deriv u t ≠ 0)
    (hr : ∀ t ∈ Icc 0 δ, (u t).im = 0)
    (hout : ∀ t ∈ S, 0 < t → (u t).im = 0 → (u 0).re < (u t).re) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, δ ≤ t → c t = u t) ∧ InjOn c (S ∪ Iic 0) ∧
      (∀ t ∈ S ∪ Iic 0, deriv c t ≠ 0) ∧ (c 0).im = 0 ∧ (∃ ε > 0, ∀ t ≤ ε, c t = c 0 + t) ∧
      c '' (S ∪ Iic 0) = u '' S ∪ {z | z.im = 0 ∧ z.re ≤ (u 0).re} := by
  have hδI : δ ∈ Icc 0 δ := right_mem_Icc.2 hδ.le
  obtain ⟨hmono, hpos⟩ := deriv_re_pos hu hδ (hi.mono hSδ) (fun t ht => hd t (hSδ ht)) hr
    (hout δ (hSδ hδI) hδ (hr δ hδI))
  let l : ℝ → ℝ := fun t => Real.smoothTransition (3 * t / δ - 1)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  have hl0 : ∀ t ≤ δ / 3, l t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_nonpos, div_le_one hδ]
    linarith
  have hl1 : ∀ t, 2 * δ / 3 ≤ t → l t = 1 := fun t ht => Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  have hlm : Monotone l := Real.smoothTransition.monotone.comp fun s t h => by
    gcongr
  let c : ℝ → ℂ := fun t => l t * u t + (1 - l t) * ((u 0).re - δ + t)
  have hlC : ContDiff ℝ ∞ fun t => (l t : ℂ) := ofRealCLM.contDiff.comp hl
  have hc : ContDiff ℝ ∞ c :=
    (hlC.mul hu).add ((contDiff_const.sub hlC).mul (contDiff_const.add ofRealCLM.contDiff))
  have hcu' : ∀ t, 2 * δ / 3 ≤ t → c t = u t := fun t ht => by
    simp [c, hl1 t ht]
  have hcu : ∀ t, δ ≤ t → c t = u t := fun t ht => hcu' t (by linarith)
  have hc0 : ∀ t ≤ δ / 3, c t = (u 0).re - δ + t := fun t ht => by
    simp [c, hl0 t ht]
  have him : ∀ t ≤ δ, (c t).im = 0 := fun t ht => by
    rcases le_total t 0 with h | h
    · rw [hc0 t (by linarith)]
      simp
    · simp [c, hr t ⟨h, ht⟩]
  have hcd : ∀ t ≤ δ, 0 < (deriv c t).re := fun t ht => by
    rcases lt_or_ge t (δ / 3) with h | h
    · have h1 : c =ᶠ[𝓝 t] fun t => (u 0).re - δ + t := eventually_of_mem (Iio_mem_nhds h)
        fun x hx => hc0 x (le_of_lt hx)
      have h2 : deriv (fun t : ℝ => ((u 0).re - δ + t : ℂ)) t = 1 :=
        ((hasDerivAt_id t).ofReal_comp.const_add _).deriv
      rw [h1.deriv_eq, h2, one_re]
      exact one_pos
    · have ht0 : t ∈ Icc 0 δ := ⟨by linarith, ht⟩
      have h1 := (hl.differentiable (by simp) t).hasDerivAt
      have h2 := ((h1.ofReal_comp.mul (hu.differentiable (by simp) t).hasDerivAt).add
        ((h1.ofReal_comp.const_sub 1).mul
          ((hasDerivAt_id t).ofReal_comp.const_add ((u 0).re - δ : ℂ)))).deriv
      have h3 : deriv c t = _ := h2
      rw [h3]
      have h4 := hmono.monotoneOn (left_mem_Icc.2 hδ.le) ht0 ht0.1
      have h5 := mul_nonneg (hlm.deriv_nonneg (x := t)) (sub_nonneg.2 h4)
      have h6 := hpos t ht0
      have h7 := convex_Ioi (0 : ℝ) h6 (mem_Ioi.2 one_pos) (Real.smoothTransition.nonneg _)
        (sub_nonneg.2 (Real.smoothTransition.le_one (3 * t / δ - 1))) (add_sub_cancel _ _)
      have h8 := mul_nonneg (hlm.deriv_nonneg (x := t)) (sub_nonneg.2 ht)
      simp only [smul_eq_mul, mem_Ioi] at h7
      simp only [add_re, re_ofReal_mul, neg_mul, neg_re, sub_re, ofReal_re, id_eq, ofReal_one,
        mul_one, one_re]
      linarith
  have hcm : StrictMonoOn (fun t => (c t).re) (Iic δ) :=
    strictMonoOn_of_deriv_pos (convex_Iic δ) (continuous_re.comp hc.continuous).continuousOn
      fun t ht => by
        have h : HasDerivAt (fun t => (c t).re) (deriv c t).re t :=
          reCLM.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt
        rw [h.deriv]
        exact hcd t (mem_Iic.1 (interior_subset ht))
  have hivt : ∀ z : ℂ, z.im = 0 → z.re ≤ (u δ).re → ∃ t ≤ δ, c t = z := fun z hz hz' => by
    set a := min 0 (z.re - (c 0).re) with ha
    have hca : (c a).re ≤ z.re := by
      rw [hc0 a ((min_le_left _ _).trans (by positivity))]
      have h1 := congrArg re (hc0 0 (by positivity))
      simp only [add_re, sub_re, ofReal_re, ofReal_zero, add_zero] at h1 ⊢
      linarith [min_le_right 0 (z.re - (c 0).re)]
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc ((min_le_left _ _).trans hδ.le : a ≤ δ)
      (continuous_re.comp hc.continuous).continuousOn ⟨hca, by rwa [comp_apply, hcu δ le_rfl]⟩
    exact ⟨t, ht.2, Complex.ext h ((him t ht.2).trans hz.symm)⟩
  have hivt' : ∀ z : ℂ, z.im = 0 → z.re ≤ (u δ).re → (u 0).re ≤ z.re → ∃ t ∈ Icc 0 δ, u t = z :=
    fun z hz hz' hz0 => by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc hδ.le
      (continuous_re.comp hu.continuous).continuousOn ⟨hz0, hz'⟩
    exact ⟨t, ht, Complex.ext h ((hr t ht).trans hz.symm)⟩
  have hS : ∀ t ∈ S ∪ Iic 0, δ ≤ t → t ∈ S := fun t ht h =>
    ht.resolve_right fun h' => by linarith [mem_Iic.1 h']
  refine ⟨c, hc, hcu, ?_, ?_, him 0 hδ.le, ⟨δ / 3, by positivity, fun t ht => ?_⟩, ?_⟩
  · have key : ∀ s ∈ S ∪ Iic 0, ∀ t ∈ S ∪ Iic 0, s ≤ t → c s = c t → s = t := by
      intro s hs t ht hst e
      rcases le_or_gt t δ with h | h
      · exact hcm.injOn (hst.trans h) h (congrArg re e)
      have htS := hS t ht h.le
      rw [hcu t h.le] at e
      rcases le_or_gt δ s with h' | h'
      · exact hi (hS s hs h') htS ((hcu s h').symm.trans e)
      have h1 : (u t).im = 0 := by rw [← e, him s h'.le]
      have h2 := hcm h'.le (mem_Iic.2 le_rfl) h'
      simp only [e, hcu δ le_rfl] at h2
      obtain ⟨r, hr, hru⟩ := hivt' (u t) h1 h2.le (hout t htS (hδ.trans h) h1).le
      rw [← hi (hSδ hr) htS hru] at h
      exact absurd hr.2 (not_le.2 h)
    exact fun s hs t ht e => (le_total s t).elim (fun h => key s hs t ht h e)
      fun h => (key t ht s hs h e.symm).symm
  · intro t ht e
    rcases le_total t δ with h | h
    · exact (hcd t h).ne' (by rw [e, zero_re])
    · refine hd t (hS t ht h) ?_
      rw [← e]
      exact EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds (by linarith : 2 * δ / 3 < t))
        fun s hs => (hcu' s (le_of_lt hs)).symm)
  · rw [hc0 t ht, hc0 0 (by positivity)]
    simp
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total δ t with h | h
      · exact Or.inl ⟨t, hS t ht h, (hcu t h).symm⟩
      · rcases le_total (c t).re (u 0).re with h' | h'
        · exact Or.inr ⟨him t h, h'⟩
        · obtain ⟨r, hr, hru⟩ := hivt' (c t) (him t h) (by
            rw [← hcu δ le_rfl]
            exact hcm.monotoneOn h (mem_Iic.2 le_rfl) h) h'
          exact Or.inl ⟨r, hSδ hr, hru⟩
    · intro hz
      by_cases h : ∃ t ∈ S, δ ≤ t ∧ u t = z
      · obtain ⟨t, ht, h, rfl⟩ := h
        exact ⟨t, Or.inl ht, hcu t h⟩
      have h1 : z.im = 0 ∧ z.re ≤ (u δ).re := by
        rcases hz with ⟨t, ht, rfl⟩ | hz
        · have h2 : t ≤ δ := le_of_not_ge fun h' => h ⟨t, ht, h', rfl⟩
          exact ⟨hr t ⟨hS0 ht, h2⟩, hmono.monotoneOn ⟨hS0 ht, h2⟩ hδI h2⟩
        · exact ⟨hz.1, hz.2.trans (hmono (left_mem_Icc.2 hδ.le) hδI hδ).le⟩
      obtain ⟨t, ht, rfl⟩ := hivt z h1.1 h1.2
      exact ⟨t, (le_total t 0).elim Or.inr fun h' => Or.inl (hSδ ⟨h', ht⟩), rfl⟩

/-- **Smooth arcs of the plane are straightened.** An arc that begins and ends on the real axis and
has its other points on the axis between its ends only is carried to the axis, together with the
outer parts of the axis, by an isotopy of the plane with compact support. -/
theorem exists_isSupportedFamily_straighten {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hi : InjOn u (Icc 0 1)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → (u t).im = 0) (h01 : (u 0).re < (u 1).re)
    (hout : ∀ t ∈ Ioo (0 : ℝ) 1, (u t).im = 0 → (u t).re ∈ Ioo (u 0).re (u 1).re) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily univ Ψ ∧
      ∀ z, (Ψ 1 z).im = 0 ↔ z ∈ u '' Icc 0 1 ∨ z.im = 0 ∧ z.re ∉ Ioo (u 0).re (u 1).re := by
  set d := min δ (1 / 2) with hd'
  have hd0 : 0 < d := lt_min hδ (by norm_num)
  have hd1 : d ≤ δ := min_le_left _ _
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  obtain ⟨a, ha, hau, hai, had, ha0, ⟨ε, hε, haε⟩, hai'⟩ := exists_straight_start hu hd0
    (S := Icc 0 1) Icc_subset_Ici_self (Icc_subset_Icc_right (by linarith)) hi hd
    (fun t ht => hr t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl (ht.2.trans hd1))) (fun t ht h0 h => by
      rcases ht.2.eq_or_lt with rfl | h1
      · exact h01
      · exact (hout t ⟨h0, h1⟩ h).1)
  have hS : Icc (0 : ℝ) 1 ∪ Iic 0 = Iic 1 := by
    rw [union_comm, Iic_union_Icc_eq_Iic zero_le_one]
  rw [hS] at hai had hai'
  have hau1 : a 1 = u 1 := hau 1 (by linarith)
  have hrev : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  have hderiv : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ t, deriv (fun t => -f (1 - t)) t =
      deriv f (1 - t) := fun {f} hf t => by
    have h := ((hf.differentiable (by simp) (1 - t)).hasDerivAt.scomp t
      ((hasDerivAt_id t).const_sub 1)).neg
    simpa [Function.comp_def] using h.deriv
  obtain ⟨b, hb, hbv, hbi, hbd, hb0, ⟨ε', hε', hbε⟩, hbi'⟩ := exists_straight_start
    (u := fun t => -a (1 - t)) (ha.comp hrev).neg hd0 (S := Ici 0) subset_rfl Icc_subset_Ici_self
    (fun s hs t ht h => by
      have := hai (mem_Iic.2 (sub_le_self 1 hs)) (mem_Iic.2 (sub_le_self 1 ht)) (neg_injective h)
      linarith)
    (fun t ht => by
      rw [hderiv ha]
      exact had _ (mem_Iic.2 (sub_le_self 1 ht)))
    (fun t ht => by
      rw [neg_im, neg_eq_zero, hau _ (by linarith [ht.2])]
      exact hr _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ (Or.inr (by linarith [ht.2])))
    (fun t ht h0 h => by
      rw [neg_im, neg_eq_zero] at h
      rw [sub_zero, neg_re, neg_re, neg_lt_neg_iff, hau1]
      have h1 := hai'.subset ⟨1 - t, mem_Iic.2 (by linarith), rfl⟩
      rcases h1 with ⟨s, hs, hsu⟩ | h1
      · rw [← hsu] at h ⊢
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact h01
        rcases hs.2.eq_or_lt with rfl | hs1
        · have := hai (mem_Iic.2 le_rfl) (mem_Iic.2 (by linarith)) (hau1.trans hsu)
          linarith
        · exact (hout s ⟨hs0, hs1⟩ h).2
      · exact h1.2.trans_lt h01)
  rw [union_comm, Iic_union_Ici] at hbi hbd hbi'
  have hca : ∀ t ≤ 1 - d, -b (1 - t) = a t := fun t ht => by
    rw [hbv _ (by linarith)]
    simp
  obtain ⟨Ψ, hΨ, h⟩ := exists_isSupportedFamily_line (c := fun t => -b (1 - t)) (hb.comp hrev).neg
    (fun s t h => by
      have := hbi (mem_univ _) (mem_univ _) (neg_injective h)
      linarith)
    (fun t => by
      rw [hderiv hb]
      exact hbd _ (mem_univ _))
    (ε := min (min ε (1 - d)) ε') (lt_min (lt_min hε (by linarith)) hε')
    (fun t ht => by
      rw [hca t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))), hca 0 (by linarith),
        haε t (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))])
    (fun t ht => by
      rw [hbε _ (by linarith [min_le_right (min ε (1 - d)) ε']), sub_self]
      push_cast
      ring)
    (by rw [hca 0 (by linarith), ha0])
    (by rw [sub_self, neg_im, hb0, neg_zero])
  refine ⟨Ψ, hΨ, fun z => (h z).trans ?_⟩
  have h1 : z ∈ range (fun t => -b (1 - t)) ↔ -z ∈ b '' univ :=
    ⟨fun ⟨t, ht⟩ => ⟨1 - t, mem_univ _, by rw [← ht, neg_neg]⟩,
      fun ⟨t, _, ht⟩ => ⟨1 - t, by simp [ht]⟩⟩
  have h2 : -z ∈ (fun t => -a (1 - t)) '' Ici 0 ↔ z ∈ a '' Iic 1 :=
    ⟨fun ⟨t, ht, h⟩ => ⟨1 - t, mem_Iic.2 (sub_le_self 1 ht), neg_injective h⟩,
      fun ⟨t, ht, h⟩ => ⟨1 - t, mem_Ici.2 (sub_nonneg.2 ht), by simp [h]⟩⟩
  rw [h1, hbi', mem_union, h2, hai', mem_union, or_assoc]
  refine or_congr_right ?_
  simp only [mem_ofPred_eq, mem_Ioo, not_and_or, not_lt, neg_im, neg_eq_zero, neg_re, sub_zero,
    hau1, neg_le_neg_iff]
  tauto

end RefinedNotions.EmbeddedLocal
