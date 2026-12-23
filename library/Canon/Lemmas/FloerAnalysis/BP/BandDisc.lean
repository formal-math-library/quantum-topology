/-
A disc along an arc of a circle in which crossing curves are vertical lines.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Manifold.ImmersionInjOn

/-!
# Discs along an arc

An arc shorter than a circle has a thin band around it which is a positive disc on a rectangle:
the arc is the real segment, curves crossing it to its left are vertical lines, and a closed set
off the arc is missed.

## Main results

* `FloerAnalysis.BP.exists_bandDisc`: the band.
* `FloerAnalysis.BP.eventually_sidePoint_mem`: the upper half of a band is to the left of the arc.
* `FloerAnalysis.BP.exists_interpolation`: an increasing change of the time with given values.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Metric Complex

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The sign of the determinant of a map from the plane is constant near a point where it is not
zero. -/
theorem eventually_sign_det {Ψ : ℂ → S} {z₀ : ℂ}
    (hΨ : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ z) {c : ℝ}
    (hc : 0 < c * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z₀ : ℂ →L[ℝ] ℂ).det) :
    ∀ᶠ z in 𝓝 z₀, 0 < c * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z : ℂ →L[ℝ] ℂ).det := by
  set ψ := chartAt ℂ (Ψ z₀)
  have hsrc : ∀ᶠ z in 𝓝 z₀, Ψ z ∈ ψ.source :=
    hΨ.self_of_nhds.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source ℂ _))
  have key : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ z → Ψ z ∈ ψ.source → ∃ k : ℝ, 0 < k ∧
      (fderiv ℝ (ψ ∘ Ψ) z).det = k * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z : ℂ →L[ℝ] ℂ).det := by
    intro z hz hs
    refine ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (Ψ z) : ℂ →L[ℝ] ℂ).det,
      det_mfderiv_pos_of_complex ((mdifferentiable_chart (Ψ z₀)).mdifferentiableAt hs)
        ((mdifferentiable_chart (Ψ z₀)).mfderiv_injective hs), ?_⟩
    have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (Ψ z) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (Ψ z₀)) hs).mdifferentiableAt (by simp)
    have h := mfderiv_comp z hψ (hz.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact (congrArg ContinuousLinearMap.det h).trans (det_comp _ _)
  have hf : ContDiffAt ℝ ∞ (ψ ∘ Ψ) z₀ :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
      (IsManifold.chart_mem_maximalAtlas _) hsrc.self_of_nhds).comp z₀ hΨ.self_of_nhds)
  have hcont : ContinuousAt (fun z => c * (fderiv ℝ (ψ ∘ Ψ) z).det) z₀ :=
    continuousAt_const.mul
      (ContinuousLinearMap.continuous_det.continuousAt.comp (hf.continuousAt_fderiv (by simp)))
  obtain ⟨k₀, hk₀, hk₀e⟩ := key z₀ hΨ.self_of_nhds hsrc.self_of_nhds
  have hpos : 0 < c * (fderiv ℝ (ψ ∘ Ψ) z₀).det := by
    rw [hk₀e, mul_left_comm]; exact mul_pos hk₀ hc
  filter_upwards [hΨ, hsrc, hcont.eventually (eventually_gt_nhds hpos)] with z h1 h2 h3
  obtain ⟨k, hk, hke⟩ := key z h1 h2
  rw [hke, mul_left_comm] at h3
  exact pos_of_mul_pos_right h3 hk.le

/-- The point of the plane with polar coordinates `re z` and `1 / 4 + im z`. -/
def polarPoint (z : ℂ) : ℂ := ((1 / 4 + z.im : ℝ) : ℂ) * exp (z.re * I)

/-- **The band.**  Let `γ` be an embedded closed curve, `[a, b]` shorter than its period and `c i`
curves in the closed set `B` leaving it to the left at the parameters `r i`, near which they are
all of `B` and to which `B` meets the arc; let `A` be a closed set which near the arc is the
curve, and `N` a closed set off the arc.  Then a positive disc on a thin band about `[a, b]` is
`γ` on the reals, misses `N`, meets `A` in the reals and `B` in the verticals over the `r i`. -/
theorem exists_bandDisc [CompactSpace S] {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hne : ∀ s, curveVelocity γ s ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {a b : ℝ} (hab : b - a < 2 * Real.pi)
    {ι : Type*} [Finite ι] [Nonempty ι] {c : ι → ℝ → S}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (c i)) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc a b)
    (hc0 : ∀ i, c i 0 = γ (r i))
    (hcross : ∀ i, 0 < signedArea (curveVelocity γ (r i)) (curveVelocity (c i) 0))
    (hrinj : Injective r)
    {A B N : Set S} (hγA : ∀ s, γ s ∈ A) (hB : IsClosed B) (hN : IsClosed N)
    (hcB : ∀ i, ∀ᶠ t in 𝓝 0, c i t ∈ B)
    (hA : ∀ s ∈ Icc a b, ∀ δ > 0, ∀ᶠ p in 𝓝 (γ s), p ∈ A → ∃ t, |t - s| < δ ∧ p = γ t)
    (hBc : ∀ s ∈ Icc a b, γ s ∈ B → ∃ i, r i = s ∧
      ∀ δ > 0, ∀ᶠ p in 𝓝 (γ s), p ∈ B → p ∈ c i '' Ioo (-δ) δ)
    (hNγ : ∀ s ∈ Icc a b, γ s ∉ N) :
    ∃ (h : ℝ) (Ψ : ℂ → S), 0 < h ∧ IsDisc Ψ (Ioo a b ×ℂ Ioo (-h) h) ∧
      (∀ s : ℝ, Ψ s = γ s) ∧ Disjoint (Ψ '' (Ioo a b ×ℂ Ioo (-h) h)) N ∧
      ∀ z ∈ Ioo a b ×ℂ Ioo (-h) h, (Ψ z ∈ A ↔ z.im = 0) ∧ (Ψ z ∈ B ↔ ∃ i, z.re = r i) := by
  have hseg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ s = γ t → s = t := fun s hs t ht e => by
    obtain ⟨k, hk⟩ := hinj s t e
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
    · simpa [sub_eq_zero] using hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
  obtain ⟨Φ, hΦ, hΦγ, -, hΦd, hΦc⟩ := exists_collar hγ hper hne hinj hc hc0 hcross
    fun i j hij e => hij (hrinj (hseg _ (hr i) _ (hr j) (by rw [← hc0, ← hc0]; exact e)))
  set Ψ : ℂ → S := fun z => Φ (polarPoint z) with hΨ
  have hpt : ContDiff ℝ ∞ polarPoint :=
    (ofRealCLM.contDiff.comp (contDiff_const.add imCLM.contDiff)).mul
      (((ofRealCLM.comp reCLM).contDiff.mul contDiff_const).cexp)
  have hsm : ∀ z : ℂ, -(1 / 4) < z.im → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ z := fun z hz => by
    refine (hΦ.contMDiffAt (isOpen_compl_singleton.mem_nhds ?_)).comp z hpt.contMDiff.contMDiffAt
    exact mul_ne_zero (by exact_mod_cast (by linarith : (1 / 4 + z.im : ℝ) ≠ 0)) (exp_ne_zero _)
  have hreal : ∀ s : ℝ, Ψ s = γ s := fun s => by simpa [hΨ, polarPoint] using hΦγ s
  have hev : ∀ s : ℝ, ∀ᶠ z in 𝓝 (s : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ z := fun s => by
    filter_upwards [(continuous_im.tendsto (s : ℂ)).eventually
      (Ioi_mem_nhds (show -(1 / 4) < (s : ℂ).im by simp))] with z hz
    exact hsm z hz
  -- the derivative on the segment
  have hinjd : ∀ s : ℝ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (s : ℂ)) := fun s => by
    have hre : HasFDerivAt (fun z : ℂ => (z.re : ℂ)) (ofRealCLM.comp reCLM) (s : ℂ) :=
      (ofRealCLM.comp reCLM).hasFDerivAt
    have him : HasFDerivAt (fun z : ℂ => ((1 / 4 + z.im : ℝ) : ℂ)) (ofRealCLM.comp imCLM)
        (s : ℂ) :=
      ofRealCLM.hasFDerivAt.comp (s : ℂ) (imCLM.hasFDerivAt.const_add _)
    have hd := him.mul ((hre.mul_const I).cexp)
    set T := (((1 / 4 + (s : ℂ).im : ℝ) : ℂ)) • exp ((s : ℂ).re * I) • (I • ofRealCLM.comp reCLM) +
      exp ((s : ℂ).re * I) • ofRealCLM.comp imCLM with hT
    have hd' : HasFDerivAt polarPoint T (s : ℂ) := hd
    have hTinj : Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
      have h0 : exp ((s : ℂ).re * I) * ((1 / 4 : ℂ) * (v.re * I) + (v.im : ℂ)) = 0 := by
        refine Eq.trans ?_ hv
        simp [hT]
        ring
      have h1 := (mul_eq_zero.1 h0).resolve_left (exp_ne_zero _)
      simp [Complex.ext_iff] at h1
      exact Complex.ext h1.2 h1.1
    have hq : polarPoint s ∈ Metric.sphere (0 : ℂ) (1 / 4) := by
      simp [polarPoint, norm_exp_ofReal_mul_I]
    have hΦd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (polarPoint s) :=
      (hΦ.contMDiffAt (isOpen_compl_singleton.mem_nhds (ne_of_mem_of_not_mem hq (by simp)))
        ).mdifferentiableAt (by simp)
    have hcmp := mfderiv_comp (s : ℂ) hΦd' hd'.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv (f := polarPoint), hd'.fderiv] at hcmp
    show Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ polarPoint) (s : ℂ))
    rw [hcmp]
    exact (hΦd _ hq).comp hTinj
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z : ℂ →L[ℝ] ℂ).det with hD
  have hDne : ∀ s : ℝ, D s ≠ 0 := fun s h0 => by
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (s : ℂ) := ⟨_, rfl⟩
    have h1 : (LinearMap.det L.toLinearMap) ≠ 0 :=
      (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2 ⟨by rw [hL]; exact hinjd s,
        LinearMap.surjective_of_injective (f := L.toLinearMap)
          (by rw [hL]; exact hinjd s)⟩)).ne_zero
    refine h1 ?_
    show L.det = 0
    rw [hL]; exact h0
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hvert : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, Ψ (r i + t * I) = c i t := fun i => by
    filter_upwards [hΦc i] with t ht
    simpa [hΨ, polarPoint] using ht
  have hD0 : 0 < D (r i₀) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (r i₀ : ℂ) :=
      (hev (r i₀)).self_of_nhds.mdifferentiableAt (by simp)
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (r i₀ : ℂ) := ⟨_, rfl⟩
    have h1 : curveVelocity γ (r i₀) = L 1 := by
      rw [hL]
      exact (curveVelocity_congr (Eventually.of_forall fun t => (hreal t).symm)).trans
        (curveVelocity_comp (g := fun t : ℝ => (t : ℂ)) hmd ofRealCLM.hasDerivAt)
    have h2 : curveVelocity (c i₀) 0 = L I := by
      have hg : HasDerivAt (fun t : ℝ => (r i₀ : ℂ) + (t : ℂ) * I) I 0 :=
        (((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add _).congr_deriv (by simp)
      have hg0 : (fun t : ℝ => (r i₀ : ℂ) + (t : ℂ) * I) 0 = (r i₀ : ℂ) := by simp
      have h := curveVelocity_comp (g := fun t : ℝ => (r i₀ : ℂ) + (t : ℂ) * I)
        (hg0.symm ▸ hmd) hg
      rw [hL]
      exact ((curveVelocity_congr ((hvert i₀).mono fun t ht => ht.symm)).trans h).trans
        (congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ w : ℂ →L[ℝ] ℂ) I) hg0)
    have h3 := hcross i₀
    rw [h1, h2] at h3
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (r i₀ : ℂ) : ℂ →L[ℝ] ℂ).det
    refine lt_of_lt_of_eq ?_ ((det_eq_im_conj_mul L).symm.trans
      (congrArg ContinuousLinearMap.det hL))
    simp only [signedArea] at h3
    simp only [mul_im, conj_re, conj_im]
    linarith
  have hDpos : ∀ s ∈ Icc a b, 0 < D s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs0⟩ := hcon
    have hopen : ∀ k : ℝ, IsOpen {t : ℝ | 0 < k * D t} := fun k =>
      isOpen_iff_mem_nhds.2 fun t ht =>
        (continuous_ofReal.tendsto t).eventually (eventually_sign_det (hev t) ht)
    obtain ⟨t, -, h1, h2⟩ := isPreconnected_Icc {t : ℝ | 0 < 1 * D t} {t : ℝ | 0 < -1 * D t}
      (hopen 1) (hopen (-1)) (fun t _ => (lt_or_gt_of_ne (hDne t)).symm.imp
        (fun h => by show 0 < 1 * D t; linarith) fun h => by show 0 < -1 * D t; linarith)
      ⟨r i₀, hr i₀, by show 0 < 1 * D (r i₀); linarith⟩
      ⟨s, hs, by show 0 < -1 * D s; linarith [lt_of_le_of_ne hs0 (hDne s)]⟩
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  set K : Set ℂ := ofReal '' Icc a b with hK
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hKi : InjOn Ψ K := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [hreal, hreal] at e
    rw [hseg s hs t ht e]
  obtain ⟨U, hU, hKU, hUi⟩ := hKi.exists_isOpen_superset hKc
    (by rintro _ ⟨s, -, rfl⟩; exact (hev s).self_of_nhds.continuousAt)
    (by
      rintro _ ⟨s, -, rfl⟩
      exact exists_mem_nhds_injOn_of_injective_mfderiv ((hev s).self_of_nhds.of_le (by simp))
        (hinjd s))
  set G : Set ℂ := {z | z ∈ U ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ z ∧ 0 < D z ∧ Ψ z ∉ N ∧
    (Ψ z ∈ A → z.im = 0) ∧ (Ψ z ∈ B ↔ ∃ i, z.re = r i)} with hG
  have hmem : ∀ z ∈ K, z ∈ interior G := by
    rintro _ ⟨s, hs, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have hU' : U ∈ 𝓝 (s : ℂ) := hU.mem_nhds (hKU ⟨s, hs, rfl⟩)
    have hre : Tendsto re (𝓝 (s : ℂ)) (𝓝 s) := by simpa using continuous_re.tendsto (s : ℂ)
    have him : Tendsto im (𝓝 (s : ℂ)) (𝓝 0) := by simpa using continuous_im.tendsto (s : ℂ)
    have hcts : ContinuousAt Ψ (s : ℂ) := (hev s).self_of_nhds.continuousAt
    have hdet : ∀ᶠ z in 𝓝 (s : ℂ), 0 < D z := by
      filter_upwards [eventually_sign_det (c := 1) (hev s) (by simpa using hDpos s hs)] with z hz
      simpa using hz
    have hN' : ∀ᶠ z in 𝓝 (s : ℂ), Ψ z ∉ N :=
      hcts.preimage_mem_nhds (hN.isOpen_compl.mem_nhds (by rw [hreal]; exact hNγ s hs))
    have hA' : ∀ᶠ z in 𝓝 (s : ℂ), Ψ z ∈ A → z.im = 0 := by
      obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1
        ((continuous_ofReal.tendsto s).eventually hU')
      filter_upwards [hU', (by simpa [hreal] using hcts.tendsto :
        Tendsto Ψ (𝓝 (s : ℂ)) (𝓝 (γ s))).eventually (hA s hs δ hδ)] with z hz hzA hzA'
      obtain ⟨t, ht, he⟩ := hzA hzA'
      rw [hUi hz (hδU (by rwa [Real.dist_eq])) (he.trans (hreal t).symm), ofReal_im]
    have hB₁ : ∀ᶠ z in 𝓝 (s : ℂ), Ψ z ∈ B → ∃ i, z.re = r i := by
      by_cases hsB : γ s ∈ B
      · obtain ⟨i, hi, hiB⟩ := hBc s hs hsB
        subst hi
        have hline : Continuous fun t : ℝ => (r i : ℂ) + t * I := by fun_prop
        obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1
          ((hvert i).and ((hline.tendsto' 0 _ (by simp)).eventually hU'))
        filter_upwards [hU', (by simpa [hreal] using hcts.tendsto :
          Tendsto Ψ (𝓝 (r i : ℂ)) (𝓝 (γ (r i)))).eventually (hiB δ hδ)] with z hz hzB hzB'
        obtain ⟨t, ht, he⟩ := hzB hzB'
        obtain ⟨h1, h2⟩ := hδt (y := t)
          (by rw [dist_zero_right, Real.norm_eq_abs, abs_lt]; exact ht)
        refine ⟨i, ?_⟩
        rw [hUi hz h2 (he.symm.trans h1.symm)]
        simp
      · filter_upwards [hcts.preimage_mem_nhds
          (hB.isOpen_compl.mem_nhds (by rw [hreal]; exact hsB))] with z hz hzB
        exact absurd hzB hz
    have hB₂ : ∀ᶠ z in 𝓝 (s : ℂ), ∀ i, z.re = r i → Ψ z ∈ B := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [him.eventually ((hvert i).and (hcB i))] with z hz hzr
      have hz' : z = (r i : ℂ) + z.im * I := by rw [← hzr, re_add_im]
      rw [hz', hz.1]
      exact hz.2
    filter_upwards [hU', hev s, hdet, hN', hA', hB₁, hB₂] with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, fun ⟨i, hi⟩ => h7 i hi⟩
  obtain ⟨δ, hδ, hδG⟩ := hKc.exists_thickening_subset_open isOpen_interior hmem
  have hbox : ∀ z ∈ Ioo a b ×ℂ Ioo (-δ) δ, z ∈ G := fun z hz =>
    interior_subset (hδG (Metric.mem_thickening_iff.2 ⟨(z.re : ℂ),
      ⟨z.re, Ioo_subset_Icc_self hz.1, rfl⟩, by
        rw [dist_eq_norm, show z - (z.re : ℂ) = z.im * I by
          conv_lhs => arg 1; rw [← re_add_im z]
          ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        exact abs_lt.2 hz.2⟩))
  refine ⟨δ, Ψ, hδ, ⟨isOpen_Ioo.reProdIm isOpen_Ioo, fun z hz => (hbox z hz).2.1.contMDiffWithinAt,
    fun z hz w hw e => hUi (hbox z hz).1 (hbox w hw).1 e, fun z hz => (hbox z hz).2.2.1⟩, hreal,
    disjoint_left.2 ?_, fun z hz => ⟨⟨(hbox z hz).2.2.2.2.1, fun h0 => ?_⟩, (hbox z hz).2.2.2.2.2⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbox z hz).2.2.2.1
  · rw [show z = (z.re : ℂ) by apply Complex.ext <;> simp [h0], hreal]
    exact hγA _

/-- Just to the left of a circle which a disc has as its real segment are points of the upper
half of the disc. -/
theorem eventually_sidePoint_mem {Ψ : ℂ → S} {O : Set ℂ} (hΨ : IsDisc Ψ O) {c : Circle → S}
    {θ₀ s σ : ℝ} (hs : (s : ℂ) ∈ O) (hσ : σ = 1 ∨ σ = -1)
    (hcurve : ∀ᶠ φ : ℝ in 𝓝 0, c (Circle.exp θ₀ * Circle.exp φ) = Ψ ((s + σ * φ : ℝ) : ℂ))
    {U : Set ℂ} (hU : U ∈ 𝓝 (s : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      sidePoint c θ₀ (σ * ε) ∈ Ψ '' (U ∩ {z | 0 < z.im}) := by
  set V := HeegaardFloer.velocity c (Circle.exp θ₀) with hVdef
  have hσ' : HasDerivAt (fun φ : ℝ => ((s + σ * φ : ℝ) : ℂ)) (σ : ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s).ofReal_comp
  have hp : c (Circle.exp θ₀) = Ψ (s : ℂ) := by simpa using hcurve.self_of_nhds
  have hvel : V = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (s : ℂ) : ℂ →L[ℝ] ℂ) (σ : ℂ) := by
    have h := hΨ.velocity_eq (σ := fun φ : ℝ => ((s + σ * φ : ℝ) : ℂ)) (by simpa using hs) hσ'
      hcurve
    exact h.trans (congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ w : ℂ →L[ℝ] ℂ) (σ : ℂ))
      (show ((s + σ * 0 : ℝ) : ℂ) = s by simp))
  set ψ := chartAt ℂ (Ψ (s : ℂ))
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℝ] ℂ, M = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (s : ℂ) := ⟨_, rfl⟩
  have hd := (hΨ.mdifferentiableAt hs).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
    id_comp] at hd
  have hF : HasFDerivAt (ψ ∘ Ψ) M (s : ℂ) := hM ▸ hd.hasFDerivAt Filter.univ_mem
  have hdet : 0 < M.det := hM ▸ hΨ.det_pos _ hs
  have hFc : ContDiffAt ℝ ∞ (ψ ∘ Ψ) (s : ℂ) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)).comp (s : ℂ)
        (hΨ.contMDiffOn.contMDiffAt (hΨ.isOpen.mem_nhds hs)))
  set E := M.toContinuousLinearEquivOfDetNeZero hdet.ne' with hE
  have hF' : HasFDerivAt (ψ ∘ Ψ) (E : ℂ →L[ℝ] ℂ) (s : ℂ) :=
    hF.congr_fderiv (by ext; simp [hE])
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hFc.toOpenPartialHomeomorph (ψ ∘ Ψ) hF' htop with he
  have hecoe : (e : ℂ → ℂ) = ψ ∘ Ψ := ContDiffAt.toOpenPartialHomeomorph_coe hFc hF' htop
  have hesrc : (s : ℂ) ∈ e.source := hFc.mem_toOpenPartialHomeomorph_source hF' htop
  set q := ψ (Ψ (s : ℂ)) with hq
  have heq : e (s : ℂ) = q := by rw [hecoe]; rfl
  have hes : e.symm q = s := by rw [← heq, e.left_inv hesrc]
  have hqt : q ∈ e.target := heq ▸ e.map_source hesrc
  have hsym : HasFDerivAt e.symm (E.symm : ℂ →L[ℝ] ℂ) q :=
    e.hasFDerivAt_symm hqt (by rw [hes, hecoe]; exact hF')
  set line : ℝ → ℂ := fun ε => q + ((σ * ε : ℝ) : ℂ) * (I * V) with hline
  set u : ℂ := (σ : ℂ) * (I * V) with hu
  have hline' : HasDerivAt line u 0 := by
    simpa [hu, hline] using
      ((((hasDerivAt_id (0 : ℝ)).const_mul σ).ofReal_comp).mul_const (I * V)).const_add q
  have hg : HasDerivAt (fun ε => e.symm (line ε)) (E.symm u) 0 :=
    hsym.comp_hasDerivAt_of_eq (0 : ℝ) hline' (by simp [hline])
  set w := E.symm u with hw
  have hEw : M w = u := by
    have : E w = u := by rw [hw, ContinuousLinearEquiv.apply_symm_apply]
    rw [← this, hE]; simp
  have hwim : 0 < w.im := by
    have hM1 : V = M (σ : ℂ) := hvel.trans (by rw [hM]; rfl)
    have hV' : V = σ • M 1 := by
      rw [hM1, show (σ : ℂ) = σ • (1 : ℂ) by simp [Complex.real_smul]]
      exact M.map_smul σ 1
    have hu' : u = I * M 1 := by
      rw [hu, hV', Complex.real_smul]
      rcases hσ with rfl | rfl <;> simp
    have hMw : M w = (w.re : ℂ) * M 1 + (w.im : ℂ) * M I := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [Complex.real_smul, re_add_im]]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have h1 : M 1 ≠ 0 := fun h => by
      rw [det_eq_im_conj_mul, h] at hdet
      simp at hdet
    have h2 := congrArg (fun x : ℂ => (starRingEnd ℂ (M 1) * x).im) (hMw.symm.trans (hEw.trans hu'))
    beta_reduce at h2
    have h3 : normSq (M 1) = w.im * M.det := by
      rw [det_eq_im_conj_mul]
      simp only [normSq_apply, mul_im, mul_re, add_im, add_re, conj_re, conj_im, ofReal_re,
        ofReal_im, I_re, I_im] at h2 ⊢
      linarith
    exact pos_of_mul_pos_left (h3 ▸ normSq_pos.2 h1) hdet.le
  have him : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (e.symm (line ε)).im := by
    have hgi : HasDerivAt (fun ε => (e.symm (line ε)).im) w.im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hgi).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).eventually (eventually_gt_nhds hwim),
      self_mem_nhdsWithin] with ε hε hε0
    rw [slope_def_field, show (e.symm (line 0)).im = 0 by simp [hline, hes], sub_zero,
      sub_zero] at hε
    exact (div_pos_iff_of_pos_right hε0).1 hε
  have hnear : ∀ᶠ z in 𝓝 (s : ℂ), z ∈ U ∧ Ψ z ∈ ψ.source :=
    (Filter.eventually_mem_set.2 hU).and ((hΨ.contMDiffOn.contMDiffAt (hΨ.isOpen.mem_nhds hs)
      ).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  have hg0 : Tendsto (fun ε => e.symm (line ε)) (𝓝 0) (𝓝 (s : ℂ)) := by
    simpa [hline, hes] using hg.continuousAt.tendsto
  have hlt : ∀ᶠ ε in 𝓝 (0 : ℝ), line ε ∈ e.target :=
    hline'.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (by simpa [hline] using hqt))
  filter_upwards [him, nhdsWithin_le_nhds (hg0.eventually hnear), nhdsWithin_le_nhds hlt]
    with ε h1 h2 h3
  refine ⟨e.symm (line ε), ⟨h2.1, h1⟩, ?_⟩
  have h4 : ψ (Ψ (e.symm (line ε))) = line ε := by
    have := e.right_inv h3
    rwa [hecoe] at this
  have hsp : sidePoint c θ₀ (σ * ε) = ψ.symm (line ε) := by
    simp only [sidePoint, hline, hq, ← hVdef, hp]
    rfl
  exact (hsp.trans ((congrArg ψ.symm h4.symm).trans (ψ.left_inv h2.2))).symm

/-- An increasing smooth change of the time with given values at evenly spaced points, and with
values in the given interval. -/
theorem exists_interpolation {n : ℕ} (hn : 1 ≤ n) {L x : ℕ → ℝ} {δ A B : ℝ} (hδ : 0 < δ)
    (hx : ∀ k, x (k + 1) = x k + δ) (hL : ∀ k ≤ n, L k < L (k + 1)) (hA : A < x 1)
    (hB : x n < B) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ StrictMono θ ∧
      (∀ k, 1 ≤ k → k ≤ n → θ (x k) = L k) ∧ L 0 < θ A ∧ θ B < L (n + 1) := by
  have hxk : ∀ k, x k = x 0 + k * δ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [hx, ih]; push_cast; ring
  set Θ : ℝ → ℝ → ℝ := fun ε t => L 1 + ε * (t - x 1) +
    ∑ k ∈ Finset.Ico 1 n, (L (k + 1) - L k - ε * δ) * Real.smoothTransition ((t - x k) / δ)
    with hΘ
  have hA' : ∀ ε, Θ ε A = L 1 + ε * (A - x 1) := fun ε => by
    simp only [hΘ]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : x 1 ≤ x k := by
      rw [hxk 1, hxk k]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
      push_cast
      nlinarith
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]
  have hval : ∀ ε m, 1 ≤ m → m ≤ n → ∀ t, x m ≤ t → (m = n ∨ t = x m) →
      Θ ε t = L m + ε * (t - x m) := by
    intro ε m hm hmn t ht hor
    simp only [hΘ]
    have h₀ : ∀ k ∈ Finset.Ico m n,
        (L (k + 1) - L k - ε * δ) * Real.smoothTransition ((t - x k) / δ) = 0 := fun k hk => by
      rcases hor with rfl | rfl
      · simp at hk
      · have : (m : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by rw [hxk m, hxk k]; nlinarith) hδ.le), mul_zero]
    have h₁ : ∀ k ∈ Finset.Ico 1 m,
        (L (k + 1) - L k - ε * δ) * Real.smoothTransition ((t - x k) / δ) =
          L (k + 1) - L k - ε * δ := fun k hk => by
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hk).2
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_), mul_one]
      rw [hxk k]
      rw [hxk m] at ht
      nlinarith
    rw [← Finset.sum_Ico_consecutive _ hm hmn, Finset.sum_eq_zero h₀, add_zero,
      Finset.sum_congr rfl h₁, Finset.sum_sub_distrib, Finset.sum_Ico_sub L hm, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm, hxk m, hxk 1]
    push_cast
    ring
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ L 0 < L 1 + ε * (A - x 1) ∧
      L n + ε * (B - x n) < L (n + 1) ∧ ∀ k ∈ Finset.Ico 1 n, 0 ≤ L (k + 1) - L k - ε * δ := by
    have ht : ∀ c e : ℝ, Tendsto (fun ε : ℝ => e + ε * c) (𝓝[>] 0) (𝓝 e) := fun c e =>
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun ε : ℝ =>
        e + ε * c).tendsto' 0 _ (by simp))
    filter_upwards [self_mem_nhdsWithin,
      (ht _ (L 1)).eventually (eventually_gt_nhds (hL 0 (Nat.zero_le _))),
      (ht _ (L n)).eventually (eventually_lt_nhds (hL n le_rfl)),
      ((Finset.Ico 1 n).eventually_all).2 fun k hk =>
        (ht (-δ) (L (k + 1) - L k)).eventually (eventually_gt_nhds
          (sub_pos.2 (hL k (Finset.mem_Ico.1 hk).2.le)))] with ε h1 h2 h3 h4
    exact ⟨h1, h2, h3, fun k hk => le_of_lt (by linarith [h4 k hk])⟩
  obtain ⟨ε, hε, hεA, hεB, hεJ⟩ := hev.exists
  have hd : ∀ t, HasDerivAt (Θ ε) (ε + ∑ k ∈ Finset.Ico 1 n, (L (k + 1) - L k - ε * δ) *
      (deriv Real.smoothTransition ((t - x k) / δ) * (1 / δ))) t := fun t => by
    have h1 : HasDerivAt (fun t => L 1 + ε * (t - x 1)) ε t := by
      simpa using (((hasDerivAt_id t).sub_const (x 1)).const_mul ε).const_add (L 1)
    exact h1.add (HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _
      (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const (x k)).div_const δ)))
  have hpos : ∀ t, 0 < deriv (Θ ε) t := fun t => by
    rw [(hd t).deriv]
    refine add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun k hk => mul_nonneg (hεJ k hk) ?_)
    exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)
  refine ⟨Θ ε, ?_, hpos, strictMono_of_deriv_pos hpos,
    fun k hk hkn => by simpa using hval ε k hk hkn _ le_rfl (Or.inr rfl), hA' ε ▸ hεA,
    hval ε n hn le_rfl B hB.le (Or.inl rfl) ▸ hεB⟩
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (ContDiff.sum fun k _ => contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

end FloerAnalysis.BP
