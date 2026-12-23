import Canon.Lemmas.BordismPresentation.StringNet.Cells.HalfBall
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine

/-!
# The hand of a crossing in a positive disc

A positive disc, read in a positive chart, that runs along the middle horizontal line to the right
along the real axis cannot run upwards along the imaginary axis while the parameter of its middle
vertical line goes down.

## Main results

* `BordismPresentation.StringNets.not_crossing_upward`: the hand of a crossing.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **A positive disc keeps the hand of a crossing.** In a positive chart the middle horizontal
line of the disc runs to the right along a horizontal line, so the middle vertical line cannot
cross it running upwards when the square is run downwards. -/
theorem not_crossing_upward {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) {c : ℂ}
    (hsrc : h ⟨1 / 2, 1 / 2⟩ ∈ e.source) (hc : e (h ⟨1 / 2, 1 / 2⟩) = c) {φ χ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ (1 / 2) = 0) (hχ : StrictMonoOn χ (Icc 0 1))
    (hχ0 : χ (1 / 2) = 0)
    (hh : ∀ᶠ u in 𝓝 (1 / 2 : ℝ), e (h ⟨u, 1 / 2⟩) = c + (φ u : ℂ))
    (hv : ∀ᶠ u in 𝓝 (1 / 2 : ℝ), e (h ⟨1 / 2, 1 - u⟩) = c + (χ u : ℂ) * Complex.I) :
    False := by
  classical
  have hz₀ : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨V, hV, A, hA, hsel⟩ := hd.positive _ hz₀ e he hsrc
  have hnear : unitSquare ∈ 𝓝 (⟨1 / 2, 1 / 2⟩ : ℂ) :=
    mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz₀)
      fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hhs : ContinuousAt h ⟨1 / 2, 1 / 2⟩ :=
    (continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1).continuousAt hnear
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (Filter.Eventually.and hV (Filter.Eventually.and hnear
      (hhs.preimage_mem_nhds (e.open_source.mem_nhds hsrc))))
  obtain ⟨ρ', hρ', hline⟩ := Metric.eventually_nhds_iff_ball.1 (hh.and hv)
  obtain ⟨r, hr, hrρ, hrρ', hrh⟩ : ∃ r > 0, 2 * r < ρ ∧ r < ρ' ∧ r < 1 / 2 :=
    ⟨min (min (ρ / 4) (ρ' / 2)) (1 / 4), lt_min (lt_min (by linarith) (by linarith)) (by norm_num),
      by linarith [min_le_left (min (ρ / 4) (ρ' / 2)) (1 / 4), min_le_left (ρ / 4) (ρ' / 2)],
      by linarith [min_le_left (min (ρ / 4) (ρ' / 2)) (1 / 4), min_le_right (ρ / 4) (ρ' / 2)],
      by linarith [min_le_right (min (ρ / 4) (ρ' / 2)) (1 / 4)]⟩
  -- the upper half of a small square round the centre, moved to the real axis
  set z₀ : ℂ := ⟨1 / 2, 1 / 2⟩ with hz₀_def
  have hmem : ∀ w ∈ Icc (-r) r ×ℂ Icc 0 r,
      z₀ + w ∈ V ∧ z₀ + w ∈ unitSquare ∧ h (z₀ + w) ∈ e.source := by
    rintro w ⟨⟨a, b⟩, c', d⟩
    refine hball _ ?_
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left]
    refine ((Complex.norm_le_abs_re_add_abs_im w).trans ?_).trans_lt hrρ
    linarith [abs_le.2 ⟨a, b⟩, abs_le.2 ⟨(by linarith : -r ≤ w.im), d⟩]
  have hru : ∀ u ∈ Icc (-r) r, (1 / 2 + u : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      (1 / 2 + u : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ρ' := fun u hu =>
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 hu).trans_lt hrρ'⟩
  set f : ℂ → ℂ := fun w => e (h (z₀ + w)) - c with hf
  have hreal : ∀ u ∈ Icc (-r) r, f u = (φ (1 / 2 + u) : ℂ) := fun u hu => by
    simp only [hf, show z₀ + (u : ℂ) = ⟨1 / 2 + u, 1 / 2⟩ by
      apply Complex.ext <;> simp [hz₀_def], (hline _ (hru u hu).2).1, add_sub_cancel_left]
  have hfc : ContinuousOn f (Icc (-r) r ×ℂ Icc 0 r) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine e.continuousOn.comp ?_ fun w hw => (hmem w hw).2.2
    exact (continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1).comp
      (by fun_prop) fun w hw => (hmem w hw).2.1
  have hφc : ContinuousOn (fun u : ℝ => φ (1 / 2 + u)) (Icc (-r) r) := by
    have : ContinuousOn (fun u : ℝ => (f u).re) (Icc (-r) r) :=
      Complex.continuous_re.comp_continuousOn (hfc.comp (by fun_prop) fun u hu =>
        ⟨by simpa using hu, by simpa using hr.le⟩)
    exact this.congr fun u hu => by simp [hreal u hu]
  have hlo : φ (1 / 2 + -r) < 0 := hφ0 ▸
    hφ (hru _ ⟨le_rfl, by linarith⟩).1 ⟨by norm_num, by norm_num⟩ (by linarith)
  have hhi : 0 < φ (1 / 2 + r) := hφ0 ▸
    hφ ⟨by norm_num, by norm_num⟩ (hru _ ⟨by linarith, le_rfl⟩).1 (by linarith)
  have h0 : f 0 = 0 := by simp [hf, hc]
  obtain ⟨δ, hδ, hnear0⟩ := Metric.continuousWithinAt_iff.1
    (hfc 0 ⟨by simp [hr.le], by simp [hr.le]⟩) _ (lt_min (neg_pos.2 hlo) hhi)
  obtain ⟨s, hs, hsr, hsδ⟩ : ∃ s > 0, s ≤ r ∧ 2 * s < δ :=
    ⟨min r (δ / 3), lt_min hr (by linarith), min_le_left _ _,
      by linarith [min_le_right r (δ / 3)]⟩
  have hin : ∀ w ∈ Icc (-s) s ×ℂ Icc 0 s, w ∈ Icc (-r) r ×ℂ Icc 0 r := fun w hw =>
    ⟨⟨by linarith [hw.1.1], hw.1.2.trans hsr⟩, hw.2.1, hw.2.2.trans hsr⟩
  -- the upper half misses the axis
  have hne : ∀ w ∈ Icc (-s) s ×ℂ Ioc 0 s, (f w).im ≠ 0 := by
    intro w hw him
    have hw' := hin w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩
    have hd' := hnear0 hw' (by
      rw [dist_zero_right]
      refine ((Complex.norm_le_abs_re_add_abs_im w).trans ?_).trans_lt hsδ
      linarith [abs_le.2 ⟨hw.1.1, hw.1.2⟩, abs_le.2 ⟨(by linarith [hw.2.1] : -s ≤ w.im), hw.2.2⟩])
    rw [h0, dist_zero_right] at hd'
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hd')
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith) hφc
      (show (f w).re ∈ Icc (φ (1 / 2 + -r)) (φ (1 / 2 + r)) from
        ⟨by linarith [min_le_left (-φ (1 / 2 + -r)) (φ (1 / 2 + r))],
          by linarith [min_le_right (-φ (1 / 2 + -r)) (φ (1 / 2 + r))]⟩)
    have heq : f w = f u := by
      rw [hreal u hu]
      exact Complex.ext (by simpa using hue.symm) (by simpa using him)
    have h1 := hmem w hw'
    have h2 := hmem u ⟨by simpa using hu, by simpa using hr.le⟩
    have := congrArg Complex.im
      (hd.injOn h1.2.1 h2.2.1 (e.injOn h1.2.2 h2.2.2 (sub_left_injective heq)))
    simp at this
    linarith [hw.2.1]
  -- one point of the upper half lies below the axis
  have hlow : (f (s * Complex.I)).im < 0 := by
    have hu : (1 / 2 - s : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ρ' := by
      have := (hru (-s) ⟨by linarith, by linarith⟩).2
      rwa [← sub_eq_add_neg] at this
    have hz : z₀ + (s : ℂ) * Complex.I = ⟨1 / 2, 1 - (1 / 2 - s)⟩ := by
      apply Complex.ext <;> simp [hz₀_def]
      ring
    simp only [hf, hz, (hline _ hu).2]
    have := hχ (show (1 / 2 - s : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) (by linarith)
    rw [hχ0] at this
    simpa using this
  have hside : ∀ w ∈ Icc (-s) s ×ℂ Ioc 0 s, (f w).im < 0 := by
    intro w hw
    by_contra hle
    push Not at hle
    have hconv : IsPreconnected (Icc (-s) s ×ℂ Ioc (0 : ℝ) s) :=
      (((convex_Icc (-s) s).linear_preimage Complex.reLm).inter
        ((convex_Ioc (0 : ℝ) s).linear_preimage Complex.imLm)).isPreconnected
    obtain ⟨v, hv, hv0⟩ := hconv.intermediate_value
      (show (s : ℂ) * Complex.I ∈ Icc (-s) s ×ℂ Ioc 0 s from
        ⟨by simp [hs.le], by simp [hs]⟩) hw
      (Complex.continuous_im.comp_continuousOn
        (hfc.mono fun v hv => hin v ⟨hv.1, Ioc_subset_Icc_self hv.2⟩)) ⟨hlow.le, hle⟩
    exact hne v hv hv0
  obtain ⟨B, hB, hfB⟩ : ∃ B : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ B, 0 < LinearMap.det a.linear) ∧
      ∀ w ∈ Icc (-s) s ×ℂ Icc 0 s, ∃ a ∈ B, f w = a w := by
    refine ⟨A.image fun a => (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ c).comp
      (a.comp (AffineMap.const ℝ ℂ z₀ + AffineMap.id ℝ ℂ)), fun b hb => ?_, fun w hw => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      simpa using hA a ha
    · obtain ⟨a, ha, hae⟩ := hsel _ (hmem w (hin w hw)).1
      exact ⟨_, Finset.mem_image_of_mem _ ha, by
        simp only [Function.comp_apply, id] at hae
        simp [hf, ← hae]⟩
  obtain ⟨x, hx, η, hη, T, hT, hfT⟩ := exists_halfBall_affine (by linarith) hs (hfc.mono hin) B hfB
    fun w hw => ⟨Ioo (-s) s ×ℂ Ioo 0 s, (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw, B,
      fun a ha => by simpa using hB a ha,
      fun v hv => hfB v ⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩⟩
  obtain ⟨ε, hε, hεη, hxε, hεs⟩ : ∃ ε > 0, ε < η ∧ x + ε ≤ s ∧ ε ≤ s :=
    ⟨min (η / 2) (min (s - x) s), lt_min (by linarith) (lt_min (by linarith [hx.2]) hs),
      by linarith [min_le_left (η / 2) (min (s - x) s)],
      by linarith [min_le_right (η / 2) (min (s - x) s), min_le_left (s - x) s],
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hlin : ∀ v : ℂ, T ((x : ℂ) + v) = T x + T.linear v := fun v => by
    rw [add_comm, add_comm (T x)]
    exact T.map_vadd x v
  have e0 : T x = (φ (1 / 2 + x) : ℂ) := by
    rw [← hfT x (by simpa using hη) (by simp), hreal x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have e1 : T ((x : ℂ) + (ε : ℂ)) = (φ (1 / 2 + (x + ε)) : ℂ) := by
    rw [← hfT ((x : ℂ) + (ε : ℂ)) (by simpa [abs_of_pos hε] using hεη) (by simp),
      ← Complex.ofReal_add, hreal (x + ε) ⟨by linarith [hx.1], by linarith⟩]
  have e2 : (T ((x : ℂ) + (ε : ℂ) * Complex.I)).im < 0 := by
    rw [← hfT ((x : ℂ) + (ε : ℂ) * Complex.I) (by simpa [abs_of_pos hε] using hεη)
      (by simp [hε.le])]
    exact hside _ ⟨by simp [hx.1.le, hx.2.le], by simp [hε, hεs]⟩
  rw [hlin, e0, show (ε : ℂ) = ε • (1 : ℂ) by simp, LinearMap.map_smul] at e1
  rw [hlin, e0, show (ε : ℂ) * Complex.I = ε • Complex.I by simp, LinearMap.map_smul] at e2
  have hp : 0 < (T.linear 1).re ∧ (T.linear 1).im = 0 := by
    have hlt := hφ (hru x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
      (hru (x + ε) ⟨by linarith [hx.1], by linarith⟩).1 (by linarith)
    have h1 := congrArg Complex.re e1
    have h2 := congrArg Complex.im e1
    simp at h1 h2
    constructor
    · nlinarith
    · simpa [hε.ne'] using h2
  simp at e2
  have hI : (T.linear Complex.I).im < 0 := by nlinarith
  have hdet := cross_map T.linear 1 Complex.I
  simp [cross, hp.2] at hdet
  nlinarith [hp.1, mul_neg_of_pos_of_neg hp.1 hI]

end BordismPresentation.StringNets
