/-
Windows of a closed set across a segment.
-/
import Canon.Lemmas.FloerAnalysis.BP.StraightenedSegment
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareRegion
import Canon.Lemmas.Topology.DiffOfPieces
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.ConnectedPieces

/-!
# Windows

A window of a set `Z` is a disc which holds the closed box `[-2, 2] × [-1, 1]` and in which `Z`
is exactly the imaginary axis.  Where a circle crosses the axis of a disc transversely, all small
rescalings of the axis about the crossing extend to windows of the circle.  A connected open set
stays connected without an axis which runs out of it only through the middle of a window.

## Main definitions

* `FloerAnalysis.Link.windowBox`, `FloerAnalysis.Link.IsWindow`.

## Main results

* `FloerAnalysis.Link.eventually_exists_window`: windows at a transverse crossing.
* `FloerAnalysis.Link.IsWindow.isPreconnected_diff_image_axisSeg`: removing the axis of a window.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The closed box of a window. -/
def windowBox : Set ℂ := Icc (-2 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 1

/-- The axis lies in the box. -/
theorem axisSeg_subset_windowBox : axisSeg ⊆ windowBox := by
  rintro _ ⟨x, hx, rfl⟩
  refine Complex.mem_reProdIm.2 ⟨?_, by simp⟩
  simpa using Icc_subset_Icc (by norm_num) one_le_two hx

variable {S : Type*} [TopologicalSpace S]

variable [ChartedSpace ℂ S]

/-- A window of `Z`: a disc whose domain holds the box and in which `Z` is exactly the imaginary
axis. -/
def IsWindow (ψ : ℂ → S) (Z : Set S) : Prop :=
  ∃ O, BP.IsDisc ψ O ∧ windowBox ⊆ O ∧ ∀ z ∈ O, ψ z ∈ Z ↔ z.re = 0

/-- Without the axis a half of the open box stays connected. -/
private theorem isPreconnected_half {p q p' q' : ℝ} (hne : p' < q')
    (hJ : Ioo p' q' = Ioo p q \ Icc (-1) 1) :
    IsPreconnected ((Ioo p q ×ℂ Ioo (-1 : ℝ) 1) \ axisSeg) := by
  have hsub : Ioo p' q' ⊆ Ioo p q := hJ ▸ sdiff_subset
  have hconv : ∀ a b a' b' : ℝ, IsPreconnected (Ioo a b ×ℂ Ioo a' b') := fun a b a' b' =>
    (((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo a' b').linear_preimage Complex.imLm)).isPreconnected
  have e : (Ioo p q ×ℂ Ioo (-1 : ℝ) 1) \ axisSeg = Ioo p q ×ℂ Ioo (0 : ℝ) 1 ∪
      Ioo p' q' ×ℂ Ioo (-1 : ℝ) 1 ∪ Ioo p q ×ℂ Ioo (-1 : ℝ) 0 := by
    ext z
    simp only [Set.mem_sdiff, mem_union, Complex.mem_reProdIm]
    constructor
    · rintro ⟨⟨hre, him⟩, hz⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact .inr ⟨hre, him.1, h⟩
      · refine .inl (.inr ⟨hJ.symm ▸ ⟨hre, fun hm => hz ⟨z.re, hm, ?_⟩⟩, him⟩)
        exact Complex.ext (by simp) (by simp [h])
      · exact .inl (.inl ⟨hre, h, him.2⟩)
    · rintro ((⟨hre, him⟩ | ⟨hre, him⟩) | ⟨hre, him⟩)
      · exact ⟨⟨hre, by linarith [him.1], him.2⟩,
          fun ⟨t, _, ht⟩ => by rw [← ht] at him; simp at him⟩
      · exact ⟨⟨hsub hre, him⟩, fun ⟨t, ht', ht⟩ => (hJ ▸ hre).2 (by simpa [← ht] using ht')⟩
      · exact ⟨⟨hre, him.1, by linarith [him.2]⟩,
          fun ⟨t, _, ht⟩ => by rw [← ht] at him; simp at him⟩
  rw [e]
  set m := (p' + q') / 2 with hm
  have hm' : m ∈ Ioo p' q' := ⟨by simp only [hm]; linarith, by simp only [hm]; linarith⟩
  refine IsPreconnected.union (⟨m, -(1 / 2)⟩ : ℂ) (.inr ?_) ?_
    (IsPreconnected.union (⟨m, 1 / 2⟩ : ℂ) ?_ ?_ (hconv _ _ _ _) (hconv _ _ _ _)) (hconv _ _ _ _)
  · exact Complex.mem_reProdIm.2 ⟨hm', by norm_num⟩
  · exact Complex.mem_reProdIm.2 ⟨hsub hm', by norm_num⟩
  · exact Complex.mem_reProdIm.2 ⟨hsub hm', by norm_num⟩
  · exact Complex.mem_reProdIm.2 ⟨hm', by norm_num⟩

/-- **Without the axis of a window.**  If in the box of a window a connected open set is
everything but the imaginary axis, it stays connected without the axis of the window. -/
theorem isPreconnected_diff_image_axisSeg_of_window [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
    {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) (hO : windowBox ⊆ O) {Y : Set S} (hYo : IsOpen Y)
    (hY : IsPreconnected Y) (hψY : ∀ z ∈ windowBox, ψ z ∈ Y ↔ z.re ≠ 0) :
    IsPreconnected (Y \ ψ '' axisSeg) := by
  set H : Bool → Set ℂ :=
    fun b => (bif b then Ioo (0 : ℝ) 2 else Ioo (-2 : ℝ) 0) ×ℂ Ioo (-1 : ℝ) 1 with hH
  have hmem : ∀ b, H b ⊆ {z ∈ windowBox | z.re ≠ 0} := by
    rintro (_ | _) z ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      exact ⟨Complex.mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, h3.le, h4.le⟩, by linarith⟩
  have hHO : ∀ b, H b ⊆ O := fun b z hz => hO (hmem b hz).1
  refine hY.diff_of_pieces (N := fun b => ψ '' H b)
    (isCompact_image_axisSeg h (axisSeg_subset_windowBox.trans hO)).isClosed
    (fun b => h.isOpen_image ((by cases b <;> exact isOpen_Ioo : IsOpen _).reProdIm isOpen_Ioo)
      (hHO b)) (fun b => image_subset_iff.2 fun z hz => (hψY z (hmem b hz).1).2 (hmem b hz).2)
    (fun b b' hbb => ?_) ?_ fun b => ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain rfl := h.injOn (hHO _ hz') (hHO _ hz) e
    cases b <;> cases b' <;> simp at hbb <;>
      (simp only [hH, cond_true, cond_false, Complex.mem_reProdIm, mem_Ioo] at hz hz'; linarith)
  · rintro _ ⟨hy, z, hz, rfl⟩
    have hre := (hψY z (axisSeg_subset_windowBox hz)).1 hy
    obtain ⟨t, ht, rfl⟩ := hz
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · exact mem_iUnion.2 ⟨false, _, Complex.mem_reProdIm.2
        ⟨⟨by simp; linarith [ht.1], by simpa using hlt⟩, by simp⟩, rfl⟩
    · exact mem_iUnion.2 ⟨true, _, Complex.mem_reProdIm.2
        ⟨⟨by simpa using hgt, by simp; linarith [ht.2]⟩, by simp⟩, rfl⟩
  · have hHK : ψ '' H b \ ψ '' axisSeg = ψ '' (H b \ axisSeg) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
        exact ⟨z, ⟨hz, fun hm => hn ⟨z, hm, rfl⟩⟩, rfl⟩
      · rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun ⟨z', hz', e⟩ =>
          hn (h.injOn (hO (axisSeg_subset_windowBox hz')) (hHO b hz) e ▸ hz')⟩
    rw [hHK]
    refine IsPreconnected.image ?_ ψ (h.contMDiffOn.continuousOn.mono (sdiff_subset.trans (hHO b)))
    cases b
    · exact isPreconnected_half (p' := -2) (q' := -1) (by norm_num)
        (by ext; simp; constructor <;> intro <;> grind)
    · exact isPreconnected_half (p' := 1) (q' := 2) (by norm_num)
        (by ext; simp; constructor <;> intro <;> grind)

/-- **Without the axis of a window of the complement.**  A connected open set stays connected
without the axis of a window of its complement. -/
theorem IsWindow.isPreconnected_diff_image_axisSeg [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
    {ψ : ℂ → S} {Y : Set S} (h : IsWindow ψ Yᶜ) (hYo : IsOpen Y) (hY : IsPreconnected Y) :
    IsPreconnected (Y \ ψ '' axisSeg) := by
  obtain ⟨O, hψ, hO, hZ⟩ := h
  exact isPreconnected_diff_image_axisSeg_of_window hψ hO hYo hY fun z hz => by
    simpa using (hZ z (hO hz)).not

variable [RiemannSurface S]

/-- **Windows at a transverse crossing.**  Where an embedded circle crosses the axis of a disc
transversely, every small rescaling of the axis about the crossing is the real segment of a window
of the circle, as near the crossing as one likes. -/
theorem eventually_exists_window {Φ : ℂ → S} {O : Set ℂ} (hΦ : BP.IsDisc Φ O) {s : ℝ}
    (hs : (s : ℂ) ∈ O) {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hci : Injective c)
    {u : Circle} (hu : c u = Φ s)
    (htr : signedArea (HeegaardFloer.velocity c u)
      (curveVelocity (fun t : ℝ => Φ t) s) ≠ 0)
    {W : Set S} (hW : W ∈ 𝓝 (Φ s)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ψ : ℂ → S, IsWindow ψ (range c) ∧ ψ '' windowBox ⊆ W ∧
      ∀ x : ℝ, ψ x = Φ ((s + δ * x : ℝ) : ℂ) := by
  obtain ⟨G, hG, hG₀, hev⟩ := hΦ.exists_graph hs hc hci hu htr
  have hN : ∀ᶠ z in 𝓝 (s : ℂ), z ∈ O ∧ Φ z ∈ W ∧ (Φ z ∈ range c ↔ z.re = G z.im) := by
    filter_upwards [hΦ.isOpen.mem_nhds hs,
      (hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds hs)).eventually hW, hev]
      with z h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  obtain ⟨r₁, hr₁, hr₁G⟩ := Metric.mem_nhds_iff.1 (hG.continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (G 0) (by linarith : 0 < r / 3)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr₁) (by linarith : 0 < r / 9))] with δ hδ
  have hδ₁ : 2 * δ < r₁ := by linarith [hδ.2, min_le_left (r₁ / 2) (r / 9)]
  have hδ₂ : 9 * δ < r := by linarith [hδ.2, min_le_right (r₁ / 2) (r / 9)]
  set R : Set ℂ := Ioo (-3 : ℝ) 3 ×ℂ Ioo (-2 : ℝ) 2 with hR
  set θ : ℂ → ℂ := fun z => (G (δ * z.im) + δ * z.re) • (1 : ℂ) + (δ * z.im) • Complex.I with hθ
  have hre : ∀ z, (θ z).re = G (δ * z.im) + δ * z.re := fun z => by simp [hθ]
  have him' : ∀ z, (θ z).im = δ * z.im := fun z => by simp [hθ]
  have hθN : ∀ z ∈ R, θ z ∈ O ∧ Φ (θ z) ∈ W ∧ (Φ (θ z) ∈ range c ↔ (θ z).re = G (θ z).im) := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine hrN (θ z) ?_
    have hGs : |G (δ * z.im) - s| < r / 3 := by
      have h := hr₁G (show δ * z.im ∈ ball (0 : ℝ) r₁ by
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_mul, abs_of_pos hδ.1]
        nlinarith [abs_lt.2 ⟨h3, h4⟩, hδ.1, abs_nonneg z.im])
      simpa [Real.dist_eq, hG₀] using h
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, hre, him', Complex.ofReal_re, Complex.ofReal_im,
      sub_zero]
    have h5 := abs_add_le (G (δ * z.im) - s) (δ * z.re)
    rw [show G (δ * z.im) - s + δ * z.re = G (δ * z.im) + δ * z.re - s by ring] at h5
    rw [abs_mul, abs_of_pos hδ.1] at h5 ⊢
    nlinarith [abs_lt.2 ⟨h1, h2⟩, abs_lt.2 ⟨h3, h4⟩, hδ.1]
  have hθd : ∀ z, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt θ L z ∧ 0 < L.det := fun z => by
    have hG' : HasDerivAt G (deriv G (δ * z.im)) (δ * z.im) :=
      ((hG.differentiable (by simp)) _).hasDerivAt
    have h1 : HasFDerivAt (fun w : ℂ => δ * w.im) (δ • Complex.imCLM) z :=
      Complex.imCLM.hasFDerivAt.const_mul δ
    have h2 : HasFDerivAt (fun w : ℂ => δ * w.re) (δ • Complex.reCLM) z :=
      Complex.reCLM.hasFDerivAt.const_mul δ
    have h4 : HasFDerivAt (fun w : ℂ => G (δ * w.im))
        (deriv G (δ * z.im) • (δ • Complex.imCLM)) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := G) (f := fun w : ℂ => δ * w.im) z hG' h1
    have h3 : HasFDerivAt θ ((deriv G (δ * z.im) • (δ • Complex.imCLM) +
        δ • Complex.reCLM).smulRight (1 : ℂ) + (δ • Complex.imCLM).smulRight Complex.I) z :=
      ((h4.add h2).smul_const (1 : ℂ)).add (h1.smul_const Complex.I)
    refine ⟨_, h3, ?_⟩
    rw [det_eq_im_conj_mul]
    simp
    nlinarith [hδ.1]
  have hθs : ContDiff ℝ ∞ θ :=
    (((hG.comp (contDiff_const.mul Complex.imCLM.contDiff)).add
      (contDiff_const.mul Complex.reCLM.contDiff)).smul contDiff_const).add
      ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const)
  have hθi : InjOn θ R := fun a ha b hb h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [him', him'] at h2
    rw [hre, hre, h2] at h1
    exact Complex.ext (mul_left_cancel₀ hδ.1.ne' (by linarith)) (mul_left_cancel₀ hδ.1.ne' h2)
  have hbox : windowBox ⊆ R := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Complex.mem_reProdIm.1 hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨Φ ∘ θ, ⟨R, ⟨isOpen_Ioo.reProdIm isOpen_Ioo,
    hΦ.contMDiffOn.comp hθs.contMDiff.contMDiffOn fun z hz => (hθN z hz).1,
    fun a ha b hb h => hθi ha hb (hΦ.injOn (hθN a ha).1 (hθN b hb).1 h), fun z hz => ?_⟩, hbox,
    fun z hz => ?_⟩, image_subset_iff.2 fun z hz => (hθN z (hbox hz)).2.1, fun x => ?_⟩
  · obtain ⟨L, hL, hLd⟩ := hθd z
    refine BP.det_mfderiv_comp_pos hL.differentiableAt.mdifferentiableAt
      (hΦ.mdifferentiableAt (hθN z hz).1) ?_ (hΦ.det_pos _ (hθN z hz).1)
    exact lt_of_lt_of_eq hLd (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hL.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ z = _)).symm
  · rw [comp_apply, (hθN z hz).2.2, hre, him']
    simp [hδ.1.ne']
  · refine congrArg Φ (Complex.ext ?_ ?_)
    · rw [hre]; simp [hG₀]
    · rw [him']; simp

end FloerAnalysis.Link

end
