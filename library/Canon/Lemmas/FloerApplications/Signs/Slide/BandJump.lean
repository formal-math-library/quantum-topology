/-
The jumps of a function across the two strands of the band of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinZone
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.HS.SlideCore
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# The jump across a thin band

The thin slid circle meets the upright line in the middle between the old and the kept circle at
two angles `± bandAngle`, at the heights `± √ν` times the width of the pants.  Between them it
goes round the kept circle.  So the values at the two ends of a short upright segment there differ
by the change of the jumps between the two angles, and the window from the one to the other counts
the points of the slid circle to the right of the line.

## Main results

* `FarFloer.Signs.sub_eq_of_upright`: an upright segment across a curve in a disc.
* `FarFloer.Signs.bandAngle`, `FarFloer.Signs.thinCurve_bandAngle`: the two points of the band.
* `FarFloer.Signs.windowCount_bandAngle`: the census.
* `FarFloer.Signs.bandStrip_spec`: the points low over the gap.
* `FarFloer.Signs.notMem_bandAngle`: the two points are off the circles before the slide.
* `FarFloer.Signs.sub_eq_of_thinBand`: the jump across the band.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **An upright segment in a disc** that meets the curves only in the middle, at a point where
the plane curve under the disc moves to the right, finds the jump at its ends; where it moves to
the left, the opposite. -/
theorem sub_eq_of_upright {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {γ : ℝ → ℂ} {θ : ℝ} {g : ℂ} (hγ : HasDerivAt γ g θ)
    (hcγ : ∀ t, ψ (γ t) = c (Circle.exp t)) {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {n : ℤ} (hn : HasJump f c θ n)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {τ : ℝ} (hτ : 0 < τ)
    (hO : ∀ t ∈ Icc (-τ) τ, γ θ + t * Complex.I ∈ O)
    (hoff : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → ψ (γ θ + t * Complex.I) ∉ C) :
    (0 < g.re → f (ψ (γ θ + τ * Complex.I)) - f (ψ (γ θ + (-τ : ℝ) * Complex.I)) = n) ∧
      (g.re < 0 → f (ψ (γ θ + τ * Complex.I)) - f (ψ (γ θ + (-τ : ℝ) * Complex.I)) = -n) := by
  have hz : γ θ ∈ O := by simpa using hO 0 ⟨by linarith, hτ.le⟩
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (γ θ) with hL
  set x₀ := c (Circle.exp θ) with hx₀
  have hd := (h.mdifferentiableAt hz).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
    id_comp] at hd
  rw [hcγ θ] at hd
  have hd' : HasFDerivAt (chartAt ℂ x₀ ∘ ψ) L (γ θ) := hd.hasFDerivAt Filter.univ_mem
  have hvel : coordVelocity c x₀ (Circle.exp θ) = L g := by
    refine (hasDerivAt_coordVelocity hc (mem_chart_source ℂ x₀)).unique ?_
    refine (hd'.comp_hasDerivAt θ hγ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [hcγ]
  have hw : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (ψ (γ θ + t * Complex.I))) (L Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => γ θ + t * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (γ θ)
    exact hd'.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have him : (conj (L g) * L Complex.I).im = g.re * L.det := by
    have e : L g = g.re • L 1 + g.im • L Complex.I := by
      conv_lhs => rw [show g = g.re • (1 : ℂ) + g.im • Complex.I by simp [Complex.re_add_im]]
      rw [map_add, map_smul, map_smul]
    rw [det_eq_im_conj_mul, e]
    simp [Complex.mul_im]
    ring
  obtain ⟨hp, hn'⟩ := sub_eq_of_crossing_path hC hf hinj hc hv hn hloc (mem_chart_source ℂ x₀) hτ
    (σ := fun t => ψ (γ θ + t * Complex.I))
    (h.contMDiffOn.continuousOn.comp (by fun_prop) fun t ht => hO t ht) (by simp [hcγ]) hoff hw
  rw [hvel, him] at hp hn'
  have hdet : 0 < L.det := h.det_pos _ hz
  exact ⟨fun hg => hp (mul_pos hg hdet), fun hg => hn' (mul_neg_of_neg_of_pos hg hdet)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The abscissa in the middle between the old and the kept circle. -/
def bandMid : ℝ :=
  (B.shape.oldRight + B.shape.keptLeft) / 2

/-- The angle at which the upper strand of the thin band is over the middle. -/
def bandAngle (η : ℝ) : ℝ :=
  Real.arccos ((2 * bandMid B - (B.shape.oldLeft + η + (B.shape.keptRight + η))) /
    (B.shape.keptRight + η - (B.shape.oldLeft + η)))

variable {B} {ν η : ℝ} (P : IsThinParam B ν η)

/-- The abscissa of the thin slid circle at an angle. -/
theorem thinCurve_re (t : ℝ) : (thinCurve B ν η (Circle.exp t)).re =
    (B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 +
      (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 * Real.cos t := by
  simp [thinCurve, roundCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

include P

/-- The middle lies on the thin diameter, and the angle is that of it. -/
theorem bandAngle_spec : B.shape.oldLeft + η < bandMid B ∧
    bandMid B < B.shape.keptRight + η ∧ bandAngle B η ∈ Ioo 0 π ∧
    ∀ t, (thinCurve B ν η (Circle.exp t)).re - bandMid B =
      (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 *
        (Real.cos t - Real.cos (bandAngle B η)) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos
  simp only [oldWidth, keptWidth] at b1 b2
  set x := (2 * bandMid B - (B.shape.oldLeft + η + (B.shape.keptRight + η))) /
    (B.shape.keptRight + η - (B.shape.oldLeft + η)) with hx
  have hlr : 0 < B.shape.keptRight + η - (B.shape.oldLeft + η) := by linarith
  have hl : B.shape.oldLeft + η < bandMid B := by unfold bandMid; linarith
  have hr : bandMid B < B.shape.keptRight + η := by unfold bandMid; linarith
  have hx1 : -1 < x := by rw [hx, lt_div_iff₀ hlr]; linarith
  have hx2 : x < 1 := by rw [hx, div_lt_iff₀ hlr]; linarith
  refine ⟨hl, hr, ⟨Real.arccos_pos.2 hx2, (Real.arccos_le_pi x).lt_of_ne ?_⟩, fun t => ?_⟩
  · exact fun e => absurd (Real.arccos_eq_pi.1 e) (by linarith)
  · rw [thinCurve_re, bandAngle, ← hx, Real.cos_arccos hx1.le hx2.le, hx]
    field_simp
    ring

/-- Over the middle the band has height `√ν` times the width of the pants. -/
theorem mul_slidProfile_bandMid :
    (bandMid B - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - bandMid B) *
      slidProfile B ν η (bandMid B) = (√ν * outWidth B) ^ 2 := by
  obtain ⟨hl, hr, -, -⟩ := bandAngle_spec P
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have := P.η_le; have := P.η_pos
  have hσ : 8 * thinSigma B ν ≤ B.δ := by have := P.ν_unit; unfold thinSigma; linarith
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have H := P.isThinShape
  unfold slidProfile
  rw [mul_thinProfile ⟨hl, hr⟩,
    H.leftWeight_eq_zero (by unfold bandMid; linarith [H.pos]),
    H.rightWeight_eq_zero (by unfold bandMid; linarith [H.pos])]
  ring

/-- **The two points of the band.** -/
theorem thinCurve_bandAngle :
    thinCurve B ν η (Circle.exp (bandAngle B η)) =
        bandMid B + (√ν * outWidth B : ℝ) * Complex.I ∧
      thinCurve B ν η (Circle.exp (-bandAngle B η)) =
        bandMid B + (-(√ν * outWidth B) : ℝ) * Complex.I := by
  obtain ⟨hl, hr, hφ, hre⟩ := bandAngle_spec P
  have hlr : B.shape.oldLeft + η < B.shape.keptRight + η := hl.trans hr
  have hW : 0 < √ν * outWidth B := by
    obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
    refine mul_pos (Real.sqrt_pos.2 P.ν_pos) ?_
    simp only [oldWidth, keptWidth] at b1 b2
    unfold outWidth; linarith
  have key : ∀ t, (thinCurve B ν η (Circle.exp t)).re = bandMid B →
      (thinCurve B ν η (Circle.exp t)).im ^ 2 = (√ν * outWidth B) ^ 2 := fun t ht => by
    obtain ⟨-, h⟩ :=
      (mem_range_profileCurve_iff hlr (fun x _ => P.slidProfile_pos x) _).1
        (show thinCurve B ν η (Circle.exp t) ∈ range (profileMap (slidProfile B ν η) ∘
          roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η)) from ⟨_, rfl⟩)
    rw [h, ht, mul_slidProfile_bandMid P]
  have him : ∀ t, (thinCurve B ν η (Circle.exp t)).im =
      (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 * Real.sin t *
        √(slidProfile B ν η (thinCurve B ν η (Circle.exp t)).re) := fun t => by
    rw [thinCurve, comp_apply, profileMap_im, profileMap_re]
    simp [roundCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h1 : (thinCurve B ν η (Circle.exp (bandAngle B η))).re = bandMid B := by
    linarith [(hre (bandAngle B η)).trans (by rw [sub_self, mul_zero])]
  have h2 : (thinCurve B ν η (Circle.exp (-bandAngle B η))).re = bandMid B := by
    linarith [(hre (-bandAngle B η)).trans (by rw [Real.cos_neg, sub_self, mul_zero])]
  have hs : 0 < Real.sin (bandAngle B η) := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hp : ∀ x, 0 < (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 *
      Real.sin (bandAngle B η) * √(slidProfile B ν η x) := fun x =>
    mul_pos (mul_pos (by linarith) hs) (Real.sqrt_pos.2 (P.slidProfile_pos x))
  refine ⟨Complex.ext (by simpa using h1) ?_, Complex.ext (by simpa using h2) ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (key _ h1) with e | e
    · simpa using e
    · rw [him] at e; linarith [hp (thinCurve B ν η (Circle.exp (bandAngle B η))).re]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (key _ h2) with e | e
    · rw [him, Real.sin_neg] at e
      linarith [hp (thinCurve B ν η (Circle.exp (-bandAngle B η))).re]
    · simpa using e

/-- **The census.**  The window between the two angles holds the angles of the points to the
right of the middle and none of those to the left. -/
theorem windowCount_bandAngle (t : ℝ) :
    (bandMid B < (thinCurve B ν η (Circle.exp t)).re →
      windowCount (-bandAngle B η) (bandAngle B η) t = 1) ∧
    ((thinCurve B ν η (Circle.exp t)).re < bandMid B →
      windowCount (-bandAngle B η) (bandAngle B η) t = 0) := by
  obtain ⟨hl, hr, hφ, hre⟩ := bandAngle_spec P
  set φ := bandAngle B η
  obtain ⟨u, hu, hcu⟩ : ∃ u ∈ Ico (-φ) (-φ + 2 * π), Circle.exp u = Circle.exp t :=
    ⟨toIcoMod Real.two_pi_pos (-φ) t, toIcoMod_mem_Ico _ _ _, by
      rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos (-φ) t, zsmul_eq_mul,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]⟩
  have hR : 0 < (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 := by linarith
  rw [← windowCount_eq_of_exp_eq hcu, ← hcu]
  rcases lt_or_ge u φ with h | h
  · have h1 : windowCount (-φ) φ u = 1 :=
      windowCount_eq_one (by linarith [hφ.2]) ⟨hu.1, h⟩
    refine ⟨fun _ => h1, fun hlt => absurd hlt (not_lt.2 ?_)⟩
    have hc : Real.cos φ ≤ Real.cos u := by
      rw [← Real.cos_abs u]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφ.2.le (abs_le.2 ⟨hu.1, h.le⟩)
    linarith [hre u, mul_nonneg hR.le (sub_nonneg.2 hc)]
  · have h0 : windowCount (-φ) φ u = 0 := windowCount_eq_zero (by linarith [hφ.1]) ⟨h, hu.2⟩
    refine ⟨fun hlt => absurd hlt (not_lt.2 ?_), fun _ => h0⟩
    have hc : Real.cos u ≤ Real.cos φ := by
      rcases le_or_gt u π with h' | h'
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1.le h' h
      · rw [← Real.cos_two_pi_sub u]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1.le (by linarith)
          (by linarith [hu.2])
    linarith [hre u, mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.2 hc)]

omit P

/-- A point low over the gap between the old and the kept circle is in the window and off the
circles before the slide. -/
theorem bandStrip_spec {x y : ℝ} (hx : x ∈ Ioo B.shape.oldRight B.shape.keptLeft)
    (hy : |y| ≤ B.δ) :
    ((x : ℂ) + y * Complex.I) ∈ B.window ∧
      B.chart (x + y * Complex.I) ∉ circleSet B.coreCurve := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  set z : ℂ := x + y * Complex.I
  have hzre : z.re = x := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hy2 : y ^ 2 ≤ B.δ ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  obtain ⟨hx1, hx2⟩ := hx
  have hz : z ∈ B.window := B.pants_subset_window ⟨by
      rw [roundForm_eq, hzre, hzim]
      nlinarith [mul_le_mul (show 4 * B.δ ≤ x - B.shape.outLeft by linarith)
        (show 4 * B.δ ≤ B.shape.outRight - x by linarith) (by linarith) (by linarith)],
    by
      rw [roundForm_eq, hzre, hzim]
      nlinarith [mul_pos (show 0 < x - B.shape.oldLeft by linarith)
        (show 0 < x - B.shape.oldRight by linarith), sq_nonneg y],
    by
      rw [roundForm_eq, hzre, hzim]
      nlinarith [mul_pos (show 0 < B.shape.keptLeft - x by linarith)
        (show 0 < B.shape.keptRight - x by linarith), sq_nonneg y]⟩
  refine ⟨hz, fun hmem => ?_⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
  -- a round core misses the point
  have miss : ∀ {p q : ℝ}, range (roundCurve p q) ⊆ B.window → p < q → (q < x ∨ x < p) →
      B.chart z ∉ B.chart '' roundCircle p q := by
    rintro p q hw hpq hside ⟨w, hwc, he⟩
    rw [← range_roundCurve hpq] at hwc
    obtain rfl := B.isDisc.injOn (B.window_subset (hw hwc)) (B.window_subset hz) he
    rw [range_roundCurve hpq] at hwc
    have hwc' : roundForm p q z = 0 := hwc
    rw [roundForm_eq, hzre, hzim] at hwc'
    rcases hside with h | h <;>
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hpq), sq_nonneg y]
  by_cases hls : l = B.slid
  · subst hls
    rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt hδ] at hl
    exact miss (B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))) B.shape.old_lt (Or.inl hx1) hl
  by_cases hlk : l = B.kept
  · subst hlk
    rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt hδ] at hl
    exact miss (B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)) B.shape.kept_lt (Or.inr hx2) hl
  rw [B.range_coreCurve] at hl
  obtain ⟨θ, hθ⟩ := hl
  exact B.shell_window l hlk hls (θ, 0) (by simp) ⟨z, hz, hθ.symm⟩

include P

/-- A point of a short upright segment in the middle is in the window and off the cores, and it is
on the thin family only at the two heights of the band. -/
theorem bandSegment_spec {y : ℝ} (hy : |y| ≤ B.δ) :
    ((bandMid B : ℂ) + y * Complex.I) ∈ B.window ∧
      B.chart (bandMid B + y * Complex.I) ∉ circleSet B.coreCurve ∧
      (∀ l ≠ B.slid, B.chart (bandMid B + y * Complex.I) ∉ range (thinFamily B ν η l)) ∧
      (|y| ≠ √ν * outWidth B →
        B.chart (bandMid B + y * Complex.I) ∉ range (thinFamily B ν η B.slid)) := by
  obtain ⟨hl, hr, -, -⟩ := bandAngle_spec P
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have hη := P.η_pos; have := P.η_le
  simp only [oldWidth, keptWidth] at b1 b2
  set z : ℂ := bandMid B + y * Complex.I
  have hzre : z.re = bandMid B := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hx : bandMid B + 4 * B.δ < B.shape.keptLeft := by unfold bandMid; linarith
  obtain ⟨hz, hcores⟩ := bandStrip_spec (B := B) (x := bandMid B) (y := y)
    ⟨by unfold bandMid; linarith, by linarith⟩ hy
  -- a round circle of the window beside the middle misses the point
  have miss : ∀ {p q : ℝ}, range (roundCurve p q) ⊆ B.window → p < q →
      bandMid B < p → B.chart z ∉ B.chart '' roundCircle p q := by
    rintro p q hw hpq h ⟨w, hwc, he⟩
    rw [← range_roundCurve hpq] at hwc
    obtain rfl := B.isDisc.injOn (B.window_subset (hw hwc)) (B.window_subset hz) he
    rw [range_roundCurve hpq] at hwc
    have hwc' : roundForm p q z = 0 := hwc
    rw [roundForm_eq, hzre, hzim] at hwc'
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hpq), sq_nonneg y]
  have hsh : ∀ l : Fin d, l ≠ B.slid → l ≠ B.kept → ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 →
      B.chart z ∉ range (bandCurve B.shell v l) := fun l h1 h2 v hv hmem =>
    disjoint_left.1 (B.disjoint_bandCurve_window hv h2 h1) hmem (mem_image_of_mem _ hz)
  refine ⟨hz, hcores, fun l hls hmem => ?_, fun hne hmem => hne ?_⟩
  · by_cases hlk : l = B.kept
    · subst hlk
      have hlt : B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 := by linarith
      rw [thinFamily, thinFamilyAt, if_neg B.kept_ne, if_pos rfl, one_mul, range_comp,
        range_roundCurve hlt] at hmem
      exact miss (B.range_roundCurve_subset_window hlt
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)) hlt (by linarith) hmem
    · rw [thinFamily, thinFamilyAt, if_neg hls, if_neg hlk] at hmem
      exact hsh l hls hlk _ (by simp [abs_of_pos hη, P.η_lt]) hmem
  · rw [thinFamily_slid, range_comp] at hmem
    obtain ⟨w, hw, he⟩ := hmem
    have hwin : w ∈ B.window := by
      refine P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩ ?_
      simpa [thinCurve, movingProfile, profileMap] using hw
    obtain rfl := B.isDisc.injOn (B.window_subset hwin) (B.window_subset hz) he
    have h := (mem_range_profileCurve_iff (hl.trans hr) (fun x _ => P.slidProfile_pos x) _).1 hw
    rw [hzre, hzim, mul_slidProfile_bandMid P] at h
    rw [← abs_of_nonneg (show 0 ≤ √ν * outWidth B by
      refine mul_nonneg (Real.sqrt_nonneg _) ?_; unfold outWidth; linarith)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h.2

omit P

variable {a : Fin d → Circle → S} {ε : ℝ}

/-- The two points of the band are off `a` and the circles before the slide. -/
theorem notMem_bandAngle (P : IsThinParam B ν η) (hεδ : ε ≤ B.δ) (hε : √ν * outWidth B < ε)
    (hseg : ∀ y, |y| ≤ ε → B.chart (bandMid B + y * Complex.I) ∉ circleSet a) :
    thinFamily B ν η B.slid (Circle.exp (-bandAngle B η)) ∉
        circleSet a ∪ circleSet B.coreCurve ∧
      thinFamily B ν η B.slid (Circle.exp (bandAngle B η)) ∉
        circleSet a ∪ circleSet B.coreCurve := by
  have h0 : 0 ≤ √ν * outWidth B := by
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    unfold outWidth
    linarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
      B.shape.keptRight_lt]
  obtain ⟨hup, hdown⟩ := thinCurve_bandAngle P
  simp only [thinFamily_slid, comp_apply, hup, hdown, mem_union, not_or]
  exact ⟨⟨hseg _ (by rw [abs_neg, abs_of_nonneg h0]; exact hε.le),
      (bandSegment_spec P (by rw [abs_neg, abs_of_nonneg h0]; linarith)).2.1⟩,
    hseg _ (by rw [abs_of_nonneg h0]; exact hε.le),
    (bandSegment_spec P (by rw [abs_of_nonneg h0]; linarith)).2.1⟩

/-- **The jump across the band.**  A function that is constant off `a`, the circles before the
slide and the thin family changes along the upright segment in the middle by the jump at the
lower strand less that at the upper one. -/
theorem sub_eq_of_thinBand (P : IsThinParam B ν η) (ha : IsCurveFamily a)
    (hb : IsCurveFamily B.coreCurve) (hc : IsCurveFamily (thinFamily B ν η))
    (hεδ : ε ≤ B.δ) (hε : √ν * outWidth B < ε)
    (hseg : ∀ y, |y| ≤ ε → B.chart (bandMid B + y * Complex.I) ∉ circleSet a)
    {f : S → ℤ}
    (hf : ∀ u ∈ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \ circleSet (thinFamily B ν η),
      ∀ u' ∈ connectedComponentIn
        ((univ \ (circleSet a ∪ circleSet B.coreCurve)) \ circleSet (thinFamily B ν η)) u,
        f u' = f u)
    {m n : ℤ} (hm : HasJump f (thinFamily B ν η B.slid) (bandAngle B η) m)
    (hn : HasJump f (thinFamily B ν η B.slid) (-bandAngle B η) n) :
    f (B.chart (bandMid B + ε * Complex.I)) - f (B.chart (bandMid B + (-ε : ℝ) * Complex.I)) =
      n - m := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hl, hr, hφ, hre⟩ := bandAngle_spec P
  set c := thinFamily B ν η B.slid with hcdef
  set φ := bandAngle B η
  set h₀ := √ν * outWidth B with hh₀
  have h0 : 0 < h₀ := by
    refine mul_pos (Real.sqrt_pos.2 P.ν_pos) ?_
    unfold outWidth
    linarith [B.shape.outLeft_lt, B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt,
      B.shape.keptRight_lt]
  set C := (circleSet a ∪ circleSet B.coreCurve) ∪ circleSet (thinFamily B ν η) with hCdef
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → ∀ k,
      IsClosed (range (e k)) := fun he k => (isCompact_range (he.continuous k)).isClosed
  have hab : IsClosed (circleSet a ∪ circleSet B.coreCurve) :=
    (isClosed_iUnion_of_finite (hclosed ha)).union (isClosed_iUnion_of_finite (hclosed hb))
  have hCeq : (univ \ (circleSet a ∪ circleSet B.coreCurve)) \ circleSet (thinFamily B ν η) =
      Cᶜ := by
    ext u
    simp only [hCdef, Set.mem_sdiff, mem_univ, true_and, mem_compl_iff, mem_union]
    tauto
  rw [hCeq] at hf
  have hout : ∀ y, |y| ≤ ε → |y| ≠ h₀ → B.chart (bandMid B + y * Complex.I) ∉ C := fun y h1 h2 => by
    obtain ⟨-, hb', hc', hs'⟩ := bandSegment_spec P (h1.trans hεδ)
    rintro ((h | h) | h)
    · exact hseg y h1 h
    · exact hb' h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      by_cases hls : l = B.slid
      · exact hs' h2 (hls ▸ hl)
      · exact hc' l hls hl
  -- the plane curve moves against the sine
  have hd : ∀ t, ∃ g : ℂ, HasDerivAt (fun u : ℝ => thinCurve B ν η (Circle.exp u)) g t ∧
      g.re = -((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 * Real.sin t) := fun t => by
    have h1 : Differentiable ℝ fun u : ℝ =>
        roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η) (Circle.exp u) := by
      simp only [roundCurve, Circle.coe_exp]
      fun_prop
    have h2 : DifferentiableAt ℝ (fun u : ℝ => thinCurve B ν η (Circle.exp u)) t :=
      DifferentiableAt.comp (g := profileMap (slidProfile B ν η))
        (f := fun u : ℝ => roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η)
          (Circle.exp u)) t
        (((contDiffOn_profileMap' P.contDiff_slidProfile).differentiableOn (by simp)
          _ (P.slidProfile_pos _)).differentiableAt
            ((isOpen_lt continuous_const
              (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).mem_nhds
                (P.slidProfile_pos _))) (h1 t)
    refine ⟨_, h2.hasDerivAt, ?_⟩
    have e1 : HasDerivAt (fun u : ℝ => (thinCurve B ν η (Circle.exp u)).re) _ t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt
    refine e1.unique ?_
    simp only [thinCurve_re]
    simpa using ((Real.hasDerivAt_cos t).const_mul
      ((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2)).const_add
      ((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
  set τ := min (ε - h₀) h₀ / 2 with hτdef
  have hτ : 0 < τ := by
    have := lt_min (sub_pos.2 hε) h0
    positivity
  have hτ1 : τ < ε - h₀ := by
    have := min_le_left (ε - h₀) h₀; linarith [sub_pos.2 hε]
  have hτ2 : τ < h₀ := by
    have := min_le_right (ε - h₀) h₀; linarith
  -- near a point of the band the curves are the slid circle
  have hloc : ∀ s, c s ∉ circleSet a ∪ circleSet B.coreCurve →
      ∀ᶠ y in 𝓝 (c s), y ∈ C → y ∈ range c := fun s hs => by
    have hW : IsClosed ((circleSet a ∪ circleSet B.coreCurve) ∪
        ⋃ (l : Fin d) (_ : l ≠ B.slid), range (thinFamily B ν η l)) :=
      hab.union (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => hclosed hc l)
    have hnot : c s ∉ (circleSet a ∪ circleSet B.coreCurve) ∪
        ⋃ (l : Fin d) (_ : l ≠ B.slid), range (thinFamily B ν η l) := by
      rintro (h | h)
      · exact hs h
      · obtain ⟨l, hne, hl⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hc.disjoint hne) hl ⟨s, rfl⟩
    filter_upwards [hW.isOpen_compl.mem_nhds hnot] with y hy hyC
    rcases hyC with h | h
    · exact absurd (Or.inl h) hy
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      by_cases hls : l = B.slid
      · rw [hcdef, ← hls]; exact hl
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨l, hls, hl⟩)) hy
  obtain ⟨hup, hdown⟩ := thinCurve_bandAngle P
  obtain ⟨hoff, hoff'⟩ := notMem_bandAngle P hεδ hε hseg
  have hcc : ∀ t, B.chart (thinCurve B ν η (Circle.exp t)) = c (Circle.exp t) := fun t => by
    rw [hcdef, thinFamily_slid, comp_apply]
  have key : ∀ (t e : ℝ) (k : ℤ), thinCurve B ν η (Circle.exp t) = bandMid B + e * Complex.I →
      |e| = h₀ → c (Circle.exp t) ∉ circleSet a ∪ circleSet B.coreCurve → HasJump f c t k →
      (Real.sin t < 0 → f (B.chart (bandMid B + (e + τ : ℝ) * Complex.I)) -
          f (B.chart (bandMid B + (e - τ : ℝ) * Complex.I)) = k) ∧
        (0 < Real.sin t → f (B.chart (bandMid B + (e + τ : ℝ) * Complex.I)) -
          f (B.chart (bandMid B + (e - τ : ℝ) * Complex.I)) = -k) := by
    intro t e k he habs hoff hk
    obtain ⟨g, hg, hgre⟩ := hd t
    have hin : ∀ u ∈ Icc (-τ) τ, |e + u| ≤ ε := fun u hu =>
      (abs_add_le e u).trans (by linarith [abs_le.2 hu])
    obtain ⟨hp, hq⟩ := sub_eq_of_upright B.isDisc (hc.injective B.slid) (hc.contMDiff B.slid)
      (hc.velocity_ne_zero B.slid) hg hcc
      (hab.union (isClosed_iUnion_of_finite (hclosed hc))) hf hk (hloc _ hoff) hτ
      (fun u hu => by
        rw [he, show (bandMid B : ℂ) + e * Complex.I + u * Complex.I =
          bandMid B + (e + u : ℝ) * Complex.I by push_cast; ring]
        exact B.window_subset (bandSegment_spec P ((hin u hu).trans hεδ)).1)
      (fun u hu hu0 => by
        rw [he, show (bandMid B : ℂ) + e * Complex.I + u * Complex.I =
          bandMid B + (e + u : ℝ) * Complex.I by push_cast; ring]
        refine hout _ (hin u hu) fun habs' => hu0 ?_
        have := abs_lt.1 ((abs_le.2 hu).trans_lt hτ2)
        rcases (abs_eq h0.le).1 habs with rfl | rfl <;>
          rcases (abs_eq h0.le).1 habs' with h | h <;> linarith)
    simp only [he] at hp hq
    have e1 : (bandMid B : ℂ) + e * Complex.I + τ * Complex.I =
        bandMid B + (e + τ : ℝ) * Complex.I := by push_cast; ring
    have e2 : (bandMid B : ℂ) + e * Complex.I + (-τ : ℝ) * Complex.I =
        bandMid B + (e - τ : ℝ) * Complex.I := by push_cast; ring
    rw [e1, e2] at hp hq
    have hR : 0 < (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 := by linarith
    exact ⟨fun hs => hp (by rw [hgre]; nlinarith), fun hs => hq (by rw [hgre]; nlinarith)⟩
  have hlow := (key (-φ) (-h₀) n hdown (by rw [abs_neg, abs_of_pos h0]) hoff hn).1
    (by rw [Real.sin_neg]; linarith [Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2])
  have hhigh := (key φ h₀ m hup (abs_of_pos h0) hoff' hm).2
    (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
  -- the three parts of the segment beside the strands
  have part : ∀ p q : ℝ, p ≤ q → (∀ y ∈ Icc p q, |y| ≤ ε ∧ |y| ≠ h₀) →
      f (B.chart (bandMid B + q * Complex.I)) = f (B.chart (bandMid B + p * Complex.I)) :=
    fun p q hpq hpart => by
    have hcont : ContinuousOn (fun y : ℝ => B.chart (bandMid B + y * Complex.I)) (Icc p q) :=
      B.isDisc.contMDiffOn.continuousOn.comp (by fun_prop) fun y hy =>
        B.window_subset (bandSegment_spec P ((hpart y hy).1.trans hεδ)).1
    refine hf _ (hout _ (hpart p (left_mem_Icc.2 hpq)).1 (hpart p (left_mem_Icc.2 hpq)).2) _ ?_
    exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 hpq))
      (by rintro _ ⟨y, hy, rfl⟩; exact hout y (hpart y hy).1 (hpart y hy).2)
      (mem_image_of_mem _ (right_mem_Icc.2 hpq))
  have p1 := part (h₀ + τ) ε (by linarith) fun y hy =>
    ⟨by rw [abs_of_pos (by linarith [hy.1] : 0 < y)]; exact hy.2,
      by rw [abs_of_pos (by linarith [hy.1] : 0 < y)]; linarith [hy.1]⟩
  have p2 := part (-h₀ + τ) (h₀ - τ) (by linarith) fun y hy => by
    have : |y| < h₀ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact ⟨by linarith, this.ne⟩
  have p3 := part (-ε) (-h₀ - τ) (by linarith) fun y hy =>
    ⟨by rw [abs_of_neg (by linarith [hy.2] : y < 0)]; linarith [hy.1],
      by rw [abs_of_neg (by linarith [hy.2] : y < 0)]; linarith [hy.2]⟩
  linarith

end FarFloer.Signs
