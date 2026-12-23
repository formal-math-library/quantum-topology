/-
The corners of a pair of smooth families in the crossing charts of its system.
-/
import Canon.Bridge.Proofs.Sutured.Nice.PairSystem
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain

/-!
# The corners of a pair as quadrants

The quarter of a frame at a crossing lies, near the crossing, in one quadrant of the chart of the
system, and the corner to the left of an edge is on the positive side of the oriented band of its
curve when the edge runs forwards.

## Main definitions

* `Sutured.Nice.pairDart`: the dart of the system at a corner.

## Main results

* `Sutured.Nice.dartAt_pairDart`: where that dart is along the band.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open FloerAnalysis.Cells (area im_conj_mul_map endFamily endForward)
open scoped Manifold ContDiff Real ComplexConjugate

namespace Sutured.Nice

variable {M : Type*} {F : Frame M} {d k : ℕ}

/-- An oriented band has positive area in the complex charts. -/
theorem exists_band_area {e : ℝ × ℝ → F.Closed} (he : Nice.IsOrientedBand F.orientation e)
    (q : ℝ × ℝ) : ∃ B : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (chartAt ℂ (e q) ∘ e) B q ∧
      0 < (conj (B (1, 0)) * B (0, 1)).im := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q := he.1.contMDiff.mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (Frame.toPlane ∘ (chartAt ℂ (e q) ∘ e)) q := by
    have h := (mdifferentiableAt_iff _ _).1 hd |>.2
    simp only [mfld_simps, differentiableWithinAt_univ] at h
    exact h
  have h1 : DifferentiableAt ℝ (chartAt ℂ (e q) ∘ e) q := by
    have h := Frame.toPlane.symm.differentiableAt.comp q h2
    simpa [Function.comp_def] using h
  refine ⟨_, h1.hasFDerivAt, ?_⟩
  set B := fderiv ℝ (chartAt ℂ (e q) ∘ e) q
  set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((Frame.toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp B).comp
      (Nice.pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) with hT
  have hD : Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q =
      (Frame.toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp B := by
    rw [Canon.differential, hd.mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    exact (Frame.toPlane.hasFDerivAt.comp q h1.hasFDerivAt).fderiv
  have hpos : Canon.PreservesOrientation T.toLinearMap (Canon.euclideanOrientation 2)
      (Canon.euclideanOrientation 2) := by
    rw [hT, ← hD]
    exact (Canon.preservesOrientation_push Nice.pairEquiv.toLinearEquiv
      (Canon.euclideanOrientation 2)).comp (he.2 q)
  have hdet := (Canon.preservesOrientation_self_iff_det_pos _ _).1 hpos
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two] at hdet
  have hb : ∀ z : ℂ, Frame.toPlane z 0 = z.re ∧ Frame.toPlane z 1 = z.im := fun z => by
    simp [Frame.toPlane, OrthonormalBasis.repr_apply_apply]
  simp [LinearMap.toMatrix_apply, hT, fun z => (hb z).1, fun z => (hb z).2] at hdet
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linarith

variable (P : FloerAnalysis.Cells.CurvePair F.Closed d) (w : Fin k → F.Closed)

/-- The part of a quarter near its crossing lies in one quadrant. -/
theorem exists_quadrant (hT : (pairSystem P w).IsTransverse F.orientation) (e : P.Dart) :
    ∃ q : Fin 4, ∀ᶠ z in 𝓝 (e.1 : F.Closed), z ∈ P.quarter e →
      z ∈ (CurveSystem.dartChart hT e.1).chart.source ∧
        (CurveSystem.dartChart hT e.1).chart z ∈ CurveSystem.openQuadrant q := by
  classical
  set c := CurveSystem.dartChart hT e.1
  set χ := (P.frame e.1).chart
  have h0 : (0 : ℂ) ∈ χ.target := by rw [(P.frame e.1).target_eq]; simp
  have hcs : χ.symm 0 ∈ c.chart.source := by rw [(P.frame e.1).symm_zero]; exact c.mem_source
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds h0)
    ((χ.continuousAt_symm h0).preimage_mem_nhds (c.chart.open_source.mem_nhds hcs)))
  set A := HeegaardFloer.sector e.2 ∩ Metric.ball 0 r
  have hconv : Convex ℝ A := by
    refine Convex.inter ?_ (convex_ball 0 r)
    have : HeegaardFloer.sector e.2 = Metric.ball 0 1 ∩
      ({z | 0 < (z * (-Complex.I) ^ e.2.val).re} ∩ {z | 0 < (z * (-Complex.I) ^ e.2.val).im}) := by
      ext z; simp [HeegaardFloer.sector]
    rw [this]
    refine (convex_ball 0 1).inter (Convex.inter ?_ ?_)
    · exact convex_halfSpace_gt ⟨fun x y => by simp [add_mul], fun a x => by
        simp [mul_assoc, Complex.real_smul]⟩ _
    · exact convex_halfSpace_gt ⟨fun x y => by simp [add_mul], fun a x => by
        simp [mul_assoc, Complex.real_smul]⟩ _
  set T := χ.symm '' A
  have hsub : T ⊆ c.chart.source ∩ P.quarter e := by
    rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
    exact ⟨(hball hzr).2, z, hz, rfl⟩
  have hpre : IsPreconnected T := hconv.isPreconnected.image _
    (χ.continuousOn_symm.mono fun z hz => (hball hz.2).1)
  have hne : ∀ z ∈ T, c.chart z 0 ≠ 0 ∧ c.chart z 1 ≠ 0 := fun z hz => by
    have hoff := P.quarter_subset_off e (hsub hz).2
    exact ⟨fun h => (P.mem_off_iff.1 hoff true) ((c.beta_iff z (hsub hz).1).2 h),
      fun h => (P.mem_off_iff.1 hoff false) ((c.alpha_iff z (hsub hz).1).2 h)⟩
  let g : F.Closed → Fin 4 := fun z =>
    if h : ∃ q, c.chart z ∈ CurveSystem.openQuadrant q then h.choose else 0
  have hg : ∀ z ∈ T, c.chart z ∈ CurveSystem.openQuadrant (g z) := fun z hz => by
    have h := CurveSystem.exists_mem_openQuadrant (hne z hz).1 (hne z hz).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  have hcont : ContinuousOn g T := fun z hz => by
    refine (continuousWithinAt_const (b := g z)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds ((c.chart.continuousAt (hsub hz).1).preimage_mem_nhds
      ((CurveSystem.isOpen_openQuadrant _).mem_nhds (hg z hz))), self_mem_nhdsWithin] with y hy hyT
    exact CurveSystem.eq_of_mem_openQuadrant (hg y hyT) hy
  set z₀ := χ.symm (((r / 2) ⊓ (1 / 2) : ℝ) * ((1 + Complex.I) / 2 *
    FloerAnalysis.Cells.dir e.2))
  refine ⟨g z₀, ?_⟩
  have hz₀ : z₀ ∈ T := by
    have hs : 0 < (r / 2) ⊓ (1 / 2) := lt_min (half_pos hr) one_half_pos
    have hn : ‖((1 + Complex.I) / 2 * FloerAnalysis.Cells.dir e.2 : ℂ)‖ < 1 := by
      rw [norm_mul, show ‖FloerAnalysis.Cells.dir e.2‖ = 1 by simp [FloerAnalysis.Cells.dir],
        mul_one, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
      norm_num
    refine ⟨_, ⟨FloerAnalysis.Cells.mem_sector_iff_dir.2 ⟨?_, ?_, ?_⟩, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (min_le_right _ _ |>.trans (by norm_num))).trans_lt hn
    · rw [mul_left_comm, mul_left_comm (conj _), FloerAnalysis.Cells.conj_dir_mul_dir,
        Complex.re_ofReal_mul]
      exact mul_pos hs (by simp)
    · rw [mul_left_comm, mul_left_comm (conj _), FloerAnalysis.Cells.conj_dir_mul_dir,
        Complex.im_ofReal_mul]
      exact mul_pos hs (by simp)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_right hs.le hn.le).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hnear : χ.symm '' Metric.ball 0 r ∈ 𝓝 (e.1 : F.Closed) := by
    refine (χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      fun z hz => (hball hz).1).mem_nhds ⟨0, Metric.mem_ball_self hr, (P.frame e.1).symm_zero⟩
  filter_upwards [hnear] with z hz hzq
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, hba⟩ := hzq
  have hbt : b ∈ χ.target := by rw [(P.frame e.1).target_eq]; simpa using hb.1
  obtain rfl : b = a := χ.symm.injOn hbt (hball ha).1 hba
  have hzT : χ.symm b ∈ T := ⟨b, ⟨hb, ha⟩, rfl⟩
  exact ⟨(hball ha).2, hpre.constant hcont hzT hz₀ ▸ hg _ hzT⟩

/-- The quadrant of a corner in the chart of the system. -/
def pairQuadrant (hT : (pairSystem P w).IsTransverse F.orientation) (e : P.Dart) : Fin 4 :=
  (exists_quadrant P w hT e).choose

/-- The dart of the system at a corner. -/
def pairDart (hT : (pairSystem P w).IsTransverse F.orientation) (e : P.Dart) :
    (pairSystem P w).Dart :=
  (e.1, pairQuadrant P w hT e)

variable {P w} (G : (pairSystem P w).CurveFrame F.orientation)
  (hcore : ∀ a i t, G.core a i t = P.path (!a) i (2 * π * t))
include hcore

/-- The crossing of a dart is at its time. -/
theorem core_angleOf (e : P.Dart) :
    G.core (!P.family e) (P.curveIndex e) (P.angleOf e / (2 * π)) = e.1 := by
  rw [hcore, Bool.not_not, mul_div_cancel₀ _ Real.two_pi_pos.ne', P.path_angleOf]

/-- Along the edge of a dart the corner to its left is on the side of the band given by the
direction, the corner to its right on the other. -/
theorem eventually_band_mem_quarter (e : P.Dart) (v : Bool) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      0 < Nice.sgn (P.forward e) * u → 0 < Nice.sgn v * s →
        G.band (!P.family e) (P.curveIndex e) (P.angleOf e / (2 * π) + u, s) ∈
          P.quarter (if v = P.forward e then e else P.dartMap.rot.symm e) := by
  set a := !P.family e
  set i := P.curveIndex e
  set t := P.angleOf e / (2 * π)
  set σ := P.forward e
  set fr := P.frame e.1
  set χ := fr.chart
  set u₀ := FloerAnalysis.Cells.dir e.2
  have hsgn : FloerAnalysis.Cells.sgn σ = Nice.sgn σ := by cases σ <;> rfl
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |2 * π * u / fr.radius| < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [hsmall] with u hu
  by_cases hσu : 0 < Nice.sgn σ * u
  swap
  · exact Eventually.of_forall fun s h => absurd h hσu
  set s₀ := Nice.sgn σ * (2 * π * u) / fr.radius
  have hs₀ : 0 < s₀ := div_pos (by nlinarith [Real.pi_pos]) fr.radius_pos
  have hs₁ : |s₀| < 1 := by
    rw [show s₀ = Nice.sgn σ * (2 * π * u / fr.radius) from mul_div_assoc _ _ _, abs_mul,
      show |Nice.sgn σ| = 1 by cases σ <;> simp, one_mul]
    exact hu
  have hmemt : ∀ x : ℝ, |x| < 1 → (x : ℂ) * u₀ ∈ χ.target := fun x hx => by
    rw [fr.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖u₀‖ = 1 by simp [u₀, FloerAnalysis.Cells.dir], mul_one]
    exact hx
  have hpt : ∀ y : ℝ, |Nice.sgn σ * (2 * π * (y - t)) / fr.radius| < 1 →
      χ.symm (((Nice.sgn σ * (2 * π * (y - t)) / fr.radius : ℝ) : ℂ) * u₀) =
        G.band a i (y, 0) := fun y hy => by
    rw [fr.symm_dir e.2 _ hy]
    show _ = G.core a i y
    rw [hcore, Bool.not_not]
    show P.path (P.family e) i (P.angleOf e + fr.radius * (FloerAnalysis.Cells.sgn σ * _)) = _
    congr 1
    rw [hsgn]
    have hr0 : fr.radius ≠ 0 := fr.radius_pos.ne'
    field_simp
    rw [pow_two, Nice.sgn_mul_self, one_mul]
    simp only [t]
    field_simp
    ring
  set q : ℝ × ℝ := (t + u, 0)
  have hq : G.band a i q = χ.symm ((s₀ : ℂ) * u₀) := by
    have := hpt (t + u) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at this
    exact this.symm
  have hqs : G.band a i q ∈ χ.source := hq ▸ χ.map_target (hmemt _ hs₁)
  obtain ⟨B, hB, hBpos⟩ := exists_band_area (G.isOrientedBand a i) q
  obtain ⟨L, hL, hLpos⟩ := fr.isPositive _ hqs
  set g : ℝ × ℝ → ℂ := χ ∘ G.band a i
  have hgd : HasFDerivAt g (L.comp B) q := by
    refine (hL.comp q hB).congr_of_eventuallyEq ?_
    filter_upwards [(G.continuous_band a i).continuousAt.preimage_mem_nhds
      ((chartAt ℂ (G.band a i q)).open_source.mem_nhds (mem_chart_source ℂ _))] with z hz
    simp only [g, Function.comp_apply, (chartAt ℂ (G.band a i q)).left_inv hz]
    rfl
  -- the derivative along the core is a multiple of the direction
  set κ : ℝ := Nice.sgn σ * (2 * π) / fr.radius
  have h10 : L (B (1, 0)) = (κ : ℂ) * u₀ := by
    have h1 : HasDerivAt (fun y : ℝ => g (y, 0)) (L (B (1, 0))) (t + u) :=
      hgd.comp_hasDerivAt (t + u)
        ((hasDerivAt_id' (t + u)).prodMk (hasDerivAt_const (t + u) (0 : ℝ)))
    refine h1.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun y : ℝ => ((Nice.sgn σ * (2 * π * (y - t)) / fr.radius : ℝ) : ℂ) * u₀) ?_ ?_)
    · have := (((((hasDerivAt_id (t + u)).sub_const t).const_mul (2 * π)).const_mul
        (Nice.sgn σ)).div_const fr.radius).ofReal_comp.mul_const u₀
      simpa [κ, mul_assoc] using this
    · filter_upwards [ContinuousAt.eventually_lt (f := fun y : ℝ =>
        |Nice.sgn σ * (2 * π * (y - t)) / fr.radius|) (by fun_prop) continuousAt_const
        (by rwa [add_sub_cancel_left])] with y hy
      show χ (G.band a i (y, 0)) = _
      rw [← hpt y hy, χ.right_inv (hmemt _ hy)]
  have him : 0 < Nice.sgn σ * (conj u₀ * L (B (0, 1))).im := by
    have h := mul_pos hLpos hBpos
    rw [← im_conj_mul_map, h10, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul] at h
    have hk : κ * (conj u₀ * L (B (0, 1))).im =
        (2 * π / fr.radius) * (Nice.sgn σ * (conj u₀ * L (B (0, 1))).im) := by
      simp only [κ]; ring
    rw [hk] at h
    exact (mul_pos_iff_of_pos_left (div_pos Real.two_pi_pos fr.radius_pos)).1 h
  set f : ℝ → ℂ := fun s => conj u₀ * g (t + u, s) with hf
  have hf0 : f 0 = (s₀ : ℂ) := by
    show conj u₀ * χ (G.band a i q) = _
    rw [hq, χ.right_inv (hmemt _ hs₁), mul_left_comm, FloerAnalysis.Cells.conj_dir_mul_dir,
      mul_one]
  have hfd : HasDerivAt f (conj u₀ * L (B (0, 1))) 0 :=
    (hgd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (t + u)).prodMk
      (hasDerivAt_id' (0 : ℝ)))).const_mul _
  have hside : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < Nice.sgn σ * s * (f s).im :=
    Nice.eventually_mul_pos_of_hasDerivAt (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd)
      (by show (f 0).im = 0; rw [hf0, Complex.ofReal_im]) him
  have hre : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (f s).re :=
    (Complex.continuous_re.continuousAt.comp hfd.continuousAt).eventually_const_lt
      (by show 0 < (f 0).re; rw [hf0, Complex.ofReal_re]; exact hs₀)
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), G.band a i (t + u, s) ∈ χ.source :=
    ((G.continuous_band a i).comp (Continuous.prodMk_right (t + u))).continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds hqs)
  filter_upwards [hside, nhdsWithin_le_nhds hre, nhdsWithin_le_nhds hsrc] with s h1 h2 h3 _ hv
  set z := χ (G.band a i (t + u, s)) with hz
  have hball : z ∈ Metric.ball (0 : ℂ) 1 := fr.target_eq ▸ χ.map_source h3
  split_ifs with hvσ
  · refine ⟨z, FloerAnalysis.Cells.mem_sector_iff_dir.2 ⟨hball, h2, ?_⟩, χ.left_inv h3⟩
    rw [hvσ] at hv
    exact (mul_pos_iff_of_pos_left hv).1 (by rw [mul_assoc] at h1 ⊢; exact h1)
  · have hrot : P.dartMap.rot.symm e = (e.1, e.2 - 1) := by
      rw [Equiv.symm_apply_eq, FloerAnalysis.Cells.CurvePair.dartMap_rot, sub_add_cancel]
    rw [hrot]
    refine ⟨z, FloerAnalysis.Cells.mem_sector_iff_dir.2 ⟨hball, ?_⟩, χ.left_inv h3⟩
    have hd : FloerAnalysis.Cells.dir e.2 =
        Complex.I * FloerAnalysis.Cells.dir (e.2 - 1) := by
      rw [← FloerAnalysis.Cells.dir_add_one, sub_add_cancel]
    have hfs : f s = -Complex.I * (conj (FloerAnalysis.Cells.dir (e.2 - 1)) * z) := by
      show conj u₀ * z = _
      rw [show u₀ = Complex.I * FloerAnalysis.Cells.dir (e.2 - 1) from hd, map_mul, Complex.conj_I,
        mul_assoc]
    have hv' : Nice.sgn v = -Nice.sgn σ := by
      rcases Bool.eq_false_or_eq_true v with h | h <;>
        rcases Bool.eq_false_or_eq_true σ with h' | h' <;> simp [h, h'] at hvσ ⊢
    rw [hv', neg_mul, neg_pos] at hv
    rw [hfs] at h1 h2
    have him' : (f s).im < 0 := by
      rw [hfs]
      by_contra! hle
      exact absurd (mul_nonpos_of_nonpos_of_nonneg hv.le hle) (not_le.2 h1)
    rw [hfs] at him'
    simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im,
      neg_neg] at h2 him'
    exact ⟨by linarith, h2⟩

/-- Where the dart of a corner is along the band. -/
theorem dartAt_pairDart (e : P.Dart) (v : Bool) :
    G.DartAt (!P.family e) (P.curveIndex e) (P.angleOf e / (2 * π)) (P.forward e) v
      (pairDart P w G.isTransverse (if v = P.forward e then e else P.dartMap.rot.symm e)) := by
  set e' := if v = P.forward e then e else P.dartMap.rot.symm e
  have he' : e'.1 = e.1 := by
    simp only [e']
    split_ifs
    · rfl
    · rw [show P.dartMap.rot.symm e = (e.1, e.2 - 1) by
        rw [Equiv.symm_apply_eq, FloerAnalysis.Cells.CurvePair.dartMap_rot, sub_add_cancel]]
  set a := !P.family e
  set i := P.curveIndex e
  set t := P.angleOf e / (2 * π)
  have ht : t ∈ G.times a i := by
    show G.core a i t ∈ (pairSystem P w).crossings
    rw [core_angleOf G hcore]
    exact e.1.2
  obtain ⟨σ, hσ⟩ := G.exists_sign a i ht
  have hd := hσ (P.forward e) v
  set D : (pairSystem P w).Dart := (⟨_, ht⟩, CurveSystem.quad a (σ == P.forward e) (σ == v))
  have hD1 : D.1 = e'.1 := Subtype.ext ((core_angleOf G hcore e).trans (by rw [he']))
  suffices hq : D.2 = pairQuadrant P w G.isTransverse e' by
    exact (show D = pairDart P w G.isTransverse e' from Prod.ext hD1 hq) ▸ hd
  have hnear : ∀ᶠ z in 𝓝 (G.band a i (t, 0)), z ∈ P.quarter e' →
      z ∈ (CurveSystem.dartChart G.isTransverse e'.1).chart.source ∧
        (CurveSystem.dartChart G.isTransverse e'.1).chart z ∈
          CurveSystem.openQuadrant (pairQuadrant P w G.isTransverse e') := by
    rw [show G.band a i (t, 0) = (e'.1 : F.Closed) by rw [he']; exact core_angleOf G hcore e]
    exact (exists_quadrant P w G.isTransverse e').choose_spec
  obtain ⟨W, hW, hWo, hWt⟩ := eventually_nhds_iff.1 hnear
  have h0 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), G.band a i (t + u, 0) ∈ W :=
    nhdsWithin_le_nhds (((G.continuous_band a i).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (hWo.mem_nhds (by simpa using hWt)))
  obtain ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩, hupos⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul
    (P.forward e)).eventually ((hd.2.and (eventually_band_mem_quarter G hcore e v)).and h0)).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos (P.forward e))).exists
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), G.band a i (t + Nice.sgn (P.forward e) * u, s) ∈ W :=
    nhdsWithin_le_nhds (((G.continuous_band a i).comp
      (Continuous.prodMk_right _)).continuousAt.preimage_mem_nhds (hWo.mem_nhds hu3))
  obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hspos⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul v).eventually
    ((hu1.and hu2).and h1)).and (CurveSystem.CurveFrame.eventually_sgn_mul_pos v)).exists
  have hA := (hs1 hupos hspos).2
  rw [hD1] at hA
  exact CurveSystem.eq_of_mem_openQuadrant hA (hW _ hs3 (hs2 hupos hspos)).2

end Sutured.Nice
