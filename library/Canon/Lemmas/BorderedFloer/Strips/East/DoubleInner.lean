/-
The map on the piece of the half-plane of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleValues
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Mathlib.Analysis.Complex.Schwarz

/-!
# The map on the piece of two merging sheets

On the piece of the half-plane of a pair of merging discs the value in the chart at the puncture is
continuous, holomorphic off the punctures and small when the piece is small.  On the axis its
argument is constant between `-q`, the origin and `p`, so the map keeps to the arcs of the ends of
the chords, and at the two punctures it tends to the chords with the exponents of `p` and `-q`.

## Main results

* `BorderedFloer.Strips.East.hasChord_of_upperPower`: a map which is a power at a boundary point
  tends to the chord there.
* `BorderedFloer.Strips.East.DoublePair.innerCurve_spec`: the map lies in the chart.
* `BorderedFloer.Strips.East.DoublePair.innerCurve_mem_arc`: its boundary values.
* `BorderedFloer.Strips.East.DoublePair.hasChord_innerCurve`: its chords.
* `BorderedFloer.Strips.East.exists_innerValue_lt`: its values are small.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

section Chord

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]

/-- The imaginary part of the upper logarithm of a real number other than zero. -/
theorem upperLog_im_ofReal {s : ℝ} (hs : s ≠ 0) :
    (upperLog (s : ℂ)).im = if s < 0 then π else 0 := by
  split_ifs with h
  · exact upperLog_im_of_neg (z := (s : ℂ)) (by simp) (by simpa using h)
  · exact upperLog_im_of_pos (z := (s : ℂ)) (by simp)
      (by simpa using lt_of_le_of_ne (not_lt.1 h) (Ne.symm hs))

private theorem polar_exp (x : ℂ) :
    Complex.exp x = (‖Complex.exp x‖ : ℂ) * Complex.exp ((x.im : ℂ) * Complex.I) := by
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- **A power at a boundary point gives a chord.**  If in the chart at the puncture a map is
`exp (i α + g z) (z - x₀) ^ κ` on a half disc at the real point `x₀`, with `g` holomorphic and real
on the axis, it tends there to the chord between the angles `α` and `α + κ π`. -/
theorem hasChord_of_upperPower {u : X → H.Surface} {τ : ℂ → X} {g : ℂ → ℂ} {x₀ ρ α κ : ℝ}
    {i l : Fin (4 * k)} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hg : DifferentiableOn ℂ g (ball (x₀ : ℂ) ρ))
    (hgr : ∀ z ∈ ball (x₀ : ℂ) ρ, z.im = 0 → (g z).im = 0)
    (hτc : ContinuousOn τ (ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im}))
    (hτi : InjOn τ (ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im}))
    (hτn : ∀ δ > 0, δ ≤ ρ → τ '' (ball (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im}) ∈ 𝓝 (τ x₀))
    (hτb : ∀ z ∈ ball (x₀ : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im},
      (τ z ∈ (𝓡∂ 2).boundary X ↔ z.im = 0))
    (hu : ∀ z ∈ ball (x₀ : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}, z ≠ x₀ →
      u (τ z) ∈ H.endChart.source ∧
        H.endChart (u (τ z)) =
          Complex.exp ((α : ℂ) * Complex.I + g z) * upperPower κ (z - x₀))
    (hl : H.angle l = α) (hi : H.angle i = α + κ * π) :
    H.HasChord u (τ x₀) (i, l) := by
  have hπ := Real.pi_pos
  have hil : i < l := H.angle_spec.1.lt_iff_gt.1 (by rw [hl, hi]; nlinarith)
  have hx0 : (x₀ : ℂ) ∈ ball (x₀ : ℂ) ρ := mem_ball_self hρ
  have hga : AnalyticAt ℂ g x₀ := hg.analyticAt (isOpen_ball.mem_nhds hx0)
  obtain ⟨L, hLs⟩ := (hga.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨s, hs, hlip⟩ := hLs
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.mem_nhds_iff.1 hs
  set δ : ℝ := min (min δ₀ (ρ / 2)) (κ / ((L : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (half_pos hρ)) (div_pos hκ (by positivity))
  have hδρ : δ < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hLδ : (L : ℝ) * δ ≤ κ := by
    have h1 : δ * ((L : ℝ) + 1) ≤ κ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set Dc : Set ℂ := closedBall (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im} with hDcdef
  have hDc : Dc ⊆ ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im} := fun z hz =>
    ⟨closedBall_subset_ball hδρ hz.1, hz.2⟩
  have hballDc : ball (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im} ⊆ Dc :=
    inter_subset_inter_left _ ball_subset_closedBall
  have hx0Dc : (x₀ : ℂ) ∈ Dc := ⟨mem_closedBall_self hδ.le, show (0 : ℝ) ≤ (x₀ : ℂ).im by simp⟩
  set θ₀ : ℂ → ℝ := fun z => α + (g z).im + κ * (upperLog (z - x₀)).im
  -- the argument stays in the sector
  have hsector : ∀ z ∈ ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im}, z ≠ x₀ →
      θ₀ z ∈ Icc α (α + κ * π) := by
    intro z hz hz0
    set w := z - (x₀ : ℂ) with hw
    have hw0 : w ≠ 0 := sub_ne_zero.2 hz0
    have hwi : 0 ≤ w.im := sub_ofReal_im_nonneg hz.2 x₀
    have hwn : ‖w‖ < δ := by simpa [hw, dist_eq_norm] using hz.1
    set t := (upperLog w).im
    obtain ⟨ht0, htπ⟩ := upperLog_im_mem hwi
    have him : z.im = ‖w‖ * Real.sin t := by
      have h := congrArg Complex.im (exp_upperLog hw0)
      rw [Complex.exp_im, upperLog_re, Real.exp_log (norm_pos_iff.2 hw0)] at h
      simpa [hw] using h.symm
    have hre : ((z.re : ℂ)) ∈ ball (x₀ : ℂ) δ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h := Complex.abs_re_le_norm w
      rw [show w.re = z.re - x₀ by simp [hw]] at h
      linarith
    have hgim : |(g z).im| ≤ L * z.im := by
      have h := hlip.dist_le_mul z (hδ₀s (ball_subset_ball hδ₀' hz.1)) (z.re : ℂ)
        (hδ₀s (ball_subset_ball hδ₀' hre))
      rw [dist_eq_norm, dist_eq_norm,
        show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I from Complex.ext (by simp) (by simp),
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hz.2] at h
      have h2 := (Complex.abs_im_le_norm _).trans h
      rwa [Complex.sub_im, hgr _ (ball_subset_ball hδρ.le hre) (by simp), sub_zero] at h2
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ
    have hb : |(g z).im| ≤ κ * Real.sin t := hgim.trans <| by
      rw [him, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hsin
      exact (mul_le_mul_of_nonneg_left hwn.le L.2).trans hLδ
    have h1 := mul_le_mul_of_nonneg_left (Real.sin_le ht0) hκ.le
    have h2 := mul_le_mul_of_nonneg_left (Real.sin_le (x := π - t) (by linarith)) hκ.le
    rw [Real.sin_pi_sub] at h2
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    constructor <;> simp only [θ₀] <;> nlinarith
  refine ⟨hil, τ '' (ball (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im}), hτn δ hδ hδρ.le,
    θ₀ ∘ Function.invFunOn τ Dc, ?_, ?_, ?_⟩
  · have hinj : InjOn τ Dc := hτi.mono hDc
    have hinv : ContinuousOn (Function.invFunOn τ Dc) (τ '' Dc) := by
      refine continuousOn_iff_isClosed.2 fun F hF => ⟨τ '' (Dc ∩ F), ?_, ?_⟩
      · exact ((((isCompact_closedBall _ _).inter_right
          (isClosed_le continuous_const Complex.continuous_im)).inter_right
            hF).image_of_continuousOn
            (hτc.mono (inter_subset_left.trans hDc))).isClosed
      · ext y
        constructor
        · rintro ⟨hy, z, hz, rfl⟩
          rw [mem_preimage, hinj.leftInvOn_invFunOn hz] at hy
          exact ⟨⟨z, ⟨hz, hy⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
        · rintro ⟨⟨z, ⟨hz, hzF⟩, rfl⟩, -⟩
          exact ⟨by rwa [mem_preimage, hinj.leftInvOn_invFunOn hz], ⟨z, hz, rfl⟩⟩
    have hθc : ContinuousOn θ₀ (Dc \ {(x₀ : ℂ)}) := fun z hz => by
      have h1 : ContinuousAt g z := (hg.differentiableAt
        (isOpen_ball.mem_nhds (hDc hz.1).1)).continuousAt
      have h2 : ContinuousAt (fun y => upperLog (y - x₀)) z :=
        (differentiableAt_upperLog (sub_ofReal_im_nonneg hz.1.2 x₀)
          (sub_ne_zero.2 hz.2)).continuousAt.comp' (f := fun y : ℂ => y - x₀) (by fun_prop)
      exact ((continuousAt_const.add (Complex.continuous_im.continuousAt.comp h1)).add
        (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp h2))).continuousWithinAt
    refine hθc.comp (hinv.mono (sdiff_subset.trans (image_mono hballDc))) ?_
    rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    rw [hinj.leftInvOn_invFunOn (hballDc hz)]
    exact ⟨hballDc hz, fun h => hy (congrArg τ h)⟩
  · rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    have hz0 : z ≠ x₀ := fun h => hy (congrArg τ h)
    have hzD : z ∈ ball (x₀ : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im} := hDc (hballDc hz)
    obtain ⟨hsrc, hval⟩ := hu z hzD hz0
    refine ⟨hsrc, ?_, ?_⟩
    · rw [hval, upperPower_of_ne κ (sub_ne_zero.2 hz0), ← Complex.exp_add]
      conv_lhs => rw [polar_exp]
      simp only [Function.comp_apply, (hτi.mono hDc).leftInvOn_invFunOn (hballDc hz), θ₀]
      simp
    · simp only [Function.comp_apply, (hτi.mono hDc).leftInvOn_invFunOn (hballDc hz), hl, hi]
      exact hsector z hz hz0
  · intro U' hU' a ha
    have hev : ∀ᶠ z in 𝓝[ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im}] (x₀ : ℂ), τ z ∈ U' :=
      (hτc _ (hDc hx0Dc)).eventually hU'
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have key : ∀ e : ℝ, e ≠ 0 → |e| < min ε δ →
        ∃ r ∈ (U' ∩ τ '' (ball (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im}) ∩ (𝓡∂ 2).boundary X) \ {τ x₀},
          (θ₀ ∘ Function.invFunOn τ Dc) r = α + κ * (if e < 0 then π else 0) := by
      intro e he heε
      set z : ℂ := ((x₀ + e : ℝ) : ℂ) with hzdef
      have hd : dist z (x₀ : ℂ) = |e| := by
        rw [dist_eq_norm, hzdef, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          add_sub_cancel_left]
      have hzb : z ∈ ball (x₀ : ℂ) δ ∩ {z | 0 ≤ z.im} :=
        ⟨mem_ball.2 (hd ▸ heε.trans_le (min_le_right _ _)), show (0 : ℝ) ≤ z.im by simp [hzdef]⟩
      have hzD := hDc (hballDc hzb)
      have hz0 : z ≠ x₀ := fun h => he (by simpa [hzdef] using h)
      refine ⟨τ z, ⟨⟨⟨hεs ⟨mem_ball.2 (hd ▸ heε.trans_le (min_le_left _ _)), hzD⟩, z, hzb, rfl⟩,
        (hτb z hzD).2 (by simp [hzdef])⟩, fun h => hz0 (hτi hzD (hDc hx0Dc) h)⟩, ?_⟩
      simp only [Function.comp_apply, (hτi.mono hDc).leftInvOn_invFunOn (hballDc hzb), θ₀]
      rw [hgr z hzD.1 (by simp [hzdef]), show z - (x₀ : ℂ) = ((e : ℝ) : ℂ) by simp [hzdef],
        upperLog_im_ofReal he]
      ring
    have hm : 0 < min ε δ := lt_min hε hδ
    rcases ha with rfl | rfl
    · obtain ⟨r, hr, hrθ⟩ := key (-(min ε δ / 2)) (by linarith)
        (by rw [abs_neg, abs_of_pos (half_pos hm)]; linarith)
      exact ⟨r, hr, by rw [hrθ, if_pos (by linarith), hi]⟩
    · obtain ⟨r, hr, hrθ⟩ := key (min ε δ / 2) (by linarith)
        (by rw [abs_of_pos (half_pos hm)]; linarith)
      exact ⟨r, hr, by rw [hrθ, if_neg (by linarith), hl, mul_zero, add_zero]⟩

end Chord

/-- The derivative at the origin of a holomorphic function that is real on the axis is real, and
so are the slopes there. -/
theorem im_dslope_eq_zero {f : ℂ → ℂ} {R x : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hreal : ∀ s : ℝ, |s| < R → (f s).im = 0) (hx : |x| < R) : (dslope f 0 (x : ℂ)).im = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Complex.ofReal_zero, dslope_same]
    have h := (hf.differentiableAt (ball_mem_nhds 0 hR)).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => f s) (deriv f 0) 0 :=
      HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by simpa using h)
    have h2 : HasDerivAt (fun s : ℝ => (f s).im) (deriv f 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds (0 : ℝ) hR] with s hs
    exact hreal s (by simpa using hs)
  · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.2 hx0), slope_def_field, sub_zero,
      Complex.div_ofReal_im, Complex.sub_im, hreal x hx]
    have h0 := hreal 0 (by simpa using hR)
    rw [Complex.ofReal_zero] at h0
    simp [h0]

/-- A function of a pair is real on the axis with the pair. -/
theorem pairFunction_im {η₁ η₂ : ℂ → ℂ} {p q R x : ℝ} (hR : 0 < R)
    (h₁ : DifferentiableOn ℂ η₁ (ball 0 R)) (h₂ : DifferentiableOn ℂ η₂ (ball 0 R))
    (hreal : ∀ s : ℝ, |s| < R → (η₁ s).im = 0 ∧ (η₂ s).im = 0)
    (hx : ‖doubleCover p q (x : ℂ)‖ < R) : (pairFunction η₁ η₂ p q x).im = 0 := by
  have hc : doubleCover p q (x : ℂ) = ((x + (q - p) - p * q / x : ℝ) : ℂ) := by
    simp [doubleCover]
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hx
  have hd := im_dslope_eq_zero (f := fun w => η₁ w - η₂ w) hR (h₁.sub h₂)
    (fun s hs => by rw [Complex.sub_im, (hreal s hs).1, (hreal s hs).2, sub_zero]) hx
  have hz : ((x : ℂ) + ((p * q : ℝ) : ℂ) / x).im = 0 := by simp
  simp only [pairFunction, hc, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, (hreal _ hx).1,
    (hreal _ hx).2, hd, hz]
  simp

private theorem eventually_differentiableAt_upperLog {z₀ : ℂ} (hi : 0 ≤ z₀.im) (h0 : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ upperLog z := by
  have hs : -Complex.I * z₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hi.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using fun e => h0 (Complex.ext e h.symm))
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds hs)] with z hz
  exact ((differentiableAt_id.const_mul (-Complex.I)).clog hz).add_const _

private theorem exists_ball_of_im {p : ℂ → Prop} {x : ℝ} (h : ∀ᶠ z in 𝓝 (x : ℂ), p z) :
    ∃ ρ > 0, ∀ z ∈ ball (x : ℂ) ρ, p z :=
  Metric.eventually_nhds_iff_ball.1 h

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace DoublePair

variable (D : DoublePair M t₀) {η : Fin M.cover.size → TR.StripSections 1 p} {s : ℝ × ℝ}

/-- The function of the pair of readings. -/
private def innerPair (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) : ℂ → ℂ :=
  pairFunction (D.reading η true)
    (fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0)) s.1 s.2

private theorem rIn_le : D.cut.rIn ≤ D.radius := (D.cut.rIn_lt_rOut.trans D.cut_lt).le

/-- The glued piece lies where the readings are defined. -/
theorem norm_doubleCover_lt {z : ℂ} (hz : z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius)) :
    ‖doubleCover s.1 s.2 z‖ < D.cut.rIn := by
  refine hz.2.2.trans_lt ?_
  have := D.cut.rIn_pos
  simp only [gluingRadius]
  linarith

/-- The readings are real on the axis. -/
theorem reading_im (k : Bool) {x : ℝ} (hx : |x| < D.radius) : (D.reading η k x).im = 0 := by
  rw [reading, upperReflect_of_nonneg (by simp), Complex.add_im,
    (D.spec k).holomorphic.2 _ (by simpa using hx) (by simp), D.sectionValue_im (by simp),
    add_zero]

private theorem innerPair_im (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    {x : ℝ} (hx : ‖doubleCover s.1 s.2 (x : ℂ)‖ < D.cut.rIn) : (D.innerPair s η x).im = 0 := by
  refine pairFunction_im D.cut.rIn_pos (hη true) ((hη false).add_const _) (fun y hy => ?_) hx
  have hy' : |y| < D.radius := hy.trans_le D.rIn_le
  have h0 : ∀ k, (D.reading η k 0).im = 0 := fun k => by
    simpa using D.reading_im (η := η) k (x := 0) (by simpa using (D.spec true).radius.1)
  simp [D.reading_im _ hy', h0]

private theorem differentiableAt_innerPair
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn)) {z : ℂ} (hz : z ≠ 0)
    (hc : ‖doubleCover s.1 s.2 z‖ < D.cut.rIn) : DifferentiableAt ℂ (D.innerPair s η) z :=
  differentiableAt_pairFunction (hη true) ((hη false).add_const _) hz hc

/-- The value is an exponential off the punctures, also at `-q` when there is none. -/
theorem innerValue_eq_exp {z : ℂ} (hz : z ≠ 0) (hp : z ≠ s.1)
    (hq : D.right = 0 ∨ z ≠ -(s.2 : ℂ)) :
    D.innerValue s η z = Complex.exp ((D.angle : ℂ) * Complex.I +
      doubleLog s.1 s.2 D.left D.right D.lower z + pairFunction (D.reading η true)
        (fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0)) s.1 s.2 z) := by
  rcases hq with h | h
  · rw [innerValue, h, upperPower_zero_left, mul_one, upperPower_of_ne _ (sub_ne_zero.2 hp),
      upperPower_of_ne _ hz, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, doubleLog]
    congr 1
    push_cast
    ring
  · exact D.innerValue_of_ne hz hp h

/-- **(a) The value is continuous**, also at the punctures. -/
theorem continuousAt_innerValue
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn)) {z : ℂ} (hzi : 0 ≤ z.im)
    (hz : z ≠ 0) (hc : ‖doubleCover s.1 s.2 z‖ < D.cut.rIn) :
    ContinuousAt (D.innerValue s η) z := by
  have h1 : ContinuousAt (fun y : ℂ => upperPower D.left (y - s.1)) z :=
    (continuousAt_upperPower D.exponents.1.le (sub_ofReal_im_nonneg hzi s.1)).comp'
      (f := fun y : ℂ => y - s.1) (by fun_prop)
  have h2 : ContinuousAt (fun y : ℂ => upperPower D.right (y + s.2)) z :=
    (continuousAt_upperPower D.exponents.2.1 (z := z + s.2) (by simpa using hzi)).comp'
      (f := fun y : ℂ => y + s.2) (by fun_prop)
  have h3 : ContinuousAt (fun y : ℂ => (upperPower D.lower y)⁻¹) z :=
    (differentiableAt_upperPower _ hzi hz).continuousAt.inv₀ (by simp [upperPower_eq_zero_iff, hz])
  exact ((continuousAt_const.add (D.differentiableAt_innerPair hη hz hc).continuousAt).cexp).mul
    ((h1.mul h2).mul h3)

/-- The value is continuous on the piece. -/
theorem continuousOn_innerValue
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn)) :
    ContinuousOn (D.innerValue s η) (doublePiece s.1 s.2 (2 * D.gluingRadius)) := fun _ hz =>
  (D.continuousAt_innerValue hη hz.1 hz.2.1 (D.norm_doubleCover_lt hz)).continuousWithinAt

/-- It is holomorphic off the punctures. -/
theorem differentiableAt_innerValue
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn)) {z : ℂ} (hzi : 0 ≤ z.im)
    (hz : z ≠ 0) (hp : z ≠ s.1) (hq : D.right = 0 ∨ z ≠ -(s.2 : ℂ))
    (hc : ‖doubleCover s.1 s.2 z‖ < D.cut.rIn) : DifferentiableAt ℂ (D.innerValue s η) z := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => upperPower D.left (y - s.1)) z :=
    (differentiableAt_upperPower _ (sub_ofReal_im_nonneg hzi s.1) (sub_ne_zero.2 hp)).comp z
      (f := fun y : ℂ => y - s.1) (differentiableAt_id.sub_const _)
  have h2 : DifferentiableAt ℂ (fun y : ℂ => upperPower D.right (y + s.2)) z := by
    rcases hq with h | h
    · simp [h]
    · exact (differentiableAt_upperPower _ (z := z + s.2) (by simpa using hzi)
        (fun e => h (eq_neg_of_add_eq_zero_left e))).comp z (f := fun y : ℂ => y + s.2)
          (differentiableAt_id.add_const _)
  exact (((differentiableAt_const _).add (D.differentiableAt_innerPair hη hz hc)).cexp).mul
    ((h1.mul h2).mul ((differentiableAt_upperPower _ hzi hz).inv
      (by simp [upperPower_eq_zero_iff, hz])))

/-- **The map lies in the chart and in `V`** where the value is small, is there that value, and is
at the puncture exactly at the punctures. -/
theorem innerCurve_spec {z : ℂ} (hz : z ≠ 0)
    (hsmall : ‖D.innerValue s η z‖ < M.size * Real.exp M.radius) :
    D.innerCurve s η z ∈ H.endChart.source ∩ V ∧
      H.endChart (D.innerCurve s η z) = D.innerValue s η z ∧
      (D.innerCurve s η z = H.puncture ↔
        z = s.1 ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ))) := by
  have ht : D.innerValue s η z ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact hsmall.trans M.east_spec.2.2.1
  have hsrc : D.innerCurve s η z ∈ H.endChart.source := H.endChart.map_target ht
  have hval : H.endChart (D.innerCurve s η z) = D.innerValue s η z := H.endChart.right_inv ht
  refine ⟨⟨hsrc, M.east_spec.2.2.2.1 _ hsrc (by rwa [hval])⟩, hval, ?_⟩
  rw [← D.innerValue_eq_zero_iff (η := η) hz, ← hval]
  exact ⟨fun e => by rw [e, H.endChart_spec.2.1],
    fun e => H.endChart.injOn hsrc H.endChart_spec.1 (e.trans H.endChart_spec.2.1.symm)⟩

/-- The map is continuous on the piece where the value is small. -/
theorem continuousOn_innerCurve
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    (hsmall : ∀ z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius),
      ‖D.innerValue s η z‖ < M.size * Real.exp M.radius) :
    ContinuousOn (D.innerCurve s η) (doublePiece s.1 s.2 (2 * D.gluingRadius)) :=
  H.endChart.continuousOn_symm.comp (D.continuousOn_innerValue hη) fun z hz => by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact (hsmall z hz).trans M.east_spec.2.2.1

/-- **(b) On the axis the argument is constant between the punctures and the origin.** -/
theorem innerValue_axis (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    {x : ℝ} (hx : x ≠ 0) (hxp : x ≠ s.1) (hxq : D.right = 0 ∨ x ≠ -s.2)
    (hc : ‖doubleCover s.1 s.2 (x : ℂ)‖ < D.cut.rIn) :
    D.innerValue s η x = (‖D.innerValue s η x‖ : ℂ) *
      Complex.exp (((D.angle + π * ((if x < s.1 then D.left else 0) +
        (if x < -s.2 then D.right else 0) - if x < 0 then D.lower else 0) : ℝ) : ℂ) *
          Complex.I) := by
  rw [D.innerValue_eq_exp (Complex.ofReal_ne_zero.2 hx) (by exact_mod_cast hxp)
    (hxq.imp_right fun h => by exact_mod_cast h)]
  conv_lhs => rw [polar_exp]
  congr 4
  have hp' : (upperLog ((x : ℂ) - s.1)).im = if x - s.1 < 0 then π else 0 := by
    rw [← Complex.ofReal_sub]
    exact upperLog_im_ofReal (sub_ne_zero.2 hxp)
  have hb : D.right * (upperLog ((x : ℂ) + s.2)).im =
      π * if x < -s.2 then D.right else 0 := by
    rcases hxq with h | h
    · simp [h]
    · rw [← Complex.ofReal_add, upperLog_im_ofReal fun e => h (by linarith)]
      split_ifs <;> first | ring1 | (exfalso; linarith)
  have hP := D.innerPair_im hη hc
  rw [innerPair] at hP
  simp only [Complex.add_im, Complex.mul_im, doubleLog, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one, hP, hp',
    upperLog_im_ofReal hx, hb, sub_neg]
  split_ifs <;> ring

/-- The chords `cs` have the angles and exponents of the two sheets. -/
theorem angle_chords {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hangle : ∀ b, H.angle (cs b).2 =
      if b then D.angle else D.angle + (D.left - D.lower) * π)
    (hexp : ∀ b, exponent H (cs b) = if b then D.left + D.right - D.lower else D.lower) :
    H.angle (cs true).1 = D.angle + (D.left + D.right - D.lower) * π ∧
      H.angle (cs true).2 = D.angle ∧
      H.angle (cs false).1 = D.angle + D.left * π ∧
      H.angle (cs false).2 = D.angle + (D.left - D.lower) * π := by
  have he : ∀ b, H.angle (cs b).1 = H.angle (cs b).2 + exponent H (cs b) * π := fun b => by
    rw [exponent, div_mul_cancel₀ _ Real.pi_ne_zero]
    ring
  have h1 := he true
  have h2 := he false
  rw [hangle, hexp] at h1 h2
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  refine ⟨h1, by simpa using hangle true, ?_, by simpa using hangle false⟩
  rw [h2]
  ring

/-- **The boundary values**: above `p` the final point of the first chord, between the origin and
`p` the initial point of the second, between `-q` and the origin its final point, below `-q` the
initial point of the first; without a puncture at `-q` the last two are one angle. -/
theorem innerCurve_mem_arc (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hangle : ∀ b, H.angle (cs b).2 =
      if b then D.angle else D.angle + (D.left - D.lower) * π)
    (hexp : ∀ b, exponent H (cs b) = if b then D.left + D.right - D.lower else D.lower)
    (hp : 0 < s.1) (hq : 0 < s.2) {x : ℝ} (hx : x ≠ 0)
    (hc : ‖doubleCover s.1 s.2 (x : ℂ)‖ < D.cut.rIn)
    (hsmall : ‖D.innerValue s η x‖ < M.size * Real.exp M.radius) :
    (s.1 < x → D.innerCurve s η x ∈ range (H.arc (Z.matching (cs true).2))) ∧
      (0 < x → x < s.1 → D.innerCurve s η x ∈ range (H.arc (Z.matching (cs false).1))) ∧
      (-s.2 < x → x < 0 → D.innerCurve s η x ∈ range (H.arc (Z.matching (cs false).2))) ∧
      (D.right = 0 → x < 0 → D.innerCurve s η x ∈ range (H.arc (Z.matching (cs false).2))) ∧
      (x < -s.2 → D.innerCurve s η x ∈ range (H.arc (Z.matching (cs true).1))) := by
  obtain ⟨a1, a2, a3, a4⟩ := D.angle_chords hangle hexp
  obtain ⟨⟨hsrc, -⟩, hval, -⟩ := D.innerCurve_spec (Complex.ofReal_ne_zero.2 hx) hsmall
  have key : x ≠ s.1 → (D.right = 0 ∨ x ≠ -s.2) → ∀ j : Fin (4 * k),
      H.angle j = D.angle + π * ((if x < s.1 then D.left else 0) +
        (if x < -s.2 then D.right else 0) - if x < 0 then D.lower else 0) →
      D.innerCurve s η x ∈ range (H.arc (Z.matching j)) := fun h1 h2 j hj => by
    refine CurveOccupancy.mem_arc_of_polar hsrc ?_
    rw [hval, hj]
    exact D.innerValue_axis hη hx h1 h2 hc
  refine ⟨fun h => ?_, fun h0 h => ?_, fun h h0 => ?_, fun hr h0 => ?_, fun h => ?_⟩
  · refine key h.ne' (.inr (by linarith)) _ ?_
    rw [a2, if_neg h.not_gt, if_neg (by linarith), if_neg (by linarith)]
    ring
  · refine key h.ne (.inr (by linarith)) _ ?_
    rw [a3, if_pos h, if_neg (by linarith), if_neg (by linarith)]
    ring
  · refine key (by linarith) (.inr h.ne') _ ?_
    rw [a4, if_pos (by linarith), if_neg h.not_gt, if_pos h0]
    ring
  · refine key (by linarith) (.inl hr) _ ?_
    rw [a4, if_pos (by linarith), if_pos h0, hr, ite_self]
    ring
  · refine key (by linarith) (.inr h.ne) _ ?_
    rw [a1, if_pos (by linarith), if_pos h, if_pos (by linarith)]
    ring

/-- Off the punctures the boundary of the piece goes to the α-curves. -/
theorem innerCurve_mem_alphaSet (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hangle : ∀ b, H.angle (cs b).2 =
      if b then D.angle else D.angle + (D.left - D.lower) * π)
    (hexp : ∀ b, exponent H (cs b) = if b then D.left + D.right - D.lower else D.lower)
    (hp : 0 < s.1) (hq : 0 < s.2) {x : ℝ} (hx : x ≠ 0) (hxp : x ≠ s.1)
    (hxq : D.right = 0 ∨ x ≠ -s.2) (hc : ‖doubleCover s.1 s.2 (x : ℂ)‖ < D.cut.rIn)
    (hsmall : ‖D.innerValue s η x‖ < M.size * Real.exp M.radius) :
    D.innerCurve s η x ∈ H.alphaSet := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.innerCurve_mem_arc hη hangle hexp hp hq hx hc hsmall
  have hsub : ∀ j, D.innerCurve s η x ∈ range (H.arc j) → D.innerCurve s η x ∈ H.alphaSet :=
    fun j h => .inr (mem_iUnion.2 ⟨j, h⟩)
  rcases lt_or_gt_of_ne hxp with h | h
  · rcases lt_or_gt_of_ne hx with h0 | h0
    · rcases hxq with hr | hne
      · exact hsub _ (h4 hr h0)
      · rcases lt_or_gt_of_ne hne with hl | hl
        · exact hsub _ (h5 hl)
        · exact hsub _ (h3 hl h0)
    · exact hsub _ (h2 h0 h)
  · exact hsub _ (h1 h)

/-- **(c) The chords at the punctures of the piece**, for a surface that has the piece as a
part. -/
theorem hasChord_innerCurve {X' : Type} [TopologicalSpace X'] [T2Space X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] {u' : X' → H.Surface} {τ : ℂ → X'}
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hangle : ∀ b, H.angle (cs b).2 =
      if b then D.angle else D.angle + (D.left - D.lower) * π)
    (hexp : ∀ b, exponent H (cs b) = if b then D.left + D.right - D.lower else D.lower)
    (hp : 0 < s.1) (hq : 0 < s.2)
    (hτc : ContinuousOn τ (doublePiece s.1 s.2 (2 * D.gluingRadius)))
    (hτi : InjOn τ (doublePiece s.1 s.2 (2 * D.gluingRadius)))
    (hτo : ∀ O : Set ℂ, IsOpen O → IsOpen (τ '' {z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius) |
      z ∈ O ∧ ‖doubleCover s.1 s.2 z‖ < 2 * D.gluingRadius}))
    (hτb : ∀ z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius),
      ‖doubleCover s.1 s.2 z‖ < 2 * D.gluingRadius →
        (τ z ∈ (𝓡∂ 2).boundary X' ↔ z.im = 0))
    (hu : ∀ z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius), u' (τ z) = D.innerCurve s η z)
    (hsmall : ∀ z ∈ doublePiece s.1 s.2 (2 * D.gluingRadius),
      ‖D.innerValue s η z‖ < M.size * Real.exp M.radius) :
    H.HasChord u' (τ (s.1 : ℂ)) ((cs false).1, (cs true).2) ∧
      (D.right ≠ 0 → H.HasChord u' (τ (-(s.2 : ℂ))) ((cs true).1, (cs false).2)) := by
  obtain ⟨a1, a2, a3, a4⟩ := D.angle_chords hangle hexp
  set r₂ := 2 * D.gluingRadius with hr₂
  have hr₂0 : 0 < r₂ := by
    have := D.cut.rIn_pos
    simp only [hr₂, gluingRadius]
    linarith
  have hr₂R : r₂ < D.cut.rIn := by
    have := D.cut.rIn_pos
    simp only [hr₂, gluingRadius]
    linarith
  -- the half discs about the preimages of the height
  have near : ∀ x₀ : ℝ, x₀ ≠ 0 → doubleCover s.1 s.2 (x₀ : ℂ) = 0 →
      ∀ d : ℝ, d ≠ x₀ → ∀ᶠ z : ℂ in 𝓝 (x₀ : ℂ), z ≠ 0 ∧ z ≠ d ∧
        ‖doubleCover s.1 s.2 z‖ < r₂ ∧ DifferentiableAt ℂ upperLog z ∧
        DifferentiableAt ℂ upperLog (z - (d : ℂ)) ∧ (z.re - d) * (x₀ - d) > 0 ∧ z.re * x₀ > 0 := by
    intro x₀ hx₀ hcov d hd
    have hne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₀
    refine (eventually_ne_nhds hne).and ((eventually_ne_nhds (by exact_mod_cast hd.symm)).and
      (Eventually.and ?_ ((eventually_differentiableAt_upperLog (by simp) hne).and
        (Eventually.and ?_ (Eventually.and ?_ ?_)))))
    · exact (hasDerivAt_doubleCover hne).continuousAt.norm.eventually_lt continuousAt_const
        (by simpa [hcov] using hr₂0)
    · exact (continuous_sub_right (d : ℂ)).continuousAt.eventually
        (eventually_differentiableAt_upperLog (z₀ := (x₀ : ℂ) - d) (by simp)
          (sub_ne_zero.2 (by exact_mod_cast hd.symm)))
    · refine continuousAt_const.eventually_lt (f := fun _ => (0 : ℝ)) (by fun_prop) ?_
      simpa using mul_self_pos.2 (sub_ne_zero.2 hd.symm)
    · refine continuousAt_const.eventually_lt (f := fun _ => (0 : ℝ)) (by fun_prop) ?_
      simpa using mul_self_pos.2 hx₀
  have chord : ∀ (x₀ ρ κ α : ℝ) (g : ℂ → ℂ) (i l : Fin (4 * k)), 0 < ρ → 0 < κ →
      DifferentiableOn ℂ g (ball (x₀ : ℂ) ρ) →
      (∀ z ∈ ball (x₀ : ℂ) ρ, z.im = 0 → (g z).im = 0) →
      (∀ z ∈ ball (x₀ : ℂ) ρ, z ≠ 0 ∧ ‖doubleCover s.1 s.2 z‖ < r₂) →
      (∀ z ∈ ball (x₀ : ℂ) ρ, 0 ≤ z.im → z ≠ x₀ → D.innerValue s η z =
        Complex.exp ((α : ℂ) * Complex.I + g z) * upperPower κ (z - x₀)) →
      H.angle l = α → H.angle i = α + κ * π → H.HasChord u' (τ x₀) (i, l) := by
    intro x₀ ρ κ α g i l hρ hκ hg hgr hin hval hl hi
    have hsub : ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im} ⊆ doublePiece s.1 s.2 r₂ := fun z hz =>
      ⟨hz.2, (hin z hz.1).1, (hin z hz.1).2.le⟩
    have hx₀m : (x₀ : ℂ) ∈ ball (x₀ : ℂ) ρ ∩ {z | 0 ≤ z.im} :=
      ⟨mem_ball_self hρ, show (0 : ℝ) ≤ (x₀ : ℂ).im by simp⟩
    refine hasChord_of_upperPower hρ hκ hg hgr (hτc.mono hsub) (hτi.mono hsub)
      (fun δ hδ hδρ => ?_) (fun z hz => hτb z (hsub hz) (hin z hz.1).2) (fun z hz hne => ?_) hl hi
    · refine mem_of_superset ((hτo _ (isOpen_ball (x := (x₀ : ℂ)) (ε := δ))).mem_nhds
        ⟨x₀, ⟨hsub hx₀m, mem_ball_self hδ, (hin _ hx₀m.1).2⟩, rfl⟩) ?_
      rintro _ ⟨z, ⟨hz, hzO, -⟩, rfl⟩
      exact ⟨z, ⟨hzO, hz.1⟩, rfl⟩
    · obtain ⟨⟨hsrc, -⟩, hv, -⟩ := D.innerCurve_spec (η := η) (hin z hz.1).1 (hsmall z (hsub hz))
      rw [hu z (hsub hz)]
      exact ⟨hsrc, hv.trans (hval z hz.1 hz.2 hne)⟩
  have hp0 : (s.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have hq0 : (-(s.2 : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq.ne')
  refine ⟨?_, fun hr => ?_⟩
  · obtain ⟨ρ, hρ, hev⟩ := exists_ball_of_im (near s.1 hp.ne'
      ((doubleCover_eq_zero_iff hp0).2 (.inl rfl)) (-s.2) (by linarith))
    refine chord s.1 ρ D.left D.angle
      (fun z => D.innerPair s η z + D.right * upperLog (z - ((-s.2 : ℝ) : ℂ)) -
        D.lower * upperLog z) _ _ hρ D.exponents.1 ?_ ?_
      (fun z hz => ⟨(hev z hz).1, (hev z hz).2.2.1⟩) ?_ a2 a3
    · intro z hz
      obtain ⟨h0, -, hc, hl1, hl2, -, -⟩ := hev z hz
      exact (((D.differentiableAt_innerPair hη h0 (hc.trans hr₂R)).add
        ((hl2.comp z (f := fun y : ℂ => y - ((-s.2 : ℝ) : ℂ))
          (differentiableAt_id.sub_const _)).const_mul _)).sub
            (hl1.const_mul _)).differentiableWithinAt
    · intro z hz him
      obtain ⟨h0, -, hc, -, -, hs1, hs2⟩ := hev z hz
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hP := D.innerPair_im (s := s) (η := η) hη (x := z.re) (hz' ▸ hc.trans hr₂R)
      rw [← hz'] at hP
      have hre0 : 0 < z.re := pos_of_mul_pos_left hs2 hp.le
      simp [hP, upperLog_im_of_pos (z := z) him hre0,
        upperLog_im_of_pos (z := z + (s.2 : ℂ)) (by simpa using him) (by simp; linarith)]
    · intro z hz _ hne
      obtain ⟨h0, hd, -, -, -, -, -⟩ := hev z hz
      have hd' : z + (s.2 : ℂ) ≠ 0 := fun h => hd (by push_cast; exact eq_neg_of_add_eq_zero_left h)
      rw [innerValue, upperPower_of_ne _ hd', upperPower_of_ne _ h0, ← Complex.exp_neg,
        upperPower_of_ne _ (sub_ne_zero.2 hne), ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add, innerPair]
      congr 1
      generalize pairFunction (D.reading η true) _ s.1 s.2 z = W
      push_cast
      ring_nf
  · have hrpos : 0 < D.right := lt_of_le_of_ne D.exponents.2.1 (Ne.symm hr)
    obtain ⟨ρ, hρ, hev⟩ := exists_ball_of_im (near (-s.2) (by linarith) (by
      push_cast; exact (doubleCover_eq_zero_iff hq0).2 (.inr rfl)) s.1 (by linarith))
    have h := chord (-s.2) ρ D.right (D.angle + (D.left - D.lower) * π)
      (fun z => D.innerPair s η z + D.left * (upperLog (z - s.1) - π * Complex.I) -
        D.lower * (upperLog z - π * Complex.I)) (cs true).1 (cs false).2 hρ hrpos ?_ ?_
      (fun z hz => ⟨(hev z hz).1, (hev z hz).2.2.1⟩) ?_ a4 (by rw [a1]; ring)
    · simpa using h
    · intro z hz
      obtain ⟨h0, -, hc, hl1, hl2, -, -⟩ := hev z hz
      exact (((D.differentiableAt_innerPair hη h0 (hc.trans hr₂R)).add
        (((hl2.comp z (f := fun y : ℂ => y - (s.1 : ℂ))
          (differentiableAt_id.sub_const _)).sub_const _).const_mul _)).sub
            ((hl1.sub_const _).const_mul _)).differentiableWithinAt
    · intro z hz him
      obtain ⟨h0, -, hc, -, -, hs1, hs2⟩ := hev z hz
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hP := D.innerPair_im (s := s) (η := η) hη (x := z.re) (hz' ▸ hc.trans hr₂R)
      rw [← hz'] at hP
      have hre0 : z.re < 0 := neg_of_mul_pos_left hs2 (by linarith)
      simp [hP, upperLog_im_of_neg (z := z) him hre0,
        upperLog_im_of_neg (z := z - (s.1 : ℂ)) (by simpa using him) (by simp; linarith)]
    · intro z hz _ hne
      obtain ⟨h0, hd, -, -, -, -, -⟩ := hev z hz
      push_cast at hne
      have hd' : z + (s.2 : ℂ) ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
      rw [innerValue, upperPower_of_ne _ hd', upperPower_of_ne _ h0, ← Complex.exp_neg,
        upperPower_of_ne _ (sub_ne_zero.2 hd),
        upperPower_of_ne _ (by push_cast; rwa [sub_neg_eq_add]), ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, innerPair]
      congr 1
      generalize pairFunction (D.reading η true) _ s.1 s.2 z = W
      push_cast
      ring_nf

end DoublePair

/-- The size of the preimages in a small piece. -/
theorem norm_le_of_doubleCover {p q R : ℝ} {z : ℂ} (hp : 0 < p) (hq : 0 < q) (hpR : p ≤ R)
    (hqR : q ≤ R) (hz : z ≠ 0) (hc : ‖doubleCover p q z‖ ≤ 2 * R) :
    ‖z‖ ≤ 5 * R ∧ p * q / ‖z‖ ≤ 5 * R := by
  have hR : 0 < R := hp.trans_le hpR
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set σ := ((p * q : ℝ) : ℂ) / z with hσ
  have hσn : ‖σ‖ = p * q / ‖z‖ := by
    rw [hσ, norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp hq).le]
  have hsum : ‖z - σ‖ ≤ 4 * R := by
    rw [show z - σ = doubleCover p q z - ((q - p : ℝ) : ℂ) by rw [doubleCover, hσ]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_sub q p, abs_of_pos hp, abs_of_pos hq]
  have h1 := norm_sub_norm_le z σ
  have h2 := norm_sub_norm_le σ z
  rw [norm_sub_rev σ z] at h2
  have hprod : ‖z‖ * ‖σ‖ ≤ R * R := by
    rw [hσn, mul_div_cancel₀ _ hn.ne']
    exact mul_le_mul hpR hqR hq.le hR.le
  rw [← hσn]
  constructor
  · by_contra h
    nlinarith [norm_nonneg σ]
  · by_contra h
    nlinarith [norm_nonneg z]

/-- A bound for a function of a pair of bounded functions. -/
theorem norm_pairFunction_le {η₁ η₂ : ℂ → ℂ} {p q ρ C T : ℝ} {z : ℂ} (hρ : 0 < ρ)
    (h₁ : DifferentiableOn ℂ η₁ (ball 0 ρ)) (h₂ : DifferentiableOn ℂ η₂ (ball 0 ρ))
    (hC : ∀ w ∈ ball (0 : ℂ) ρ, ‖η₁ w‖ ≤ C ∧ ‖η₂ w‖ ≤ C) (hc : ‖doubleCover p q z‖ < ρ)
    (hzT : ‖z‖ ≤ T) (hsT : ‖((p * q : ℝ) : ℂ) / z‖ ≤ T) :
    ‖pairFunction η₁ η₂ p q z‖ ≤ C + 4 * C / ρ * T := by
  set w := doubleCover p q z with hw
  have hwm : w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 hc
  set f := fun x => η₁ x - η₂ x with hf
  have hmaps : MapsTo f (ball 0 ρ) (closedBall (f 0) (4 * C)) := fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    obtain ⟨a1, a2⟩ := hC x hx
    obtain ⟨b1, b2⟩ := hC 0 (mem_ball_self hρ)
    calc ‖η₁ x - η₂ x - (η₁ 0 - η₂ 0)‖ ≤ ‖η₁ x - η₂ x‖ + ‖η₁ 0 - η₂ 0‖ := norm_sub_le _ _
      _ ≤ (‖η₁ x‖ + ‖η₂ x‖) + (‖η₁ 0‖ + ‖η₂ 0‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 4 * C := by linarith
  have hd : ‖dslope f 0 w‖ ≤ 4 * C / ρ := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, dslope_same]
      exact Complex.norm_deriv_le_div_of_mapsTo_ball (h₁.sub h₂) hmaps hρ
    · have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (h₁.sub h₂) hmaps hwm
      rw [dist_zero_right, dist_eq_norm] at h
      rw [dslope_of_ne _ h0, slope_def_field, sub_zero, norm_div,
        div_le_iff₀ (norm_pos_iff.2 h0)]
      exact h
  obtain ⟨a1, a2⟩ := hC w hwm
  have hK : 0 ≤ 4 * C / ρ := (norm_nonneg _).trans hd
  calc ‖pairFunction η₁ η₂ p q z‖
      ≤ ‖(η₁ w + η₂ w) / 2‖ + ‖dslope f 0 w * (z + ((p * q : ℝ) : ℂ) / z) / 2‖ :=
        norm_add_le _ _
    _ ≤ C + 4 * C / ρ * T := by
        rw [norm_div, norm_div, norm_mul, RCLike.norm_ofNat]
        refine add_le_add (by linarith [norm_add_le (η₁ w) (η₂ w)]) ?_
        rw [div_le_iff₀ two_pos]
        calc ‖dslope f 0 w‖ * ‖z + ((p * q : ℝ) : ℂ) / z‖ ≤ 4 * C / ρ * (2 * T) :=
              mul_le_mul hd ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) hK
          _ = 4 * C / ρ * T * 2 := by ring

/-- **(d) The values are small**: for given bounds of the readings, over a small disc with small
`p`, `q`. -/
theorem exists_innerValue_lt (D : DoublePair M t₀) {ρ C ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (η : Fin M.cover.size → TR.StripSections 1 p) (s : ℝ × ℝ),
      0 < s.1 → 0 < s.2 → s.1 ≤ R → s.2 ≤ R →
      (∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 ρ)) →
      (∀ k, ∀ w ∈ ball (0 : ℂ) ρ, ‖D.reading η k w‖ ≤ C) →
      (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 = D.matchValue η →
      ∀ z : ℂ, z ≠ 0 → ‖doubleCover s.1 s.2 z‖ ≤ 2 * R → ‖D.innerValue s η z‖ < ε := by
  obtain ⟨ha, hb, hab⟩ := D.exponents
  set a := D.left with hDa
  set b := D.right with hDb
  set c := D.lower with hDc
  have hc : 0 < c := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ a - c by linarith) (show 0 ≤ b - c by linarith)]
  have habc : c < a + b := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ c - a by linarith) (show 0 ≤ c - b by linarith)]
  set B : ℝ := 3 * |C| + 4 * (3 * |C|) / ρ + (a + b + c) * Real.log 2
  have h1 : Tendsto (fun T : ℝ => B + max ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T))
      (𝓝[>] 0) atBot := by
    refine tendsto_atBot_add_const_left _ B (tendsto_atBot.2 fun y => ?_)
    have u1 := Real.tendsto_log_nhdsGT_zero.const_mul_atBot (show 0 < a + b - c by linarith)
    have u2 := tendsto_atBot_add_const_left _ (2 * |C|)
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc)
    exact (u1.eventually_le_atBot y).and (u2.eventually_le_atBot y) |>.mono fun T hT =>
      max_le hT.1 hT.2
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h1.eventually_lt_atBot (Real.log ε)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)))
  refine ⟨min ρ δ / 6, div_pos (lt_min hρ hδ) (by norm_num : (0 : ℝ) < 6),
    fun η s hp hq hpR hqR hd hC hmatch z hz0 hzR => ?_⟩
  set R := min ρ δ / 6 with hR
  have hR0 : 0 < R := hp.trans_le hpR
  obtain ⟨hzT, hsT⟩ := norm_le_of_doubleCover hp hq hpR hqR hz0 hzR
  set T := 5 * R with hT
  have hTpos : 0 < T := by linarith
  have hTδ : T < δ := by linarith [min_le_right ρ δ]
  have hTρ : ‖doubleCover s.1 s.2 z‖ < ρ := by linarith [min_le_left ρ δ]
  obtain ⟨hlog, hT1⟩ := hδs ⟨hTpos, hTδ⟩
  by_cases hzero : z = (s.1 : ℂ) ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ))
  · rw [(D.innerValue_eq_zero_iff hz0).2 hzero, norm_zero]
    exact hε
  push Not at hzero
  have hnq : D.right = 0 ∨ z ≠ -(s.2 : ℂ) := or_iff_not_imp_left.2 hzero.2
  rw [D.innerValue_eq_exp hz0 hzero.1 hnq, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε]
  refine lt_of_le_of_lt ?_ hlog
  have hμ : |D.matchValue η| ≤ 2 * |C| := by
    rw [DoublePair.matchValue]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    linarith [hC false 0 (mem_ball_self hρ), hC true 0 (mem_ball_self hρ), le_abs_self C]
  have hP : ‖pairFunction (D.reading η true)
      (fun w => D.reading η false w + (D.reading η true 0 - D.reading η false 0)) s.1 s.2 z‖ ≤
      3 * |C| + 4 * (3 * |C|) / ρ := by
    refine (norm_pairFunction_le (C := 3 * |C|) hρ (hd true) ((hd false).add_const _)
      (fun w hw => ?_)
      hTρ hzT
      (by rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp hq).le])).trans ?_
    · have := hC true w hw
      have := hC false w hw
      have := hC true 0 (mem_ball_self hρ)
      have := hC false 0 (mem_ball_self hρ)
      have := le_abs_self C
      constructor
      · linarith [abs_nonneg C]
      · refine (norm_add_le _ _).trans ?_
        linarith [norm_sub_le (D.reading η true 0) (D.reading η false 0)]
    · have h3 : 0 ≤ 4 * (3 * |C|) / ρ := by positivity
      linarith [mul_le_of_le_one_right h3 (le_of_lt hT1)]
  have hre := (Complex.re_le_norm _).trans hP
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hD : (doubleLog s.1 s.2 D.left D.right D.lower z).re ≤ (a + b + c) * Real.log 2 +
      max ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T) := by
    by_cases hzq : z = -(s.2 : ℂ)
    · have hb0 : b = 0 := hnq.resolve_right (not_not_intro hzq)
      have hh := doubleLog_re_le (p := s.1) (q := s.2 / 2) (a := a) (b := b) (c := c) (z := z)
        hp (half_pos hq) ha.le hb hc.le habc.le hz0 hzero.1 (by
          rw [hzq, neg_inj.ne, Complex.ofReal_inj.ne]; linarith)
        (T := T) (by linarith) (by linarith) hzT ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (half_le_self hq.le) hp.le) (norm_nonneg z)).trans hsT)
      rw [Real.log_div hq.ne' two_ne_zero] at hh
      have he : doubleLog s.1 (s.2 / 2) a b c z = doubleLog s.1 s.2 a b c z := by
        simp [doubleLog, hb0]
      rw [he] at hh
      refine hh.trans ?_
      have : max ((a + b - c) * Real.log T) ((a - c) * Real.log s.1 +
          (b - c) * (Real.log s.2 - Real.log 2) + c * Real.log T) ≤ c * Real.log 2 +
            max ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T) := by
        refine max_le ?_ ?_
        · linarith [le_max_left ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T),
            mul_nonneg hc.le hlog2]
        · have hm := le_max_right ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T)
          have := le_abs_self (D.matchValue η)
          rw [hb0] at hmatch hm ⊢
          linarith [mul_nonneg hb hlog2]
      linarith
    · refine (doubleLog_re_le hp hq ha.le hb hc.le habc.le hz0 hzero.1 hzq (by linarith)
        (by linarith) hzT hsT).trans ?_
      have : max ((a + b - c) * Real.log T) ((a - c) * Real.log s.1 + (b - c) * Real.log s.2 +
          c * Real.log T) ≤ max ((a + b - c) * Real.log T) (2 * |C| + c * Real.log T) :=
        max_le_max le_rfl (by linarith [le_abs_self (D.matchValue η)])
      linarith [mul_nonneg hc.le hlog2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, zero_add, B]
  linarith

end BorderedFloer.Strips.East
