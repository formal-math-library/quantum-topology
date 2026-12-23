/-
The rectangles between the kept circle and its copy in a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.StripDisc
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten

/-!
# The picture of the strip of a thin slide

In the band of the kept circle the circles `a` are straightened to radii.  Between the moved kept
circle and its copy, away from the foot of the arc, a disc then shows the thin family as the
horizontals at `0` and `1` and `a` as verticals, the levels of the crossings with the kept circle.
Within given small neighbourhoods the translate and the copy of a crossing are the two points over
its level.

## Main results

* `FarFloer.Signs.exists_rectanglePicture`: the picture.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- The copy lies outside the moved kept circle at every angle. -/
theorem shiftHeight_half_lt {R δ η θ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η) (hηR : η < R) :
    shiftHeight R δ (1 / 2) 0 (η, θ) < shiftHeight R δ 0 1 (η, θ) := by
  set g := shiftGap R (1 / 2) 0 (η, θ) with hg
  have hs := Real.sin_sq_add_cos_sq θ
  have hg1 : g ≤ R ^ 2 := by
    simp only [hg, shiftGap]
    nlinarith [mul_nonneg (sq_nonneg (1 / 2 * η)) (sq_nonneg (Real.sin θ))]
  have hg2 : (1 / 2 * η * Real.cos θ) ^ 2 < g := by
    simp only [hg, shiftGap]
    nlinarith
  have hc : |1 / 2 * η * Real.cos θ| < √g := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hg2
  have hu : 0 < shiftRadius R (1 / 2) 0 (η, θ) := by
    unfold shiftRadius
    linarith [(abs_lt.1 hc).1]
  have hv : shiftRadius R 0 1 (η, θ) = R + η := by
    simp [shiftRadius, shiftGap, Real.sqrt_sq (show 0 ≤ R + η by linarith)]
  have huv : shiftRadius R (1 / 2) 0 (η, θ) < shiftRadius R 0 1 (η, θ) := by
    rw [hv]
    unfold shiftRadius
    have h1 : √g ≤ R := by
      rw [← Real.sqrt_sq hR.le]
      exact Real.sqrt_le_sqrt hg1
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (show 0 ≤ 1 / 2 * η by linarith)
    linarith
  have e : ∀ p q, 0 < shiftRadius R p q (η, θ) →
      roundRadius R δ (shiftHeight R δ p q (η, θ)) = shiftRadius R p q (η, θ) :=
    fun p q hpos => (eq_roundRadius hR hpos (by unfold shiftHeight; field_simp)).symm
  have hu' := hu.trans huv
  rw [← e _ _ hu, ← e _ _ hu'] at huv
  exact (strictMono_roundRadius hR hδ).lt_iff_lt.1 huv

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S}

/-- **The picture of the strip.**  For small parameters a disc shows the strip between the moved
kept circle and its copy over all levels of crossings, and has the translate and the copy of a
crossing within its neighbourhood over the level of the crossing. -/
theorem exists_rectanglePicture (B : SlideFrame S d K) {a : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet a)) :
    ∃ (lev : S → ℝ) (N : S → Set S),
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      InjOn lev (circleSet a ∩ range (B.coreCurve B.kept)) ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        ∃ (φ : ℂ → S) (β : ℝ) (L : Finset ℝ),
          BP.IsDisc φ (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) ∧
          MapsTo φ (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) (B.chart '' B.window) ∧
          (∀ x ∈ L, x ∈ Ioo (-β) β) ∧
          (∀ z ∈ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2, φ z ∈ circleSet a ↔ z.re ∈ L) ∧
          (∀ z ∈ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2,
            φ z ∈ circleSet (thinFamily B ν η) ↔ z.im = 0 ∨ z.im = 1) ∧
          (∀ x ∈ Ioo (-β) β, φ (x : ℂ) ∈ range (thinFamily B ν η B.kept) ∧
            φ (x + Complex.I) ∈ range (thinFamily B ν η B.slid)) ∧
          ∀ p ∈ circleSet a ∩ range (B.coreCurve B.kept), lev p ∈ L ∧
            ∀ Kw circ lo hi T T', IsThinTranslates B ν η a Kw circ lo hi N T T' →
              T p = φ (lev p) ∧ T' p = φ (lev p + Complex.I) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  set R := (B.shape.keptRight - B.shape.keptLeft) / 2 with hRdef
  set ctr := (B.shape.keptLeft + B.shape.keptRight) / 2 with hctr
  have hR : 0 < R := by simp only [hRdef]; linarith
  set G := roundBand B.chart ctr R B.δ with hGdef
  have hshell : B.shell B.kept = G := B.shell_kept
  have hG : IsBand G := hshell ▸ B.isBandFamily_shell.isBand B.kept
  have hcore : range (B.coreCurve B.kept) = range fun θ => G (θ, 0) :=
    hshell ▸ B.range_coreCurve B.kept
  -- the circles straightened
  have htr : ∀ i u s, a i u = G (s, 0) →
      ((starRingEnd ℂ) (velocity (a i) u) * bandDeriv G (s, 0) (1, 0)).im ≠ 0 := by
    intro i u s hu
    have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph (v := 0) (by simp)
    have hbe := hsys.isSmoothEmbedding_circleDescent B.kept
    have hGb : ∀ t, bandCurve B.shell 0 B.kept (Circle.exp t) = G (t, 0) := fun t => by
      rw [show bandCurve B.shell 0 B.kept = Manifold.circleDescent (waveGraph B.shell 0 B.kept)
        from rfl, Manifold.circleDescent_exp (hsys.periodic B.kept)]
      simp [waveGraph, wave, hshell]
    have hr : range (bandCurve B.shell 0 B.kept) = range (B.coreCurve B.kept) :=
      (B.isBandFamily_shell.range_bandCurve_zero B.kept).trans (B.range_coreCurve _).symm
    have := transverse_of_range_eq (hae i) (B.isSmoothEmbedding_coreCurve B.kept) hbe hr
      (hab i B.kept) (s := u) (t := Circle.exp s) (hu.trans (hGb s).symm)
    have he : velocity (bandCurve B.shell 0 B.kept) (Circle.exp s) = bandDeriv G (s, 0) (1, 0) := by
      rw [← RegionIndex.curveVelocity_comp_exp (c := bandCurve B.shell 0 B.kept)
        ((hbe.isImmersion.contMDiff.comp contMDiff_circleExp).of_le (by simp)) s]
      exact hG.curveVelocity_eq (q := fun t => (t, (0 : ℝ)))
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s 0))
        (Eventually.of_forall hGb)
    rw [← he]
    exact this
  obtain ⟨η₀, hη₀, hη₁, G', hG', hG'0, ⟨σ, hσ, -, hσ0, hG'eq⟩, hrad⟩ := hG.exists_straighten hae
    (fun i j s hi hj => by_contra fun hne => disjoint_left.1 (ha.disjoint hne) hi hj) htr
  -- the straightened angle increases along every parallel
  have hσd : ∀ s v, HasDerivAt (fun u => σ (u, v)) (fderiv ℝ σ (s, v) (1, 0)) s := fun s v =>
    (hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))
  have hσs : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0) := by
    have hne : ∀ p : ℝ × ℝ, |p.2| < 1 → fderiv ℝ σ p (1, 0) ≠ 0 := fun p hp h0 => by
      have e1 : curveVelocity (fun u => G' (u, p.2)) p.1 = bandDeriv G' (p.1, p.2) (1, 0) :=
        hG'.curveVelocity_eq (q := fun u => (u, p.2))
          (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)) EventuallyEq.rfl
      have e2 : curveVelocity (fun u => G' (u, p.2)) p.1 =
          bandDeriv G (σ (p.1, p.2), η₀ * p.2) (fderiv ℝ σ p (1, 0), 0) :=
        hG.curveVelocity_eq (q := fun u => (σ (u, p.2), η₀ * p.2))
          ((hσd p.1 p.2).prodMk (hasDerivAt_const p.1 (η₀ * p.2)))
          (Eventually.of_forall fun u => hG'eq (u, p.2) hp)
      rw [h0, ← Prod.zero_eq_mk, map_zero] at e2
      have := hG'.bandDeriv_injective hp ((e1.symm.trans e2).trans (map_zero _).symm)
      simp at this
    intro p hp
    have h1 : fderiv ℝ σ (p.1, 0) (1, 0) = 1 := by
      refine (hσd p.1 0).unique ?_
      simp only [hσ0]
      exact hasDerivAt_id _
    by_contra hneg
    have hc : Continuous fun v : ℝ => fderiv ℝ σ (p.1, v) (1, 0) :=
      ((hσ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    obtain ⟨v, hv, hv0⟩ : (0 : ℝ) ∈ (fun v => fderiv ℝ σ (p.1, v) (1, 0)) '' uIcc 0 p.2 :=
      intermediate_value_uIcc hc.continuousOn
        (mem_uIcc.2 (Or.inr ⟨not_lt.1 hneg, by rw [h1]; exact zero_le_one⟩))
    refine hne (p.1, v) ((abs_le.2 ?_).trans_lt hp) hv0
    rcases mem_uIcc.1 hv with h | h <;> constructor <;> linarith [h.1, h.2, abs_nonneg p.2,
      le_abs_self p.2, neg_abs_le p.2]
  -- the levels
  set Lset : Set ℝ := {s | s ∈ Icc (-π) π ∧ G (s, 0) ∈ circleSet a} with hLset
  have hLclosed : ∀ i, IsClosed {s : ℝ | G (s, 0) ∈ range (a i)} := fun i =>
    (isCompact_range (ha.continuous i)).isClosed.preimage
      (hG.contMDiff.continuous.comp (by fun_prop))
  have hfin : Lset.Finite := by
    have hone : ∀ i, (Icc (-π) π ∩ {s : ℝ | G (s, 0) ∈ range (a i)}).Finite := fun i => by
      refine (isCompact_Icc.inter_right (hLclosed i)).finite ?_
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      rw [← empty_mem_iff_bot]
      refine mem_inf_of_inter (t := Icc (-π) π ∩ {s : ℝ | G (s, 0) ∈ range (a i)})
        (s := {y : ℝ | G (y, 0) ∈ range (a i) → y = x} \ {x}) ?_ (mem_principal_self _) ?_
      · exact sdiff_mem_nhdsWithin_compl (hrad.discrete i x hx.2) _
      · rintro y ⟨⟨h1, h2⟩, -, h3⟩
        exact h2 (h1 h3)
    refine (finite_iUnion hone).subset ?_
    rintro s ⟨hs, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, hs, hi⟩
  have hround0 : ∀ θ, G (θ, 0) = B.chart (ctr + R * Complex.exp (θ * Complex.I)) := fun θ => by
    simp [hGdef, roundBand, roundPoint, roundRadius, heightClamp, Real.sqrt_sq hR.le]
  have hπ : ∀ s ∈ Lset, |s| < π := by
    rintro s ⟨hs, h⟩
    refine (abs_le.2 hs).lt_of_ne fun e => disjoint_left.1 haA ⟨(B.shape.keptLeft : ℂ), ?_, ?_⟩ h
    · exact right_mem_segment ℝ _ _
    · rw [hround0]
      have : Complex.exp (s * Complex.I) = -1 := by
        rcases (abs_eq Real.pi_pos.le).1 e with rfl | rfl
        · exact Complex.exp_pi_mul_I
        · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
      rw [this]
      congr 1
      simp only [hctr, hRdef]
      push_cast
      ring
  obtain ⟨β, hβ0, hβπ, hLβ⟩ : ∃ β : ℝ, 0 < β ∧ β < π ∧ ∀ s ∈ Lset, |s| < β := by
    obtain ⟨m, hm, hle⟩ := ((hfin.image fun s => |s|).insert 0).exists_maximalFor id _
      (insert_nonempty _ _)
    have hmax : ∀ s ∈ Lset, |s| ≤ m := fun s hs => by
      rcases le_total |s| m with h | h
      exacts [h, hle (mem_insert_of_mem _ ⟨s, hs, rfl⟩) h]
    have hm' : 0 ≤ m ∧ m < π := by
      rcases hm with rfl | ⟨s, hs, rfl⟩
      exacts [⟨le_rfl, Real.pi_pos⟩, ⟨abs_nonneg s, hπ s hs⟩]
    exact ⟨(m + π) / 2, by linarith, by linarith, fun s hs => by linarith [hmax s hs]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)))
    |>.exists_bound_of_continuousOn (s := Icc (-β) β ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
      (f := fun p => fderiv ℝ σ p (0, 1))
      ((hσ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((0 : ℝ), (0 : ℝ))
    ⟨⟨by linarith, hβ0.le⟩, by norm_num, by norm_num⟩)
  -- small heights keep away from the foot and in the window
  set β₁ := (β + π) / 2
  have hβ₁ : β < β₁ ∧ β₁ < π := by constructor <;> simp only [β₁] <;> linarith
  obtain ⟨v₀, hv₀, hv₀'⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := -β) (b := β)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun v s => |σ (s, v)| < β₁) fun s hs =>
      ((hσ.continuous.comp (continuous_snd.prodMk continuous_fst)).abs.continuousAt).eventually_lt
        continuousAt_const (by
          simp only [comp_apply, hσ0]
          exact (abs_le.2 hs).trans_lt hβ₁.1))
  set ε := R * (1 + Real.cos β₁) / 2 with hεdef
  have hcos : -1 < Real.cos β₁ := Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi
    (by simp only [β₁]; linarith) le_rfl hβ₁.2
  have hε : 0 < ε := by have := mul_pos hR (show (0 : ℝ) < 1 + Real.cos β₁ by linarith); linarith
  have hcore_win : range (roundCurve B.shape.keptLeft B.shape.keptRight) ⊆ B.window :=
    B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨τw, hτw, hτw'⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := -β₁) (b := β₁)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun y θ => roundPoint ctr R B.δ (θ, y) ∈ B.window ∧
        B.shape.keptLeft + ε < (roundPoint ctr R B.δ (θ, y)).re) fun θ hθ => by
      have hc : ContinuousAt (fun p : ℝ × ℝ => roundPoint ctr R B.δ (p.2, p.1)) (0, θ) :=
        ((contDiff_roundPoint hR).continuous.comp
          (continuous_snd.prodMk continuous_fst)).continuousAt
      refine (hc.eventually_mem (B.isOpen_window.mem_nhds (hcore_win ⟨Circle.exp θ, ?_⟩))).and
        (continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hc) ?_)
      · simp [roundCurve, roundPoint, roundRadius, hctr, hRdef,
          Real.sqrt_sq (show 0 ≤ (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith)]
      · simp only
        rw [show (roundPoint ctr R B.δ (θ, (0 : ℝ))).re = ctr + R * Real.cos θ by
          simp [roundPoint, roundRadius, Real.sqrt_sq hR.le, Complex.exp_ofReal_mul_I_re]]
        have : Real.cos β₁ ≤ Real.cos θ := by
          rw [← Real.cos_abs θ]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hβ₁.2.le (abs_le.2 hθ)
        have := mul_le_mul_of_nonneg_left this hR.le
        simp only [hεdef, hctr, hRdef] at *
        linarith)
  -- the neighbourhoods and levels
  set L : Finset ℝ := (hfin.image Neg.neg).toFinset
  have hL : ∀ x, x ∈ L ↔ -x ∈ Lset := fun x => by simp [L]
  have hLs : ∀ x ∈ Ioo (-β) β, (x ∈ L ↔ G (-x, 0) ∈ circleSet a) := fun x hx =>
    (hL x).trans ⟨fun h => h.2, fun h => ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, h⟩⟩
  set lev : S → ℝ := invFunOn (fun x : ℝ => G (-x, 0)) L with hlev
  have hlevp : ∀ p ∈ circleSet a ∩ range (B.coreCurve B.kept),
      lev p ∈ L ∧ G (-lev p, 0) = p := by
    intro p hp
    have hex : ∃ x ∈ (L : Set ℝ), G (-x, 0) = p := by
      obtain ⟨θ, hθ⟩ := hcore ▸ hp.2
      set θ' := toIocMod Real.two_pi_pos (-π) θ with hθ'
      have he : G (θ', 0) = p := by
        rw [← hθ]
        obtain ⟨m, hm⟩ : ∃ m : ℤ, θ' + m * (2 * π) = θ :=
          ⟨toIocDiv Real.two_pi_pos (-π) θ, by rw [hθ', toIocMod, zsmul_eq_mul]; ring⟩
        rw [← hm]
        exact (hG.periodic_int m θ' 0).symm
      have hI := toIocMod_mem_Ioc Real.two_pi_pos (-π) θ
      refine ⟨-θ', (hL _).2 ?_, by simpa using he⟩
      rw [neg_neg]
      exact ⟨⟨hI.1.le, by linarith [hI.2]⟩, he ▸ hp.1⟩
    exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩
  set w₀ := min (min (1 / 2) v₀) τw with hw₀def
  have hw₀ : 0 < w₀ := lt_min (lt_min (by norm_num) hv₀) hτw
  set J : S → Set ℝ := fun p =>
    interior {y | |y| < β ∧ (G (y, 0) ∈ circleSet a → y = -lev p)} with hJ
  classical
  set N : S → Set S := fun p => if p ∈ circleSet a ∩ range (B.coreCurve B.kept)
    then G' '' (J p ×ˢ Ioo (-w₀) w₀) else univ with hN
  refine ⟨lev, N, fun p _ => ?_, fun p hp p' hp' e => by
    rw [← (hlevp p hp).2, ← (hlevp p' hp').2, e], ?_⟩
  · by_cases hp : p ∈ circleSet a ∩ range (B.coreCurve B.kept)
    swap
    · simp only [hN, if_neg hp, univ_mem]
    simp only [hN, if_pos hp]
    obtain ⟨hlL, hlp⟩ := hlevp p hp
    have hJp : -lev p ∈ J p := by
      refine mem_interior_iff_mem_nhds.2 ?_
      have hs := (hL _).1 hlL
      have hev : ∀ i, ∀ᶠ y in 𝓝 (-lev p), G (y, 0) ∈ range (a i) → y = -lev p := fun i => by
        by_cases hi : G (-lev p, 0) ∈ range (a i)
        · exact hrad.discrete i _ hi
        · filter_upwards [(hLclosed i).isOpen_compl.mem_nhds hi] with y hy h using absurd h hy
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hLβ _ hs),
        eventually_all.2 hev] with y hy hy'
      refine ⟨hy, fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hy' i hi
    refine IsOpen.mem_nhds ?_ ⟨(-lev p, 0), ⟨hJp, by simpa using hw₀⟩, (hG'0 _).trans hlp⟩
    refine (isBandSystem (G := fun _ : Unit => G') (fun _ => hG') fun _ _ _ _ _ _ _ =>
      rfl).isOpen_image () _ (isOpen_interior.prod isOpen_Ioo) fun q hq => ⟨trivial, ?_⟩
    have := min_le_left (min (1 / 2) v₀) τw
    have := min_le_left (1 / 2) v₀
    constructor <;> linarith [hq.2.1, hq.2.2]
  set U' : Set ℂ := {z | z.re < B.shape.keptLeft + ε}
  have hsegU : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U' :=
    Convex.segment_subset (convex_halfSpace_lt Complex.reLm.isLinear _)
      (by simp; linarith) (by simp; linarith)
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_thinZone (B := B)
    (isOpen_lt Complex.continuous_re continuous_const) hsegU
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  set τ := min (η₀ / (16 * (M + 1))) (min (η₀ * v₀ / 4) (τw / 4)) with hτdef
  have hτ : 0 < τ := by positivity
  have hfam := fun p q => eventually_small_family (isOpen_shiftDomain (R := R) (p := p) (q := q))
    (zero_mem_shiftDomain hR) (contDiffOn_shiftHeight (δ := B.δ) hδ) periodic_shiftHeight
    (shiftHeight_zero hR) (lt_min hτ one_pos)
  filter_upwards [hzone ν hν, (hfam (1 / 2) 0).filter_mono nhdsWithin_le_nhds,
    (hfam 0 1).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hR] with η ⟨P, hz⟩ h₀ h₁ hη
  refine ⟨P, ?_⟩
  set f₀ := fun θ => shiftHeight R B.δ (1 / 2) 0 (η, θ) with hf₀
  set f₁ := fun θ => shiftHeight R B.δ 0 1 (η, θ) with hf₁
  have hlt : ∀ θ, f₀ θ < f₁ θ := fun θ => shiftHeight_half_lt hR hδ hη.1 hη.2
  have hτ1 : 16 * τ * (M + 1) ≤ η₀ := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left (η₀ / (16 * (M + 1)))
      (min (η₀ * v₀ / 4) (τw / 4)))
    linarith
  have hτ2 : 4 * τ ≤ η₀ * v₀ ∧ 4 * τ ≤ τw := by
    constructor
    · linarith [min_le_right (η₀ / (16 * (M + 1))) (min (η₀ * v₀ / 4) (τw / 4)),
        min_le_left (η₀ * v₀ / 4) (τw / 4)]
    · linarith [min_le_right (η₀ / (16 * (M + 1))) (min (η₀ * v₀ / 4) (τw / 4)),
        min_le_right (η₀ * v₀ / 4) (τw / 4)]
  have hθv : ∀ s ∈ Icc (-β) β, ∀ v : ℝ, |η₀ * v| < 4 * τ → |σ (s, v)| < β₁ := fun s hs v hv => by
    refine hv₀' ?_ s hs
    rw [Real.dist_eq, sub_zero]
    rw [abs_mul, abs_of_pos hη₀] at hv
    exact lt_of_mul_lt_mul_left (hv.trans_le hτ2.1) hη₀.le
  obtain ⟨Q, hQ, hQz⟩ := exists_stripDisc (k := ctr) (R := R) (δ := B.δ) (β := β) (τ := τ)
    (M := M) hR hδ hη₀ hσ hσs h₀.1 h₁.1
    (fun θ => ⟨(h₀.2.1 θ).trans_le (min_le_left _ _), (h₀.2.2 θ).trans_le (min_le_left _ _)⟩)
    (fun θ => ⟨(h₁.2.1 θ).trans_le (min_le_left _ _), (h₁.2.2 θ).trans_le (min_le_left _ _)⟩)
    hlt (fun s hs v hv => hM (s, v) ⟨Ioo_subset_Icc_self hs, hv⟩) hτ1
    fun s hs v hv => (hθv s (Ioo_subset_Icc_self hs) v hv).trans hβ₁.2
  set U := Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2
  -- the band on small heights
  have hband : ∀ θ y : ℝ, |y| < 1 → G (θ, y) = B.chart (roundPoint ctr R B.δ (θ, y)) :=
    fun θ y hy => by simp only [hGdef, roundBand, heightClamp_of_abs_le hy.le]
  have hgraph : ∀ {p q : ℝ}, |p * η| < R + q * η → ∀ θ y : ℝ,
      roundPoint ctr R B.δ (θ, y) ∈
          roundCircle (ctr + p * η - (R + q * η)) (ctr + p * η + (R + q * η)) ↔
        y = shiftHeight R B.δ p q (η, θ) := fun {p q} h θ y => by
    rw [← range_roundPoint_shiftHeight (δ := B.δ) hR hδ h]
    refine ⟨?_, fun e => ⟨θ, by rw [e]⟩⟩
    rintro ⟨θ', he⟩
    obtain ⟨hy, m, hm⟩ := roundPoint_inj hR hδ he
    simp only at hy hm
    rw [← hy, show θ' = θ + m * (2 * π) by linarith]
    exact ((periodic_shiftHeight η).int_mul m θ)
  have hkeq : roundCircle (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) =
      roundCircle (ctr + 1 / 2 * η - (R + 0 * η)) (ctr + 1 / 2 * η + (R + 0 * η)) := by
    congr 1 <;> simp only [hctr, hRdef] <;> ring
  have hceq : roundCircle (B.shape.keptLeft - η) (B.shape.keptRight + η) =
      roundCircle (ctr + 0 * η - (R + 1 * η)) (ctr + 0 * η + (R + 1 * η)) := by
    congr 1 <;> simp only [hctr, hRdef] <;> ring
  have hp0 : |1 / 2 * η| < R + 0 * η := by rw [abs_of_pos (by linarith [hη.1])]; linarith [hη.2]
  have hp1 : |0 * η| < R + 1 * η := by simp; linarith [hη.1]
  have hkept : range (thinFamily B ν η B.kept) = range fun θ => G (θ, f₀ θ) := by
    rw [thinFamily_kept, range_comp, range_roundCurve (by linarith), hkeq,
      ← range_roundPoint_shiftHeight (δ := B.δ) hR hδ hp0, ← range_comp]
    exact congrArg range (funext fun θ =>
      (hband θ _ ((h₀.2.1 θ).trans_le (min_le_right _ _))).symm)
  -- which thin circles hold a point of the strip
  have hside : ∀ θ y : ℝ, |θ| ≤ β₁ → |y| < τw → |y| < 1 →
      roundPoint ctr R B.δ (θ, y) ∈ B.window ∧
      (G (θ, y) ∈ range (thinFamily B ν η B.slid) ↔ y = f₁ θ) ∧
      (G (θ, y) ∈ range (thinFamily B ν η B.kept) ↔ y = f₀ θ) ∧
      ∀ l, l ≠ B.slid → l ≠ B.kept → G (θ, y) ∉ range (thinFamily B ν η l) := by
    intro θ y hθ hy hy1
    obtain ⟨hwin, hre⟩ := hτw' (by rwa [Real.dist_eq, sub_zero]) θ (abs_le.1 hθ)
    refine ⟨hwin, ?_, ?_, fun l hs hk => ?_⟩
    · have hU' : roundPoint ctr R B.δ (θ, y) ∉ U' := not_lt.2 hre.le
      have hsub : range (thinCurve B ν η) ⊆ B.window := by
        have e : movingProfile B ν η 1 = slidProfile B ν η := funext fun x => by
          simp [movingProfile]
        simpa [thinCurve, e] using P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
      rw [hband θ y hy1, thinFamily_slid, range_comp,
        B.isDisc.injOn.mem_image_iff (hsub.trans B.window_subset) (B.window_subset hwin),
        (hz _ hU').1, followed, mem_union, hceq, hgraph hp1, or_iff_right]
      intro h
      have hν1 : ν * η ≤ η := by nlinarith [P.ν_le, hη.1]
      have := (mem_Icc_of_form_nonpos (y := (roundPoint ctr R B.δ (θ, y)).im)
        (show B.shape.oldLeft + η ≤ B.shape.oldRight + ν * η by
          have := mul_nonneg P.ν_pos.le hη.1.le
          linarith [P.η_le]) ((roundForm_eq _ _ _).symm.trans h).le).2
      linarith [P.η_le, B.shape.oldRight_lt]
    · rw [hkept]
      refine ⟨?_, fun e => ⟨θ, by rw [e]⟩⟩
      rintro ⟨θ', he⟩
      obtain ⟨e, m, hm⟩ := hG.injective _ _ ((h₀.2.1 θ').trans_le (min_le_right _ _)) hy1 he
      simp only at e hm
      rw [← e, show θ' = θ + m * (2 * π) by linarith]
      exact (periodic_shiftHeight η).int_mul m θ
    · rw [thinFamily_other B ν η hs hk, B.isBandFamily_shell.range_bandCurve, ← hshell]
      rintro ⟨θ', he⟩
      refine hk (B.isBandFamily_shell.eq_of_apply_eq l B.kept _ _ ?_ hy1 he)
      exact (abs_wave_le _ _).trans_lt (by simpa [abs_of_pos P.η_pos] using P.η_lt)
  -- the point of the strip over `z`
  have hpt : ∀ z ∈ U, ∃ v : ℝ, |v| < 1 ∧ |σ (-z.re, v)| ≤ β₁ ∧ |η₀ * v| < τw ∧ |η₀ * v| < 1 ∧
      η₀ * v = (1 - z.im) * f₀ (σ (-z.re, v)) + z.im * f₁ (σ (-z.re, v)) ∧
      Q z = roundPoint ctr R B.δ (σ (-z.re, v), η₀ * v) ∧
      B.chart (Q z) = G (σ (-z.re, v), η₀ * v) ∧ B.chart (Q z) = G' (-z.re, v) := by
    intro z hz
    obtain ⟨⟨v, hv, hv', he, hQv⟩, -⟩ := hQz z hz
    have hv1 : |η₀ * v| < 1 := by
      rw [abs_mul, abs_of_pos hη₀]
      nlinarith [abs_nonneg v]
    refine ⟨v, by linarith, (hθv _ ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩ v hv).le,
      hv.trans_le hτ2.2, hv1, he, hQv, by rw [hQv, hband _ _ hv1], ?_⟩
    rw [hQv, ← hband _ _ hv1]
    exact (hG'eq (-z.re, v) (by linarith)).symm
  refine ⟨B.chart ∘ Q, β, L, ⟨hQ.isOpen, B.isDisc.contMDiffOn.comp hQ.contMDiffOn fun z hz => ?_,
    fun z hz z' hz' e => hQ.injOn hz hz' (B.isDisc.injOn ?_ ?_ e), fun z hz => ?_⟩, fun z hz => ?_,
    fun x hx => ?_, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨v, -, hθ, hy, hy1, -, hQv, -⟩ := hpt z hz
    exact B.window_subset (hQv ▸ (hside _ _ hθ hy hy1).1)
  · obtain ⟨v, -, hθ, hy, hy1, -, hQv, -⟩ := hpt z hz
    exact B.window_subset (hQv ▸ (hside _ _ hθ hy hy1).1)
  · obtain ⟨v, -, hθ, hy, hy1, -, hQv, -⟩ := hpt z' hz'
    exact B.window_subset (hQv ▸ (hside _ _ hθ hy hy1).1)
  · obtain ⟨v, -, hθ, hy, hy1, -, hQv, -⟩ := hpt z hz
    have hd := B.window_subset (hQv ▸ (hside _ _ hθ hy hy1).1 : Q z ∈ B.window)
    exact BP.det_mfderiv_comp_pos (hQ.mdifferentiableAt hz) (B.isDisc.mdifferentiableAt hd)
      (hQ.det_pos z hz) (B.isDisc.det_pos _ hd)
  · obtain ⟨v, -, hθ, hy, hy1, -, hQv, -⟩ := hpt z hz
    exact ⟨Q z, hQv ▸ (hside _ _ hθ hy hy1).1, rfl⟩
  · have := abs_lt.1 (hLβ _ ((hL x).1 hx))
    exact ⟨by linarith, by linarith⟩
  · -- the lower circles
    obtain ⟨v, hv, -, -, -, -, -, -, hG'v⟩ := hpt z hz
    rw [comp_apply, hG'v, hLs z.re hz.1]
    simp only [circleSet, mem_iUnion]
    exact exists_congr fun i => hrad.mem_iff i (-z.re, v) hv
  · -- the upper circles
    obtain ⟨v, -, hθ, hy, hy1, he, -, hGv, -⟩ := hpt z hz
    obtain ⟨-, hs, hk, ho⟩ := hside _ _ hθ hy hy1
    rw [comp_apply, hGv]
    have hmix : ∀ {t : ℝ} {θ : ℝ}, η₀ * v = (1 - z.im) * f₀ θ + z.im * f₁ θ →
        η₀ * v = (1 - t) * f₀ θ + t * f₁ θ → z.im = t := fun {t θ} e e' => by
      have : (z.im - t) * (f₁ θ - f₀ θ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith [hlt θ]
    constructor
    · rintro h
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      by_cases hls : l = B.slid
      · subst hls
        exact Or.inr (hmix he (by rw [hs.1 hl]; ring))
      by_cases hlk : l = B.kept
      · subst hlk
        exact Or.inl (hmix he (by rw [hk.1 hl]; ring))
      exact absurd hl (ho l hls hlk)
    · rintro (h | h) <;> rw [h] at he
      · exact mem_iUnion.2 ⟨B.kept, hk.2 (by rw [he]; ring)⟩
      · exact mem_iUnion.2 ⟨B.slid, hs.2 (by rw [he]; ring)⟩
  · have h0 : (x : ℂ) ∈ U := ⟨by simpa using hx, by norm_num⟩
    have h1 : (x : ℂ) + Complex.I ∈ U := ⟨by simpa using hx, by norm_num⟩
    obtain ⟨v, -, hθ, hy, hy1, he, -, hGv, -⟩ := hpt _ h0
    obtain ⟨w, -, hθ', hy', hy1', he', -, hGw, -⟩ := hpt _ h1
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, add_zero, zero_add] at hθ he hGv hθ' he' hGw
    rw [comp_apply, comp_apply, hGv, hGw]
    exact ⟨(hside _ _ hθ hy hy1).2.2.1.2 (by rw [he]; ring),
      (hside _ _ hθ' hy' hy1').2.1.2 (by rw [he']; ring)⟩
  · obtain ⟨hlL, hlp⟩ := hlevp p hp
    refine ⟨hlL, fun Kw circ lo hi T T' H => ?_⟩
    have hpc : p ∈ circleSet a ∩ circleSet B.coreCurve := ⟨hp.1, mem_iUnion.2 ⟨_, hp.2⟩⟩
    have hxI : lev p ∈ Ioo (-β) β := by
      have := abs_lt.1 (hLβ _ ((hL _).1 hlL))
      exact ⟨by linarith, by linarith⟩
    -- a crossing near `p` is over its level
    have hover : ∀ (x : S) (t : ℝ), t ∈ ({0, 1} : Set ℝ) → x ∈ circleSet a → x ∈ N p →
        (∀ θ y : ℝ, |θ| ≤ β₁ → |y| < τw → |y| < 1 → G (θ, y) = x →
          y = (1 - t) * f₀ θ + t * f₁ θ) →
        x = (B.chart ∘ Q) ⟨lev p, t⟩ := by
      intro x t ht hxa hxN heq
      simp only [hN, if_pos hp] at hxN
      obtain ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩ := hxN
      obtain ⟨hyβ, hyl⟩ := interior_subset hy
      have hw' : |w| < w₀ := abs_lt.2 hw
      have hwv : |w| < 1 / 2 ∧ |w| < v₀ ∧ |w| < τw :=
        ⟨hw'.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
          hw'.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
          hw'.trans_le (min_le_right _ _)⟩
      have hw1 : |w| < 1 := by linarith [hwv.1]
      obtain rfl : y = -lev p := hyl (by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hxa
        exact mem_iUnion.2 ⟨i, (hrad.mem_iff i (y, w) hw1).1 hi⟩)
      have hθ : |σ (-lev p, w)| ≤ β₁ :=
        (hv₀' (by rw [Real.dist_eq, sub_zero]; exact hwv.2.1) _ (abs_le.1 hyβ.le)).le
      have hyw : |η₀ * w| ≤ |w| := by
        rw [abs_mul, abs_of_pos hη₀]
        exact mul_le_of_le_one_left (abs_nonneg w) hη₁.le
      have he := heq _ _ hθ (hyw.trans_lt hwv.2.2) (hyw.trans_lt hw1) (hG'eq (-lev p, w) hw1).symm
      have hz : (⟨lev p, t⟩ : ℂ) ∈ U := ⟨hxI, by rcases ht with rfl | rfl <;> norm_num⟩
      rw [comp_apply, (hQz _ hz).2 w hwv.1 he, ← hband _ _ (hyw.trans_lt hw1)]
      exact hG'eq (-lev p, w) hw1
    constructor
    · have := (H.bijOn B.kept B.kept_ne).mapsTo ⟨hp.1, hp.2⟩
      refine (hover (T p) 0 (by simp) this.1 (H.near p hpc).1 fun θ y hθ hy hy1 e => ?_).trans ?_
      · rw [(hside θ y hθ hy hy1).2.2.1.1 (e ▸ this.2)]
        ring
      · exact congrArg (B.chart ∘ Q) (by apply Complex.ext <;> simp)
    · obtain ⟨z, hz, hz'⟩ : ∃ z, z ∈ circleSet a ∩ range (thinFamily B ν η B.slid) ∧ z = T' p :=
        ⟨T' p, H.inter_slid.superset (Or.inr ⟨p, hp, rfl⟩), rfl⟩
      subst hz'
      refine (hover (T' p) 1 (by simp) hz.1 (H.near' p hp).1 fun θ y hθ hy hy1 e => ?_).trans ?_
      · rw [(hside θ y hθ hy hy1).2.1.1 (e ▸ hz.2)]
        ring
      · exact congrArg (B.chart ∘ Q) (by apply Complex.ext <;> simp)

end FarFloer.Signs

end
