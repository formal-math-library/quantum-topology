/-
A closed disc in a surface with three marked boundary points as a triangular region.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.NICE.ModelChart
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon

/-!
# A conformal closed disc as a triangle

An automorphism of the closed disc carries `-i`, `i`, `-1` to any three points of the circle in
counterclockwise order and the three arcs between them to the arcs between the points.  So a
closed disc of a surface with a conformal coordinate and three marked boundary points is a
triangular region.

## Main results

* `FloerAnalysis.exists_triangleAutomorphism`: the automorphism.
* `FloerAnalysis.exists_isTriangleRegion`: the triangular region.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk
open scoped Manifold Real ComplexConjugate

namespace FloerAnalysis

open NICE in
/-- **An automorphism of the disc through three points.** -/
theorem exists_triangleAutomorphism {θ₀ θ₁ θ₂ : ℝ} (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂)
    (h20 : θ₂ < θ₀ + 2 * π) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ ContinuousOn g (closedBall 0 1) ∧
      DifferentiableOn ℂ f (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo f (closedBall 0 1) (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo f (ball 0 1) (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ w ∈ closedBall (0 : ℂ) 1, f (g w) = w) ∧
      f (-I) = circlePoint θ₀ ∧ f I = circlePoint θ₁ ∧ f (-1) = circlePoint θ₂ ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ arc θ₀ θ₁) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ arc θ₁ θ₂) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ arc θ₂ (θ₀ + 2 * π) := by
  obtain ⟨a, e, ha, he, hm, hp, hr, hl⟩ := exists_automorphism h01 (h12.trans h20)
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  -- the point that goes to the third one
  set w₀ := blaschke (-a) (circlePoint θ₂ / e) with hw₀
  have hq1 : ‖circlePoint θ₂ / e‖ = 1 := by rw [norm_div, norm_circlePoint, he, div_one]
  have hw1 : ‖w₀‖ = 1 := norm_blaschke_of_norm_eq_one hna hq1
  have hwf : e * blaschke a w₀ = circlePoint θ₂ := by
    have h := blaschke_neg_blaschke (a := -a) hna hq1.le
    rw [neg_neg] at h
    rw [hw₀, h, mul_div_cancel₀ _ he0]
  have hwre : w₀.re ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs'⟩ := hr w₀ hw1 hcon.le
    rw [hwf] at hs'
    exact circlePoint_ne (lt_of_le_of_lt hs.2 h12) (by linarith [hs.1]) hs'
  have hwre0 : w₀.re ≠ 0 := by
    intro h0
    have hi : w₀.im = 1 ∨ w₀.im = -1 := by
      have h := Complex.normSq_eq_norm_sq w₀
      rw [hw1, normSq_apply, h0] at h
      exact sq_eq_one_iff.1 (by linear_combination h)
    rcases hi with hi | hi
    · rw [show w₀ = I from Complex.ext (by simp [h0]) (by simp [hi]), hp] at hwf
      exact circlePoint_ne h12 (by linarith) hwf
    · rw [show w₀ = -I from Complex.ext (by simp [h0]) (by simp [hi]), hm] at hwf
      exact circlePoint_ne (h01.trans h12) h20 hwf
  -- the translation that carries `-1` there
  set t : ℝ := -w₀.im / (1 - w₀.re) with ht
  have hden : 0 < 1 - w₀.re := by linarith
  have hsum : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w₀
    rw [hw1, normSq_apply] at h
    linear_combination h
  have ht1 : |t| < 1 := by
    have hlt := hwre.lt_of_ne hwre0
    rw [abs_lt, ht, lt_div_iff₀ hden, div_lt_iff₀ hden]
    constructor <;> nlinarith
  have htm1 : diskTranslationFun t (-1) = w₀ := by
    rw [diskTranslationFun, div_eq_iff (one_add_I_mul_ne_zero ht1 (by simp))]
    have h1 : (w₀.re : ℝ) + t * w₀.im = -1 := by
      rw [ht]; field_simp; linear_combination -hsum
    have h2 : w₀.im - t * w₀.re = -t := by
      rw [ht]; field_simp; ring
    apply Complex.ext <;> simp <;> linarith
  have hnt : |-t| < 1 := by rwa [abs_neg]
  have hTT : ∀ {s : ℝ}, |s| < 1 → ∀ z : ℂ, ‖z‖ ≤ 1 →
      diskTranslationFun (-s) (diskTranslationFun s z) = z := fun {s} hs z hz => by
    rw [diskTranslationFun_comp (by rwa [abs_neg]) hs hz, neg_add_cancel, zero_div,
      diskTranslationFun_zero]
  set f : ℂ → ℂ := fun z => e * blaschke a (diskTranslationFun t z) with hf
  set g : ℂ → ℂ := fun w => diskTranslationFun (-t) (blaschke (-a) (w / e)) with hg
  have hT : MapsTo (diskTranslationFun t) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le ht1 (mem_closedBall_zero_iff.1 hz))
  have hTb : MapsTo (diskTranslationFun t) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_diskTranslationFun_lt ht1 (mem_ball_zero_iff.1 hz))
  have hD : MapsTo (fun w => w / e) (closedBall 0 1) (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.2 (by rw [norm_div, he, div_one]; exact mem_closedBall_zero_iff.1 hw)
  have hDb : MapsTo (fun w => w / e) (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (by rw [norm_div, he, div_one]; exact mem_ball_zero_iff.1 hw)
  have hB : MapsTo (blaschke (-a)) (closedBall 0 1) (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.2 (norm_blaschke_le_one hna (mem_closedBall_zero_iff.1 hw))
  have hBb : MapsTo (blaschke (-a)) (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (norm_blaschke_lt_one hna (mem_ball_zero_iff.1 hw))
  have hgf : ∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z := fun z hz => by
    have hz1 := mem_closedBall_zero_iff.1 (hT hz)
    simp only [hf, hg, mul_div_cancel_left₀ _ he0, blaschke_neg_blaschke ha hz1]
    exact hTT ht1 z (mem_closedBall_zero_iff.1 hz)
  have hfg : ∀ w ∈ closedBall (0 : ℂ) 1, f (g w) = w := fun w hw => by
    have h1 := hTT hnt _ (mem_closedBall_zero_iff.1 (hB (hD hw)))
    rw [neg_neg] at h1
    have h2 := blaschke_neg_blaschke (a := -a) hna (mem_closedBall_zero_iff.1 (hD hw))
    rw [neg_neg] at h2
    simp only [hf, hg, h1, h2, mul_div_cancel₀ _ he0]
  have hfc : ContinuousOn f (closedBall 0 1) :=
    ((continuousOn_blaschke ha).comp (continuousOn_diskTranslationFun ht1) hT).const_smul e
  have hfI : f (-I) = circlePoint θ₀ := by rw [hf]; simp only [diskTranslationFun_neg_I ht1, hm]
  have hfI' : f I = circlePoint θ₁ := by rw [hf]; simp only [diskTranslationFun_I ht1, hp]
  have hf1 : f (-1) = circlePoint θ₂ := by rw [hf]; simp only [htm1, hwf]
  have hT1 : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ arc θ₀ θ₁ := fun z hz hre => by
    refine hr _ (norm_diskTranslationFun_eq ht1 hz) ?_
    rw [re_diskTranslationFun]
    exact mul_nonneg (div_nonneg (by nlinarith [abs_lt.1 ht1]) (normSq_nonneg _)) hre
  have hn1 : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1 := fun z hz => by
    rw [hf, norm_mul, he, one_mul,
      norm_blaschke_of_norm_eq_one ha (norm_diskTranslationFun_eq ht1 hz)]
  have hinj : InjOn f (closedBall 0 1) := fun z hz z' hz' h => by
    rw [← hgf z hz, h, hgf z' hz']
  have hmem : ∀ s : ℝ, circlePoint s ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (norm_circlePoint s).le
  -- a point of the open first arc, avoided by the other two
  obtain ⟨s₁, hs₁, hs₁'⟩ := hT1 1 (by simp) (by simp)
  have hs₁0 : θ₀ < s₁ := hs₁.1.lt_of_ne fun h => by
    rw [← h, ← hfI] at hs₁'
    have := congrArg Complex.re (hinj (by simp) (by simp) hs₁')
    simp at this
  have hs₁1 : s₁ < θ₁ := hs₁.2.lt_of_ne fun h => by
    rw [h, ← hfI'] at hs₁'
    have := congrArg Complex.re (hinj (by simp) (by simp) hs₁')
    simp at this
  have hside : ∀ t₀ t₁ φ₀ φ₁ : ℝ, π / 2 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 3 * π / 2 →
      f (circlePoint t₀) = circlePoint φ₀ → f (circlePoint t₁) = circlePoint φ₁ →
      s₁ < φ₀ → φ₀ ≤ φ₁ → φ₁ < s₁ + 2 * π →
      ∀ s ∈ Icc t₀ t₁, f (circlePoint s) ∈ arc φ₀ φ₁ := by
    intro t₀ t₁ φ₀ φ₁ h0 hle h1 hf0 hf1' ha0 ha1 ha2
    refine mapsTo_arc (m := s₁ + π) ((hfc.comp continuous_circlePoint.continuousOn
      fun s _ => hmem s)) (fun s _ => hn1 _ (norm_circlePoint s)) ?_ hle hf0 hf1' ?_
      (by linarith) ha1 (by linarith)
    · intro s hs s' hs' h
      have h2 := hinj (hmem s) (hmem s') h
      rcases lt_trichotomy s s' with h3 | h3 | h3
      · exact absurd h2 (circlePoint_ne h3 (by linarith [hs.1, hs'.2, Real.pi_pos]))
      · exact h3
      · exact absurd h2.symm (circlePoint_ne h3 (by linarith [hs'.1, hs.2, Real.pi_pos]))
    · intro s hs h
      rw [show s₁ + π + π = s₁ + 2 * π by ring, circlePoint_add_two_pi, hs₁'] at h
      have h3 := congrArg Complex.re (hinj (hmem s) (by simp) h)
      simp only [circlePoint, Complex.exp_ofReal_mul_I_re, one_re] at h3
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (h0.trans hs.1)
        (by linarith [hs.2.trans h1, Real.pi_pos])]
  have hcI : circlePoint (π / 2) = I := exp_pi_div_two_mul_I'
  have hcI3 : circlePoint (3 * π / 2) = -I := exp_three_pi_div_two_mul_I
  have hcπ : circlePoint π = -1 := by simp [circlePoint]
  refine ⟨f, g, hfc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgf, hfg, hfI, hfI', hf1, hT1, ?_, ?_⟩
  · exact (continuousOn_diskTranslationFun hnt).comp
      ((continuousOn_blaschke hna).comp (continuousOn_id.div_const e) hD) fun w hw => hB (hD hw)
  · exact ((differentiableOn_blaschke ha).comp (differentiableOn_diskTranslationFun ht1) hTb
      ).const_mul e
  · exact (differentiableOn_diskTranslationFun hnt).comp
      ((differentiableOn_blaschke hna).comp (differentiableOn_id.div_const e) hDb)
      fun w hw => hBb (hDb hw)
  · exact fun z hz => mem_closedBall_zero_iff.2 (by
      rw [hf, norm_mul, he, one_mul]
      exact norm_blaschke_le_one ha (mem_closedBall_zero_iff.1 (hT hz)))
  · exact fun w hw => mem_closedBall_zero_iff.2
      (norm_diskTranslationFun_le hnt (mem_closedBall_zero_iff.1 (hB (hD hw))))
  · exact fun z hz => mem_ball_zero_iff.2 (by
      rw [hf, norm_mul, he, one_mul]
      exact norm_blaschke_lt_one ha (mem_ball_zero_iff.1 (hTb hz)))
  · exact fun w hw => mem_ball_zero_iff.2
      (norm_diskTranslationFun_lt hnt (mem_ball_zero_iff.1 (hBb (hDb hw))))
  · intro z hz hre him
    have hs : arg z ∈ Icc (π / 2) π := by
      refine ⟨?_, arg_le_pi z⟩
      by_contra hlt
      push Not at hlt
      have h0 : 0 ≤ arg z := arg_nonneg_iff.2 him
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one] at hc
      linarith
    have h := hside (π / 2) π θ₁ θ₂ le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [hcI, hfI']) (by rw [hcπ, hf1]) hs₁1 h12.le (by linarith [hs₁0]) _ hs
    have hz' : circlePoint (arg z) = z := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      simp [circlePoint, hz]
    rwa [hz'] at h
  · intro z hz hre him
    have hz0 : -z ≠ 0 := neg_ne_zero.2 (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
    have hs : arg (-z) + π ∈ Icc π (3 * π / 2) := by
      have h0 : 0 ≤ arg (-z) := arg_nonneg_iff.2 (by simpa using him)
      have h1 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
        (show 0 ≤ (-z).re by simpa using hre))
      constructor <;> linarith [h1.2]
    have h := hside π (3 * π / 2) θ₂ (θ₀ + 2 * π) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) le_rfl (by rw [hcπ, hf1])
      (by rw [hcI3, hfI, circlePoint_add_two_pi]) (by linarith) h20.le (by linarith) _ hs
    have hz' : circlePoint (arg (-z) + π) = z := by
      rw [circlePoint_add, hcπ]
      have := Complex.norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg, hz, ofReal_one, one_mul] at this
      rw [circlePoint, this]
      ring
    rwa [hz'] at h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

open NICE in
/-- **A closed disc with three marked boundary points is a triangular region.**  The curves `A`
meet it only on the first arc and the curves `B` only on the other two, and its boundary points
are not interior. -/
theorem exists_isTriangleRegion (C : DiscChart S) {θ₀ θ₁ θ₂ : ℝ} (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂)
    (h20 : θ₂ < θ₀ + 2 * π) (hint : interior (C.param '' closedBall 0 1) ⊆ C.param '' ball 0 1)
    {A B : Set S} (hA : C.param '' closedBall 0 1 ∩ A ⊆ C.param '' arc θ₀ θ₁)
    (hB : C.param '' closedBall 0 1 ∩ B ⊆ C.param '' arc θ₁ (θ₀ + 2 * π)) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S), IsTriangleRegion (C.param '' closedBall 0 1) A B Φ Ψ ∧
      Ψ (-I) = C.param (circlePoint θ₀) ∧ Ψ I = C.param (circlePoint θ₁) ∧
      Ψ (-1) = C.param (circlePoint θ₂) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ C.param '' arc θ₀ θ₁) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ C.param '' arc θ₁ θ₂) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ C.param '' arc θ₂ (θ₀ + 2 * π) := by
  obtain ⟨f, g, hfc, hgc, hfd, hgd, hfm, hgm, hfb, hgb, hgf, hfg, h0, h1, h2, ha, hc, hb⟩ :=
    exists_triangleAutomorphism h01 h12 h20
  have hcm : MapsTo C.coord (C.param '' closedBall 0 1) (closedBall 0 1) := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [C.coord_param w hw]
  have harc : ∀ φ₀ φ₁ : ℝ, ∀ w ∈ arc φ₀ φ₁, ‖w‖ = 1 := fun _ _ w hw => by
    obtain ⟨s, -, rfl⟩ := hw
    exact norm_circlePoint s
  -- the preimage of an arc of the three
  have hg1 : ∀ w : ℂ, ‖w‖ = 1 → ‖g w‖ = 1 := fun w hw => by
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    refine le_antisymm (mem_closedBall_zero_iff.1 (hgm hwc)) (le_of_not_gt fun hlt => ?_)
    have := mem_ball_zero_iff.1 (hfb (mem_ball_zero_iff.2 hlt))
    rw [hfg w hwc, hw] at this
    exact lt_irrefl _ this
  refine ⟨fun p => g (C.coord p), fun z => C.param (f z), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simp only [h0], by simp only [h1], by simp only [h2],
    fun z hz hre => mem_image_of_mem _ (ha z hz hre),
    fun z hz hre him => mem_image_of_mem _ (hc z hz hre him),
    fun z hz hre him => mem_image_of_mem _ (hb z hz hre him)⟩
  · exact hgc.comp (DiscChart.continuousOn_coord C) hcm
  · exact fun p hp => hgm (hcm hp)
  · rintro _ ⟨w, hw, rfl⟩
    simp only [C.coord_param w hw, hfg w hw]
  · exact C.continuous_param.comp_continuousOn hfc
  · exact fun z hz => mem_image_of_mem _ (hfm hz)
  · intro z hz
    simp only [C.coord_param _ (hfm hz), hgf z hz]
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := hint hp
    refine MDifferentiableAt.comp _ ?_ ((C.mdifferentiableOn_coord _ ⟨w, hw, rfl⟩).mdifferentiableAt
      (C.isOpen_image.mem_nhds ⟨w, hw, rfl⟩))
    rw [C.coord_param w (ball_subset_closedBall hw)]
    exact mdifferentiableAt_iff_differentiableAt.2
      (hgd.differentiableAt (isOpen_ball.mem_nhds hw))
  · intro z hz
    exact ((C.mdifferentiableOn_param _ (hfb hz)).mdifferentiableAt
      (isOpen_ball.mem_nhds (hfb hz))).comp z
        (mdifferentiableAt_iff_differentiableAt.2 (hfd.differentiableAt (isOpen_ball.mem_nhds hz)))
  · intro p hp hpA
    obtain ⟨w, hw, rfl⟩ := hA ⟨hp, hpA⟩
    have hw1 := harc _ _ w hw
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw1.le
    simp only [C.coord_param w hwc]
    refine ⟨hg1 w hw1, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hw
    -- a point strictly on the left goes to the two other arcs, so it is a vertex
    have hl : f (g (circlePoint s)) ∈ arc θ₁ (θ₀ + 2 * π) := by
      rcases le_total 0 (g (circlePoint s)).im with him | him
      · obtain ⟨r, hr, hr'⟩ := hc _ (hg1 _ hw1) hlt.le him
        exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, hr'⟩
      · obtain ⟨r, hr, hr'⟩ := hb _ (hg1 _ hw1) hlt.le him
        exact ⟨r, ⟨by linarith [hr.1], hr.2⟩, hr'⟩
    rw [hfg _ hwc] at hl
    obtain ⟨r, hr, hr'⟩ := hl
    have hvert : r = θ₁ ∨ r = θ₀ + 2 * π := by
      by_contra hne
      push Not at hne
      have hr1 := hr.1.lt_of_ne (Ne.symm hne.1)
      have hr2 := hr.2.lt_of_ne hne.2
      exact circlePoint_ne (show s < r by linarith [hs.2]) (by linarith [hs.1]) hr'.symm
    rw [← hr'] at hlt
    rcases hvert with rfl | rfl
    · rw [← h1, hgf I (by simp)] at hlt
      simp at hlt
    · rw [circlePoint_add_two_pi, ← h0, hgf (-I) (by simp)] at hlt
      simp at hlt
  · intro p hp hpB
    obtain ⟨w, hw, rfl⟩ := hB ⟨hp, hpB⟩
    have hw1 := harc _ _ w hw
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw1.le
    simp only [C.coord_param w hwc]
    refine ⟨hg1 w hw1, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hw
    obtain ⟨r, hr, hr'⟩ := ha _ (hg1 _ hw1) hlt.le
    rw [hfg _ hwc] at hr'
    have hvert : r = θ₀ ∨ r = θ₁ := by
      by_contra hne
      push Not at hne
      have hr1 := hr.1.lt_of_ne (Ne.symm hne.1)
      have hr2 := hr.2.lt_of_ne hne.2
      exact circlePoint_ne (show r < s by linarith [hs.1]) (by linarith [hs.2]) hr'
    rw [← hr'] at hlt
    rcases hvert with rfl | rfl
    · rw [← h0, hgf (-I) (by simp)] at hlt
      simp at hlt
    · rw [← h1, hgf I (by simp)] at hlt
      simp at hlt

end FloerAnalysis
