/-
Straightening a plane germ that keeps the real axis and its two sides.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# Germs of the plane that keep the real axis

An injective continuous map of a small disc which fixes the centre, maps the real axis to itself
increasingly and keeps the two sides of the axis agrees near the centre with a homeomorphism of
the plane that is the identity outside a given disc and keeps the axis.

The axis is first made pointwise fixed by a shear along the horizontal lines; the image of a small
circle then consists of two cross-cuts of the upper and of the lower half disc, which are moved to
the circle, and the disc inside is filled in by the Alexander trick.

## Main results

* `exists_homeomorph_shear`: an increasing germ of the line extended to the plane;
* `exists_homeomorph_germ_of_axis`: the straightening.
-/

open Set Metric Filter Topology

namespace Canon.PlaneGerm

/-- A continuous bijection of the plane that is the identity outside a disc is a
homeomorphism. -/
theorem exists_homeomorph_of_eq_id_outside {F : ℂ → ℂ} {R : ℝ} (hF : Continuous F)
    (hb : Function.Bijective F) (hid : ∀ z : ℂ, R ≤ ‖z‖ → F z = z) :
    ∃ Φ : ℂ ≃ₜ ℂ, ⇑Φ = F := by
  have hp : IsProperMap F := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hF, ?_⟩
    refine (Tendsto.congr' ?_ tendsto_id)
    filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz
    exact (hid z (not_le.1 (by simpa using hz)).le).symm
  exact ⟨(Equiv.ofBijective F hb).toHomeomorphOfContinuousClosed hF hp.isClosedMap, rfl⟩

/-- The five clamped pieces of a real number add up to it. -/
theorem sum_clamps {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (t : ℝ) :
    max (-r) (min t r) + max 0 (min (t - r) (T - r)) + max 0 (t - T) +
      min 0 (max (t + r) (r - T)) + min 0 (t + T) = t := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- An increasing continuous germ of the line at a point extends to an increasing homeomorphism of
the line that is the identity outside a given interval. -/
theorem exists_strictMono_extension {φ : ℝ → ℝ} {r T : ℝ} (hr : 0 < r) (hrT : r < T)
    (hφ : ContinuousOn φ (Icc (-r) r)) (hmono : StrictMonoOn φ (Icc (-r) r))
    (hup : φ r < T) (hdown : -T < φ (-r)) :
    ∃ k : ℝ → ℝ, Continuous k ∧ StrictMono k ∧ (∀ t, T ≤ |t| → k t = t) ∧
      ∀ t, |t| ≤ r → k t = φ t := by
  set a := (T - φ r) / (T - r) with hadef
  set a' := (T + φ (-r)) / (T - r) with ha'def
  have hTr : T - r ≠ 0 := by linarith
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have ha' : 0 < a' := div_pos (by linarith) (by linarith)
  have hc : ∀ t, max (-r) (min t r) ∈ Icc (-r) r := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨fun t => φ (max (-r) (min t r)) + a * max 0 (min (t - r) (T - r)) + max 0 (t - T) +
    a' * min 0 (max (t + r) (r - T)) + min 0 (t + T), ?_, fun s t hst => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact ((((hφ.comp_continuous (by fun_prop) hc).add (by fun_prop)).add (by fun_prop)).add
      (by fun_prop)).add (by fun_prop)
  · have h1 : max (-r) (min s r) ≤ max (-r) (min t r) :=
      max_le_max le_rfl (min_le_min hst.le le_rfl)
    have h2 : max 0 (min (s - r) (T - r)) ≤ max 0 (min (t - r) (T - r)) :=
      max_le_max le_rfl (min_le_min (by linarith) le_rfl)
    have h3 : max 0 (s - T) ≤ max 0 (t - T) := max_le_max le_rfl (by linarith)
    have h4 : min 0 (max (s + r) (r - T)) ≤ min 0 (max (t + r) (r - T)) :=
      min_le_min le_rfl (max_le_max (by linarith) le_rfl)
    have h5 : min 0 (s + T) ≤ min 0 (t + T) := min_le_min le_rfl (by linarith)
    have h1' := hmono.monotoneOn (hc s) (hc t) h1
    have h2' := mul_le_mul_of_nonneg_left h2 ha.le
    have h4' := mul_le_mul_of_nonneg_left h4 ha'.le
    have hs := sum_clamps hr.le hrT.le s
    have ht := sum_clamps hr.le hrT.le t
    show _ < _
    rcases h1.lt_or_eq with h | h
    · have := hmono (hc s) (hc t) h
      linarith
    · rcases h2.lt_or_eq with h' | h'
      · have := mul_lt_mul_of_pos_left h' ha
        linarith
      · rcases h4.lt_or_eq with h'' | h''
        · have := mul_lt_mul_of_pos_left h'' ha'
          linarith
        · linarith
  · rcases le_abs.1 ht with ht | ht
    · have e1 : max (-r) (min t r) = r := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have e2 : max 0 (min (t - r) (T - r)) = T - r := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have e3 : max 0 (t - T) = t - T := max_eq_right (by linarith)
      have e4 : min 0 (max (t + r) (r - T)) = 0 := min_eq_left (le_max_of_le_left (by linarith))
      have e5 : min 0 (t + T) = 0 := min_eq_left (by linarith)
      simp only [e1, e2, e3, e4, e5, hadef, div_mul_cancel₀ _ hTr]
      ring
    · have e1 : max (-r) (min t r) = -r := by
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      have e2 : max 0 (min (t - r) (T - r)) = 0 :=
        max_eq_left ((min_le_left _ _).trans (by linarith))
      have e3 : max 0 (t - T) = 0 := max_eq_left (by linarith)
      have e4 : min 0 (max (t + r) (r - T)) = r - T := by
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      have e5 : min 0 (t + T) = t + T := min_eq_right (by linarith)
      have e6 : a' * (r - T) = -(T + φ (-r)) := by
        rw [ha'def, show r - T = -(T - r) by ring, mul_neg, div_mul_cancel₀ _ hTr]
      simp only [e1, e2, e3, e4, e5, e6]
      ring
  · obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have e1 : max (-r) (min t r) = t := by rw [min_eq_left ht2, max_eq_right ht1]
    have e2 : max 0 (min (t - r) (T - r)) = 0 :=
      max_eq_left ((min_le_left _ _).trans (by linarith))
    have e3 : max 0 (t - T) = 0 := max_eq_left (by linarith)
    have e4 : min 0 (max (t + r) (r - T)) = 0 := min_eq_left (le_max_of_le_left (by linarith))
    have e5 : min 0 (t + T) = 0 := min_eq_left (by linarith)
    simp only [e1, e2, e3, e4, e5]
    ring

/-- An increasing continuous germ of the line at `0` that fixes `0` extends to a homeomorphism of
the plane which keeps every horizontal line and is the identity outside a given disc. -/
theorem exists_homeomorph_shear {φ : ℝ → ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hφ : ContinuousOn φ (Icc (-r) r)) (hmono : StrictMonoOn φ (Icc (-r) r)) (h0 : φ 0 = 0) :
    ∃ (Ψ : ℂ ≃ₜ ℂ) (r' : ℝ), 0 < r' ∧ r' ≤ r ∧ (∀ z : ℂ, R ≤ ‖z‖ → Ψ z = z) ∧
      (∀ z : ℂ, (Ψ z).im = z.im) ∧ ∀ t : ℝ, |t| ≤ r' → Ψ (t : ℂ) = φ t := by
  obtain ⟨T, hT⟩ : ∃ T, T = R / 2 := ⟨_, rfl⟩
  have hT0 : 0 < T := hT ▸ half_pos hR
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousWithinAt_iff.1
    (hφ 0 ⟨by linarith, hr.le⟩) T hT0
  obtain ⟨r', hr', hr'r, hr'δ, hr'T⟩ : ∃ r', 0 < r' ∧ r' ≤ r ∧ r' < δ ∧ r' < T := by
    refine ⟨min r (min δ T) / 2, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [lt_min hr (lt_min hδ hT0), min_le_left r (min δ T), min_le_right r (min δ T),
        min_le_left δ T, min_le_right δ T]
  have hsmall : ∀ t : ℝ, |t| ≤ r' → |φ t| < T := fun t ht => by
    have := hδφ (x := t) ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
      (by simpa [Real.dist_eq] using lt_of_le_of_lt ht hr'δ)
    simpa [Real.dist_eq, h0] using this
  have hsub : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hr'r) hr'r
  obtain ⟨k, hkc, hkmono, hkid, hkφ⟩ := exists_strictMono_extension hr' hr'T (hφ.mono hsub)
    (hmono.mono hsub) (abs_lt.1 (hsmall r' (abs_of_pos hr').le)).2
    (abs_lt.1 (hsmall (-r') (by rw [abs_neg, abs_of_pos hr']))).1
  -- the shear
  let w : ℝ → ℝ := fun y => max 0 (1 - |y| / T)
  have hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  let line : ℝ → ℝ → ℝ := fun y x => (1 - w y) * x + w y * k x
  have hlmono : ∀ y, StrictMono (line y) := fun y s t hst => by
    obtain ⟨h1, h2⟩ := hw y
    show (1 - w y) * s + w y * k s < (1 - w y) * t + w y * k t
    rcases h1.lt_or_eq with h | h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hst.le (by linarith))
        (mul_lt_mul_of_pos_left (hkmono hst) h)
    · rw [← h]
      linarith
  have hlid : ∀ y x, T ≤ |x| → line y x = x := fun y x hx => by
    show (1 - w y) * x + w y * k x = x
    rw [hkid x hx]
    ring
  have hlsurj : ∀ y, Function.Surjective (line y) := fun y => by
    refine Continuous.surjective (by fun_prop) ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop T] with x hx
      exact (hlid y x (hx.trans (le_abs_self x))).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (-T)] with x hx
      exact (hlid y x (le_trans (by linarith) (neg_le_abs x))).symm
  let F : ℂ → ℂ := fun z => ⟨line z.im z.re, z.im⟩
  have hFc : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun z : ℂ => (line z.im z.re, z.im) by fun_prop)
  have hFb : Function.Bijective F := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
      replace h2 : z.im = z'.im := h2
      replace h1 : line z.im z.re = line z'.im z'.re := h1
      rw [h2] at h1
      exact Complex.ext ((hlmono z'.im).injective h1) h2
    · obtain ⟨x, hx⟩ := hlsurj z.im z.re
      exact ⟨⟨x, z.im⟩, Complex.ext hx rfl⟩
  have hFid : ∀ z : ℂ, R ≤ ‖z‖ → F z = z := fun z hz => by
    refine Complex.ext ?_ rfl
    show line z.im z.re = z.re
    rcases le_or_gt T |z.re| with h | h
    · exact hlid _ _ h
    · have : T ≤ |z.im| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
      simp [line, w, max_eq_left (sub_nonpos.2 ((one_le_div hT0).2 this))]
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_eq_id_outside hFc hFb hFid
  refine ⟨Ψ, r', hr', hr'r, fun z hz => by rw [hΨ, hFid z hz], fun z => by rw [hΨ],
    fun t ht => ?_⟩
  rw [hΨ]
  exact Complex.ext (by simp [F, line, w, hkφ t ht]) (by simp [F])

/-- A germ of the plane which keeps the real axis increasingly, and its two sides, is the germ of a
homeomorphism of the plane which keeps the axis and is the identity outside a given disc. -/
theorem exists_homeomorph_germ_of_axis {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hg : ContinuousOn g (closedBall 0 r)) (hgi : InjOn g (closedBall 0 r)) (h0 : g 0 = 0)
    (him : ∀ t : ℝ, |t| ≤ r → (g t).im = 0)
    (hmono : StrictMonoOn (fun t : ℝ => (g t).re) (Icc (-r) r))
    (hup : ∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (g z).im)
    (hdown : ∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (g z).im < 0) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ r ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → Φ z = g z) ∧
      (∀ z : ℂ, R ≤ ‖z‖ → Φ z = z) ∧ ∀ z : ℂ, (Φ z).im = 0 ↔ z.im = 0 := by
  have hreal : ∀ t : ℝ, |t| ≤ r → (t : ℂ) ∈ closedBall (0 : ℂ) r := fun t ht => by
    simpa using ht
  obtain ⟨Ψ, r₁, hr₁, hr₁r, hΨid, hΨim, hΨφ⟩ := exists_homeomorph_shear hr hR
    (Complex.continuous_re.comp_continuousOn (hg.comp Complex.continuous_ofReal.continuousOn
      fun t ht => hreal t (abs_le.2 ht))) hmono (by simp [h0])
  set g₁ : ℂ → ℂ := fun z => Ψ.symm (g z) with hg₁def
  have hg₁im : ∀ z, (g₁ z).im = (g z).im := fun z => by
    rw [hg₁def, ← hΨim (Ψ.symm (g z)), Ψ.apply_symm_apply]
  have hg₁t : ∀ t : ℝ, |t| ≤ r₁ → g₁ t = t := fun t ht => by
    have hreal' : g t = (((g t).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him t (ht.trans hr₁r)])
    show Ψ.symm (g t) = t
    rw [Ψ.symm_apply_eq, hΨφ t ht]
    exact hreal'
  have hg₁c : ContinuousOn g₁ (closedBall 0 r) := Ψ.symm.continuous.comp_continuousOn hg
  have hg₁i : InjOn g₁ (closedBall 0 r) := fun a ha b hb h => hgi ha hb (Ψ.symm.injective h)
  have hg₁0 : g₁ 0 = 0 := by simpa using hg₁t 0 (by simp [hr₁.le])
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1
    (hg₁c 0 (mem_closedBall_self hr.le)) R hR
  obtain ⟨ρ, hρ, hρr₁, hρδ⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ r₁ ∧ ρ < δ :=
    ⟨min r₁ δ / 2, by positivity, by linarith [min_le_left r₁ δ, lt_min hr₁ hδ],
      by linarith [min_le_right r₁ δ, lt_min hr₁ hδ]⟩
  have hρR : ρ < R := by
    have := hδg (x := (ρ : ℂ)) (hreal ρ (by rw [abs_of_pos hρ]; linarith))
      (by simpa [abs_of_pos hρ] using hρδ)
    rwa [hg₁t ρ (by rwa [abs_of_pos hρ]), hg₁0, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hρ.le] at this
  have hmem : ∀ z : ℂ, ‖z‖ ≤ ρ → z ∈ closedBall (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff]; linarith
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖g₁ z‖ < R := fun z hz => by
    simpa [hg₁0] using hδg (x := z) (hmem z hz) (by rw [dist_zero_right]; linarith)
  -- one half of the disc
  have half : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ χ : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, ¬(‖z‖ < R ∧ 0 < σ * z.im) → χ z = z) ∧
      ∀ z : ℂ, ‖z‖ = ρ → 0 ≤ σ * z.im → χ z = g₁ z := by
    intro σ hσ
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set K : Set ℂ := closedBall 0 R ∩ {z | 0 ≤ σ * z.im} with hKdef
    have hlin : IsLinearMap ℝ fun z : ℂ => σ * z.im :=
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩
    have hKcv : Convex ℝ K := (convex_closedBall _ _).inter (convex_halfSpace_ge hlin 0)
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
    have hint : interior K = ball 0 R ∩ {z | 0 < σ * z.im} := by
      rw [interior_inter, interior_closedBall _ hR.ne']
      congr 1
      rcases hσ with rfl | rfl
      · simp only [one_mul]
        exact Complex.interior_setOfPred_le_im 0
      · simp only [neg_one_mul, Left.nonneg_neg_iff, neg_pos]
        exact Complex.interior_setOfPred_im_le 0
    let I₀ : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp ((σ * Real.pi * t : ℝ) * Complex.I)
    have hI₀n : ∀ t, ‖I₀ t‖ = ρ := fun t => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      simp [abs_of_pos hρ]
    have hI₀im : ∀ t, σ * (I₀ t).im = ρ * Real.sin (Real.pi * t) := fun t => by
      have : (I₀ t).im = ρ * Real.sin (σ * (Real.pi * t)) := by
        simp [I₀, Complex.exp_im, mul_assoc]
      rw [this]
      rcases hσ with rfl | rfl <;> simp
    have hI₀01 : I₀ 0 = (ρ : ℂ) ∧ I₀ 1 = ((-ρ : ℝ) : ℂ) := by
      refine ⟨by simp [I₀], ?_⟩
      rcases hσ with rfl | rfl <;> simp [I₀, Complex.exp_neg]
    have hI₀c : Continuous I₀ := by fun_prop
    have hI₀i : InjOn I₀ (Icc 0 1) := fun s hs t ht h => by
      have h' : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by
        have := congrArg Complex.re h
        simp [I₀, Complex.exp_re, hρ.ne', mul_assoc] at this
        rcases hσ with rfl | rfl <;> simpa using this
      have := Real.injOn_cos ⟨by positivity [hs.1], mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
        ⟨by positivity [ht.1], mul_le_of_le_one_right Real.pi_pos.le ht.2⟩ h'
      exact mul_left_cancel₀ Real.pi_ne_zero this
    have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ * (I₀ t).im := fun t ht => by
      rw [hI₀im]
      exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (mul_lt_of_lt_one_right Real.pi_pos ht.2))
    have hsign : ∀ z : ℂ, ‖z‖ ≤ ρ → 0 < σ * z.im → 0 < σ * (g₁ z).im := fun z hz h => by
      rw [hg₁im]
      rcases hσ with rfl | rfl
      · simpa using hup z (hmem z hz) (by simpa using h)
      · simpa using hdown z (hmem z hz) (by simpa using h)
    have hend : ∀ t : ℝ, |t| ≤ ρ → (t : ℂ) ∈ frontier K := fun t ht => by
      rw [frontier, hKc.isClosed.closure_eq]
      refine ⟨⟨?_, by simp⟩, fun h => ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
      · rw [hint] at h
        simpa using h.2
    have hγ : IsConvexCrossCut K I₀ :=
      ⟨hI₀c.continuousOn, hI₀i, hI₀01.1 ▸ hend ρ (abs_of_pos hρ).le,
        hI₀01.2 ▸ hend (-ρ) (by simp [abs_of_pos hρ]),
        fun t ht => hint ▸ ⟨mem_ball_zero_iff.2 (by rw [hI₀n]; exact hρR), hsin t ht⟩⟩
    have he : g₁ (I₀ 0) = I₀ 0 ∧ g₁ (I₀ 1) = I₀ 1 := by
      rw [hI₀01.1, hI₀01.2]
      exact ⟨hg₁t ρ (by rwa [abs_of_pos hρ]), hg₁t (-ρ) (by rwa [abs_neg, abs_of_pos hρ])⟩
    have hδc : IsConvexCrossCut K fun t => g₁ (I₀ t) :=
      ⟨hg₁c.comp hI₀c.continuousOn fun t _ => hmem _ (hI₀n t).le,
        fun s hs t ht h => hI₀i hs ht (hg₁i (hmem _ (hI₀n s).le) (hmem _ (hI₀n t).le) h),
        he.1.symm ▸ hγ.zero_mem, he.2.symm ▸ hγ.one_mem,
        fun t ht => hint ▸ ⟨mem_ball_zero_iff.2 (hnorm _ (hI₀n t).le),
          hsign _ (hI₀n t).le (hsin t ht)⟩⟩
    have hne : (interior K).Nonempty := ⟨_, hγ.mapsTo (x := 1 / 2) ⟨by norm_num, by norm_num⟩⟩
    obtain ⟨χ, hχid, hχ⟩ := exists_homeomorph_crossCut hKcv hKc hne hγ hδc he.1.symm he.2.symm
    refine ⟨χ, fun z hz => hχid z fun h => hz ?_, fun z hz hzim => ?_⟩
    · rw [hint] at h
      exact ⟨mem_ball_zero_iff.1 h.1, h.2⟩
    · by_cases hz0 : z.im = 0
      · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
        have habs : |z.re| = ρ := by
          rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hz
          exact hz
        rcases (abs_eq hρ.le).1 habs with h | h
        · rw [hzr, h, ← hI₀01.1]
          exact hχ 0 ⟨le_rfl, zero_le_one⟩
        · rw [hzr, h, ← hI₀01.2]
          exact hχ 1 ⟨zero_le_one, le_rfl⟩
      have hσarg : 0 ≤ σ * z.arg := by
        rcases hσ with rfl | rfl
        · simpa using Complex.arg_nonneg_iff.2 (by simpa using hzim)
        · simpa using (Complex.arg_neg_iff.2
            (lt_of_le_of_ne (show z.im ≤ 0 by simpa using hzim) hz0)).le
      set t : ℝ := σ * z.arg / Real.pi with ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one Real.pi_pos).2 ?_⟩
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
        · exact Complex.arg_le_pi z
        · linarith [Complex.neg_pi_lt_arg z]
      have hzI : I₀ t = z := by
        have : σ * Real.pi * t = z.arg := by
          rw [ht]; field_simp; rw [sq, hσσ, one_mul]
        simp only [I₀, this]
        conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
      rw [← hzI]
      exact hχ t ht01
  obtain ⟨χ₁, hχ₁id, hχ₁⟩ := half 1 (.inl rfl)
  obtain ⟨χ₂, hχ₂id, hχ₂⟩ := half (-1) (.inr rfl)
  let χ : ℂ ≃ₜ ℂ := χ₂.trans χ₁
  have hχim : ∀ z : ℂ, ((χ z).im = 0 ↔ z.im = 0) ∧ (R ≤ ‖z‖ → χ z = z) ∧
      (z.im = 0 → χ z = z) := fun z => by
    have fix₁ : ∀ w : ℂ, w.im = 0 → χ w = w := fun w hw => by
      show χ₁ (χ₂ w) = w
      rw [hχ₂id w (by simp [hw]), hχ₁id w (by simp [hw])]
    refine ⟨⟨fun h => ?_, fun h => by rw [fix₁ z h, h]⟩, fun h => ?_, fix₁ z⟩
    · have := χ.injective (fix₁ _ h)
      rwa [this] at h
    · show χ₁ (χ₂ z) = z
      rw [hχ₂id z (fun h' => h.not_gt h'.1), hχ₁id z (fun h' => h.not_gt h'.1)]
  have hχcirc : EqOn g₁ χ (sphere 0 ρ) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    show g₁ z = χ₁ (χ₂ z)
    rcases le_or_gt 0 z.im with h | h
    · rw [hχ₂id z (fun h' => by linarith [h'.2]), hχ₁ z hz (by simpa using h)]
    · have h2 := hχ₂ z hz (by simp [h.le])
      rw [h2, hχ₁id]
      rintro ⟨-, h'⟩
      rw [hg₁im] at h'
      linarith [hdown z (hmem z hz.le) h]
  have hsubρ : closedBall (0 : ℂ) ρ ⊆ closedBall 0 r := closedBall_subset_closedBall (by linarith)
  obtain ⟨P, hP, hPid⟩ := exists_homeomorph_of_eqOn_sphere (hg₁c.mono hsubρ) (hg₁i.mono hsubρ)
    χ.continuous.continuousOn χ.injective.injOn hχcirc
  refine ⟨(χ.trans P).trans Ψ, ρ, hρ, hρr₁.trans hr₁r, fun z hz => ?_, fun z hz => ?_,
    fun z => ?_⟩
  · show Ψ (P (χ z)) = g z
    rw [hP z (mem_closedBall_zero_iff.2 hz)]
    exact Ψ.apply_symm_apply _
  · show Ψ (P (χ z)) = z
    rw [(hχim z).2.1 hz, hPid z, hΨid z hz]
    rintro ⟨w, hw, hwz⟩
    have hwR : ‖w‖ < R := (mem_ball_zero_iff.1 hw).trans hρR
    exact absurd (χ.injective (hwz.trans ((hχim z).2.1 hz).symm) ▸ hz) (not_le.2 hwR)
  · show (Ψ (P (χ z))).im = 0 ↔ z.im = 0
    rw [hΨim]
    by_cases hz : χ z ∈ χ '' ball 0 ρ
    · obtain ⟨w, hw, hwz⟩ := hz
      obtain rfl := χ.injective hwz
      have hw' : ‖w‖ ≤ ρ := (mem_ball_zero_iff.1 hw).le
      rw [hP w (mem_closedBall_zero_iff.2 hw'), hg₁im]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · linarith [hdown w (hmem w hw') h']
        · linarith [hup w (hmem w hw') h']
      · rw [show w = ((w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [h])]
        exact him _ ((Complex.abs_re_le_norm w).trans (hw'.trans (hρr₁.trans hr₁r)))
    · rw [hPid _ hz]
      exact (hχim z).1

end Canon.PlaneGerm
