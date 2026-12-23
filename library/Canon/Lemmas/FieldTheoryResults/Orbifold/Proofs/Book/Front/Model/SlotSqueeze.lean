/-
Squeezing a compact part of the plane into the box of the slots, beyond their rims.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.PlanePush
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Squeezing onto the box of the slots

A compact part of the plane off the closed discs of radius `1/20` about the slots `0, …, g - 1` is
carried by a plane family, which starts at the identity, into the box of the slots beyond their
rims of radius `1/4`.  Every point moves along a segment to a point of the box, or within a disc of
the box.  Far from the slots the inside of the box is fixed, and the final map reaches everything.

## Main results

* `FieldTheoryResults.Orbifold.exists_slotSqueeze`: the family.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The right end of the box of the slots; for no slots a narrow box left of the middle. -/
def slotEnd (g : ℕ) : ℝ :=
  max ((g : ℝ) - 1 / 2) (-3 / 10)

/-- The open box of the slots. -/
def slotBox (g : ℕ) : Set ℂ :=
  Ioo (-1 / 2) (slotEnd g) ×ℂ Ioo (-1 / 2) (1 / 2)

/-- The inner closed box of the slots. -/
def slotInner (g : ℕ) : Set ℂ :=
  Icc (-1 / 2 + 9 / 100) (slotEnd g - 9 / 100) ×ℂ Icc (-9 / 20) (9 / 20)

/-- The ends of the box. -/
theorem slotEnd_bounds (g : ℕ) :
    (g : ℝ) - 1 / 2 ≤ slotEnd g ∧ -3 / 10 ≤ slotEnd g ∧
      slotEnd g ≤ ((max g 1 : ℕ) : ℝ) - 1 / 2 ∧ slotEnd g ≤ g := by
  refine ⟨le_max_left _ _, le_max_right _ _, ?_, ?_⟩
  · have h1 : (g : ℝ) ≤ ((max g 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left g 1
    have h2 : (1 : ℝ) ≤ ((max g 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right g 1
    exact max_le (by linarith) (by linarith)
  · exact max_le (by linarith) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])

/-- The inner box is in the box. -/
theorem slotInner_subset (g : ℕ) : slotInner g ⊆ slotBox g := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The discs of radius `2/5` about the slots are in the inner box. -/
theorem mem_slotInner_of_near {g k : ℕ} (hk : k < g) {z : ℂ} (hz : ‖z - (k : ℂ)‖ ≤ 2 / 5) :
    z ∈ slotInner g := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have h0 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at h0 h2
  have := (slotEnd_bounds g).1
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- **Squeezing onto the box of the slots.** -/
theorem exists_slotSqueeze (g : ℕ) {T : Set ℂ} (hT : IsCompact T)
    (hoff : ∀ z ∈ T, ∀ k < g, 1 / 20 < ‖z - (k : ℂ)‖) :
    ∃ G : ℝ → ℂ → ℂ, IsPlaneFamily G ∧ (∀ z, G 0 z = z) ∧
      (∀ τ z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → G τ z = z) ∧
      (∀ z ∈ T, ∀ τ, ∃ y ∈ slotBox g, G τ z ∈ segment ℝ z y) ∧
      (∀ z ∈ T, G 1 z ∈ slotBox g ∧ ∀ k < g, 1 / 4 < ‖G 1 z - (k : ℂ)‖) ∧
      (∀ τ, ∀ z ∈ slotInner g, (∀ k < g, 2 / 5 ≤ ‖z - (k : ℂ)‖) → G τ z = z) ∧
      ∃ B, ∀ y : ℂ, |y.re| ≤ g + 1 → |y.im| ≤ 1 → ∃ z, ‖z‖ ≤ B ∧ G 1 z = y := by
  have hsq : ∀ (z w : ℂ) (r : ℝ), 0 ≤ r → (Complex.normSq (z - w) ≤ r ^ 2 ↔ ‖z - w‖ ≤ r) :=
    fun z w r hr => by rw [← Complex.sq_norm, sq_le_sq₀ (norm_nonneg _) hr]
  -- the profile
  obtain ⟨t₀, ht₀, ht₀'⟩ := (isCompact_univ (X := Fin g) |>.prod hT).exists_forall_le'
    (f := fun p : Fin g × ℂ => Complex.normSq (p.2 - (p.1 : ℕ))) (a := (1 : ℝ) / 400)
    (Continuous.continuousOn (Complex.continuous_normSq.comp
      (continuous_snd.sub ((continuous_of_discreteTopology (f := fun i : Fin g =>
        ((i : ℕ) : ℂ))).comp continuous_fst))))
    fun p hp => by
      rw [← Complex.sq_norm]
      calc (1 : ℝ) / 400 = (1 / 20) ^ 2 := by norm_num
        _ < _ := pow_lt_pow_left₀ (hoff _ hp.2 _ p.1.isLt) (by norm_num) two_ne_zero
  set p := min t₀ (1 / 10)
  have hp : 1 / 400 < p := lt_min ht₀ (by norm_num)
  obtain ⟨h, hh, hhd, hha, hhb, hhp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := 1 / 400) (b := 4 / 25) (p := p) (q := 1 / 10) hp
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (by norm_num) (by norm_num)
  have P : IsPushProfile (1 / 400) (4 / 25) h := ⟨by norm_num, hh, hhd, hha, hhb⟩
  set c : ℕ → ℂ := fun i => (i : ℂ)
  have hc : ∀ i < g, ∀ j < g, i ≠ j → 4 * (4 / 25 : ℝ) ≤ Complex.normSq (c i - c j) := by
    intro i _ j _ hij
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [abs_sub_comm]
        exact le_trans (by linarith [(by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)]) (le_abs_self _)
      · exact le_trans (by linarith [(by exact_mod_cast hlt : (j : ℝ) + 1 ≤ i)]) (le_abs_self _)
    simp [c, Complex.normSq_apply]
    nlinarith [sq_abs ((i : ℝ) - j)]
  -- the clamps
  obtain ⟨R, hR⟩ := hT.isBounded.exists_norm_le
  set m : ℝ := (slotEnd g + -1 / 2) / 2 with hm
  set r : ℝ := (slotEnd g - -1 / 2) / 2 with hr
  obtain ⟨he, he', -, he''⟩ := slotEnd_bounds g
  obtain ⟨k, hk, hkd, hkid, hkb, hks⟩ := exists_lineSqueeze m (a := r - 9 / 100) (b := r)
    (by rw [hr]; linarith) (by linarith) (|R| + |m|)
  obtain ⟨l, hl, hld, hlid, hlb, hls⟩ := exists_lineSqueeze 0 (a := 9 / 20) (b := 1 / 2)
    (by norm_num) (by norm_num) |R|
  have hkid' : ∀ u, -1 / 2 + 9 / 100 ≤ u → u ≤ slotEnd g - 9 / 100 → k u = u := fun u h1 h2 =>
    hkid u (abs_le.2 ⟨by rw [hr, hm]; linarith, by rw [hr, hm]; linarith⟩)
  have hlid' : ∀ u, -9 / 20 ≤ u → u ≤ 9 / 20 → l u = u := fun u h1 h2 =>
    hlid u (by rw [sub_zero]; exact abs_le.2 ⟨by linarith, h2⟩)
  have hC : ∀ τ, ∀ z ∈ slotInner g, clampPlane k l τ z = z := by
    rintro τ z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [clampPlane, hkid' _ h1 h2, hlid' _ h3 h4, ← add_smul, sub_add_cancel, one_smul]
  have hout : ∀ τ z, ∀ i < g, (4 / 25 : ℝ) ≤ Complex.normSq (z - c i) →
      1 / 4 < ‖clampPlane k l τ z - c i‖ := by
    intro τ z i hi hz
    by_cases hzi : z ∈ slotInner g
    · rw [hC τ z hzi]
      by_contra hn
      push Not at hn
      have := (hsq z (c i) (1 / 4) (by norm_num)).2 hn
      norm_num at this
      linarith
    have hk0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hk1 : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
    have hmk : StrictMono k := strictMono_of_deriv_pos hkd
    have hml : StrictMono l := strictMono_of_deriv_pos hld
    set T := Real.smoothTransition τ with hTdef
    have hT0 : 0 ≤ T := Real.smoothTransition.nonneg τ
    have hT1 : T ≤ 1 := Real.smoothTransition.le_one τ
    -- outside a square about the slot stays outside
    have key : ∀ (f : ℝ → ℝ) (x₀ u : ℝ), StrictMono f → f (x₀ - 2 / 5) = x₀ - 2 / 5 →
        f (x₀ + 2 / 5) = x₀ + 2 / 5 → 2 / 5 ≤ |u - x₀| →
        1 / 4 < |(1 - T) * u + T * f u - x₀| := fun f x₀ u hf e1 e2 hu => by
      rcases le_abs.1 hu with h' | h'
      · have := hf.monotone (show x₀ + 2 / 5 ≤ u by linarith)
        exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
      · have := hf.monotone (show u ≤ x₀ - 2 / 5 by linarith)
        exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)
    rcases le_or_gt (2 / 5) |z.re - i| with h | h
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      have := key k i z.re hmk (hkid' _ (by linarith) (by linarith))
        (hkid' _ (by linarith) (by linarith)) h
      simpa [clampPlane, c, ← hTdef] using this
    · rcases le_or_gt (2 / 5) |z.im| with h' | h'
      · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
        have := key l 0 z.im hml (hlid' _ (by norm_num) (by norm_num))
          (hlid' _ (by norm_num) (by norm_num)) (by simpa using h')
        simpa [clampPlane, c, ← hTdef] using this
      · rw [abs_lt] at h h'
        exact absurd ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ hzi
  -- where the pushes act
  have hin : ∀ τ z, ∀ i < g, Complex.normSq (z - c i) < 4 / 25 →
      seqPush c h τ g z ∈ slotInner g := fun τ z i hi hz => by
    rw [P.seqPush_of_mem τ hc hi hz]
    refine mem_slotInner_of_near hi ((hsq _ _ _ (by norm_num)).1 ?_)
    exact le_trans ((P.radialPush_lt_iff τ (c i) z).2 hz).le (by norm_num)
  refine ⟨fun τ => clampPlane k l τ ∘ seqPush c h τ g,
    (isPlaneFamily_clampPlane hk hkd hl hld).comp (P.isPlaneFamily_seqPush g), fun z => ?_,
    fun τ z i hi hz => ?_, fun z hz τ => ?_, fun z hz => ?_, fun τ z hz hfar => ?_, ?_⟩
  · have e : ∀ m, seqPush c h 0 m z = z := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => simp [seqPush, ih, radialPush, radialPushFactor, Real.smoothTransition.zero]
    simp [e g, clampPlane, Real.smoothTransition.zero]
  · have hz' : Complex.normSq (z - c i) ≤ 1 / 400 :=
      le_of_le_of_eq ((hsq z (c i) (1 / 20) (by norm_num)).2 hz) (by norm_num)
    simp only [comp_apply]
    rw [P.seqPush_of_mem τ hc hi (by linarith),
      P.radialPush_of_notMem τ (Or.inl hz'), hC τ z (mem_slotInner_of_near hi
        (hz.trans (by norm_num)))]
  · by_cases hd : ∃ i < g, Complex.normSq (z - c i) < 4 / 25
    · obtain ⟨i, hi, hd⟩ := hd
      refine ⟨_, slotInner_subset g (hin τ z i hi hd), ?_⟩
      simp only [comp_apply]
      rw [hC τ _ (hin τ z i hi hd)]
      exact right_mem_segment ℝ _ _
    · push Not at hd
      refine ⟨⟨k z.re, l z.im⟩, ?_, by
        simp only [comp_apply]
        rw [P.seqPush_of_far τ g hd]; exact clampPlane_mem_segment k l τ z⟩
      have hz0 := (Complex.abs_re_le_norm z).trans ((hR z hz).trans (le_abs_self R))
      have hz2 := (Complex.abs_im_le_norm z).trans ((hR z hz).trans (le_abs_self R))
      obtain ⟨h1, h2⟩ := abs_lt.1 (hkb z.re ((abs_sub _ _).trans (by linarith)))
      obtain ⟨h3, h4⟩ := abs_lt.1 (hlb z.im (by rw [sub_zero]; exact hz2))
      exact ⟨⟨by simp only; linarith [hr, hm], by simp only; linarith [hr, hm]⟩,
        by simp only; linarith, by simp only; linarith⟩
  · have hT1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one
    by_cases hd : ∃ i < g, Complex.normSq (z - c i) < 4 / 25
    · obtain ⟨i, hi, hd⟩ := hd
      simp only [comp_apply]
      rw [hC 1 _ (hin 1 z i hi hd)]
      refine ⟨slotInner_subset g (hin 1 z i hi hd), fun j hj => ?_⟩
      suffices hs : 1 / 16 < Complex.normSq (seqPush c h 1 g z - c j) by
        by_contra hn
        push Not at hn
        have := (hsq _ (c j) (1 / 4) (by norm_num)).2 hn
        linarith
      rcases eq_or_ne j i with rfl | hne
      · rw [P.seqPush_of_mem 1 hc hj hd, P.normSq_radialPush 1, pushLevel, hT1]
        have ht := ht₀' (⟨j, hj⟩, z) ⟨mem_univ _, hz⟩
        have := P.strictMono.monotone ((min_le_left t₀ (1 / 10)).trans ht)
        rw [hhp] at this
        linarith
      · refine lt_of_lt_of_le (by norm_num) (P.le_normSq_seqPush 1 hc hj ?_)
        by_contra hlt
        push Not at hlt
        have := hc j hj i hi hne
        have hn := norm_sub_le_norm_sub_add_norm_sub (c j) z (c i)
        rw [norm_sub_rev (c j) z] at hn
        simp only [← Complex.sq_norm] at this hlt hd
        nlinarith [norm_nonneg (c j - c i), norm_nonneg (z - c i), norm_nonneg (z - c j),
          sq_nonneg (‖z - c i‖ - ‖z - c j‖)]
    · push Not at hd
      simp only [comp_apply]
      rw [P.seqPush_of_far 1 g hd]
      have hz0 := (Complex.abs_re_le_norm z).trans ((hR z hz).trans (le_abs_self R))
      have hz2 := (Complex.abs_im_le_norm z).trans ((hR z hz).trans (le_abs_self R))
      obtain ⟨h1, h2⟩ := abs_lt.1 (hkb z.re ((abs_sub _ _).trans (by linarith)))
      obtain ⟨h3, h4⟩ := abs_lt.1 (hlb z.im (by rw [sub_zero]; exact hz2))
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun j hj => hout 1 z j hj (hd j hj)⟩ <;>
        simp [clampPlane, hT1] <;> linarith [hr, hm]
  · simp only [comp_apply]
    rw [P.seqPush_of_far τ g fun i hi => ?_, hC τ z hz]
    rw [← Complex.sq_norm]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (hfar i hi) 2)
  · obtain ⟨u₀, hu₀⟩ := hks (-((g : ℝ) + 1))
    obtain ⟨u₁, hu₁⟩ := hks ((g : ℝ) + 1)
    obtain ⟨v₀, hv₀⟩ := hls (-1)
    obtain ⟨v₁, hv₁⟩ := hls 1
    refine ⟨|u₀| + |u₁| + |v₀| + |v₁| + 1, fun y hy hy' => ?_⟩
    obtain ⟨u, hu⟩ := hks y.re
    obtain ⟨v, hv⟩ := hls y.im
    obtain ⟨z, hz⟩ := P.surjective_seqPush (c := c) 1 g ⟨u, v⟩
    refine ⟨z, ?_, by
      simp only [comp_apply]
      rw [hz, clampPlane, Real.smoothTransition.one, sub_self, zero_smul, zero_add,
        one_smul]
      exact Complex.ext hu hv⟩
    have hmk : StrictMono k := strictMono_of_deriv_pos hkd
    have hml : StrictMono l := strictMono_of_deriv_pos hld
    rw [abs_le] at hy hy'
    have h1 : u₀ ≤ u := hmk.le_iff_le.1 (by linarith)
    have h2 : u ≤ u₁ := hmk.le_iff_le.1 (by linarith)
    have h3 : v₀ ≤ v := hml.le_iff_le.1 (by linarith)
    have h4 : v ≤ v₁ := hml.le_iff_le.1 (by linarith)
    have hb : ‖(⟨u, v⟩ : ℂ)‖ ≤ |u₀| + |u₁| + |v₀| + |v₁| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hu' : |u| ≤ |u₀| + |u₁| := abs_le.2
        ⟨by linarith [neg_abs_le u₀, abs_nonneg u₁], by linarith [le_abs_self u₁, abs_nonneg u₀]⟩
      have hv' : |v| ≤ |v₀| + |v₁| := abs_le.2
        ⟨by linarith [neg_abs_le v₀, abs_nonneg v₁], by linarith [le_abs_self v₁, abs_nonneg v₀]⟩
      simp only
      linarith
    by_cases hd : ∃ i < g, Complex.normSq (z - c i) < 4 / 25
    · obtain ⟨i, hi, hd⟩ := hd
      rw [P.seqPush_of_mem 1 hc hi hd] at hz
      have h5 := ((P.radialPush_lt_iff 1 (c i) z).2 hd).le
      rw [hz] at h5
      have e : ((2 : ℝ) / 5) ^ 2 = 4 / 25 := by norm_num
      rw [← e, hsq _ _ _ (by norm_num)] at h5
      have h6 := (hsq z (c i) (2 / 5) (by norm_num)).1 (e ▸ hd.le)
      have h7 := norm_le_norm_add_norm_sub' z ⟨u, v⟩
      have h8 := norm_sub_le_norm_sub_add_norm_sub z (c i) ⟨u, v⟩
      rw [norm_sub_rev (c i) _] at h8
      linarith
    · push Not at hd
      rw [P.seqPush_of_far 1 g hd] at hz
      rw [hz]
      linarith

end FieldTheoryResults.Orbifold

end
