import Canon.Lemmas.Braid.PointFamily.Rectangle
import Canon.Lemmas.Braid.PointFamily.Vertex

/-!
# Quasipositive monodromy of point families

A family of `m + 1`-point sets over the plane minus finitely many vertices, at each of which it
extends or makes a positive half twist, has a quasipositive braid along every circle that goes
counterclockwise around all the vertices.

The proof cuts a square around the vertices into rectangles with one vertex at most, whose
boundaries are deformed to small circles around the vertices.

## Main results

* `Braid.IsPointFamily.exists_strands_circleMap`: the strands over a circle, with their
  monodromy and holonomy.
* `Braid.IsPointFamily.isQuasipositive_circleMap`: the holonomy is quasipositive.
-/

open Set Real Complex Function

namespace Braid

variable {m : ℕ} {E : ℂ → Set ℂ} {U V : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ}

/-- The real part along a circle. -/
theorem circleMap_re_eq (c : ℂ) (ρ θ : ℝ) : (circleMap c ρ θ).re = c.re + ρ * Real.cos θ := by
  rw [← circleMap_zero_re, ← circleMap_sub_center c ρ θ, sub_re, add_sub_cancel]

/-- The imaginary part along a circle. -/
theorem circleMap_im_eq (c : ℂ) (ρ θ : ℝ) : (circleMap c ρ θ).im = c.im + ρ * Real.sin θ := by
  rw [← circleMap_zero_im, ← circleMap_sub_center c ρ θ, sub_im, add_sub_cancel]

/-- Linear interpolation stays below a common bound. -/
theorem combination_le {a b t u : ℝ} (ha : a ≤ t) (hb : b ≤ t) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * b ≤ t := by
  nlinarith [hu.1, hu.2]

/-- A sine or a cosine that is as large as at `π / 4` exceeds one half. -/
theorem half_le_of_sqrt_two_div_two_le {s : ℝ} (h : √2 / 2 ≤ s) : 1 / 2 ≤ s := by
  have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  linarith

/-- In the middle half of a half turn the sine is at least one half. -/
theorem half_le_sin_of_mem {t : ℝ} (h : t ∈ Icc (π / 4) (3 * π / 4)) : 1 / 2 ≤ Real.sin t := by
  refine half_le_of_sqrt_two_div_two_le ?_
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_div_four, ← Real.cos_abs (π / 2 - t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)

/-- A circle turned so that it starts in the direction of the lower left corner of a rectangle
stays, side by side, at least half its radius away from the centre in the direction of the side,
and so does its interpolation with the boundary loop of the rectangle. -/
theorem le_norm_rect_circle {c : ℂ} {ρ u θ : ℝ} (hρ : 0 ≤ ρ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc 0 (2 * π)) (hl : x₀ ≤ c.re - ρ) (hr : c.re + ρ ≤ x₁) (hb : y₀ ≤ c.im - ρ)
    (ht : c.im + ρ ≤ y₁) :
    ρ / 2 ≤ ‖((1 - u : ℝ) : ℂ) * rectLoop x₀ x₁ y₀ y₁ θ +
      (u : ℝ) * circleMap c ρ (θ - 3 * π / 4) - c‖ := by
  have hπ := pi_pos
  set z := ((1 - u : ℝ) : ℂ) * rectLoop x₀ x₁ y₀ y₁ θ +
    (u : ℝ) * circleMap c ρ (θ - 3 * π / 4) with hz
  have hre : z.re = (1 - u) * (rectLoop x₀ x₁ y₀ y₁ θ).re +
      u * (c.re + ρ * Real.cos (θ - 3 * π / 4)) := by
    simp [hz, circleMap_re_eq]
  have him : z.im = (1 - u) * (rectLoop x₀ x₁ y₀ y₁ θ).im +
      u * (c.im + ρ * Real.sin (θ - 3 * π / 4)) := by
    simp [hz, circleMap_im_eq]
  rcases le_total θ (π / 2) with h | h
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, him, rectLoop_of_mem_zero ⟨hθ.1, h⟩, linePath_im, sub_self, mul_zero, add_zero]
    have hs := half_le_sin_of_mem (t := -(θ - 3 * π / 4)) ⟨by linarith, by linarith [hθ.1]⟩
    rw [Real.sin_neg] at hs
    have h1 : (1 - u) * y₀ + u * (c.im + ρ * Real.sin (θ - 3 * π / 4)) ≤ c.im - ρ / 2 :=
      combination_le (by linarith) (by nlinarith) hu
    exact le_trans (by linarith) (neg_le_abs _)
  rcases le_total θ π with h' | h'
  · refine le_trans ?_ (abs_re_le_norm _)
    rw [sub_re, hre, rectLoop_of_mem_one ⟨h, h'⟩, linePath_re, sub_self, mul_zero, add_zero]
    have hs := half_le_sin_of_mem (t := π / 2 - (θ - 3 * π / 4)) ⟨by linarith, by linarith⟩
    rw [Real.sin_pi_div_two_sub] at hs
    have h1 : (1 - u) * -x₁ + u * -(c.re + ρ * Real.cos (θ - 3 * π / 4)) ≤ -(c.re + ρ / 2) :=
      combination_le (by linarith) (by nlinarith) hu
    exact le_trans (by linarith) (le_abs_self _)
  rcases le_total θ (3 * (π / 2)) with h'' | h''
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, him, rectLoop_of_mem_two ⟨h', h''⟩, linePath_im, sub_self, mul_zero, add_zero]
    have hs := half_le_sin_of_mem (t := θ - 3 * π / 4) ⟨by linarith, by linarith⟩
    have h1 : (1 - u) * -y₁ + u * -(c.im + ρ * Real.sin (θ - 3 * π / 4)) ≤ -(c.im + ρ / 2) :=
      combination_le (by linarith) (by nlinarith) hu
    exact le_trans (by linarith) (le_abs_self _)
  · refine le_trans ?_ (abs_re_le_norm _)
    rw [sub_re, hre, rectLoop_of_mem_three ⟨h'', hθ.2⟩, linePath_re, sub_self, mul_zero, add_zero]
    have hs := half_le_sin_of_mem (t := θ - 3 * π / 4 - π / 2) ⟨by linarith, by linarith [hθ.2]⟩
    rw [Real.sin_sub_pi_div_two] at hs
    have h1 : (1 - u) * x₀ + u * (c.re + ρ * Real.cos (θ - 3 * π / 4)) ≤ c.re - ρ / 2 :=
      combination_le (by linarith) (by nlinarith) hu
    exact le_trans (by linarith) (neg_le_abs _)

/-- The boundary loop of a rectangle runs in the rectangle. -/
theorem rectLoop_mem (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    (rectLoop x₀ x₁ y₀ y₁ θ).re ∈ Icc x₀ x₁ ∧ (rectLoop x₀ x₁ y₀ y₁ θ).im ∈ Icc y₀ y₁ :=
  have hB : RectBoundaryIn {p : ℂ | p.re ∈ Icc x₀ x₁ ∧ p.im ∈ Icc y₀ y₁} x₀ x₁ y₀ y₁ :=
    fun _ h h' _ => ⟨h, h'⟩
  hB.rectLoop_mapsTo hx hy hθ

/-- **The boundary of a rectangle and a circle inside.** -/
theorem IsPointFamily.isConj_rectLoop_circleMap (hE : IsPointFamily m E U) {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : x₀ ≤ c.re - ρ) (hr : c.re + ρ ≤ x₁) (hb : y₀ ≤ c.im - ρ)
    (ht : c.im + ρ ≤ y₁)
    (hU : ∀ p : ℂ, p.re ∈ Icc x₀ x₁ → p.im ∈ Icc y₀ y₁ → ρ / 2 ≤ ‖p - c‖ → p ∈ U)
    {g g' : BraidGroup (m + 1)} (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g)
    (hg' : PathBraid E (fun θ => circleMap c ρ (θ - 3 * π / 4)) 0 (2 * π) g') : IsConj g g' := by
  refine PathBraid.isConj_of_family hE (H := fun u θ =>
    ((1 - u : ℝ) : ℂ) * rectLoop x₀ x₁ y₀ y₁ θ + (u : ℝ) * circleMap c ρ (θ - 3 * π / 4))
    (((by fun_prop : Continuous fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ)).mul
      ((continuous_rectLoop _ _ _ _).comp continuous_snd)).add
      ((continuous_ofReal.comp continuous_fst).mul
        ((continuous_circleMap c ρ).comp (continuous_snd.sub continuous_const))))
    (fun u hu θ hθ => ?_) (fun u _ => ?_) (hg.congr fun θ _ => by simp)
    (hg'.congr fun θ _ => by simp)
  · have hmem := rectLoop_mem (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁) (by linarith)
      (by linarith) hθ
    have hs := Real.sin_le_one (θ - 3 * π / 4)
    have hs' := Real.neg_one_le_sin (θ - 3 * π / 4)
    have hc := Real.cos_le_one (θ - 3 * π / 4)
    have hc' := Real.neg_one_le_cos (θ - 3 * π / 4)
    have comb : ∀ {a b l r : ℝ}, a ∈ Icc l r → b ∈ Icc l r → (1 - u) * a + u * b ∈ Icc l r :=
      fun ha hb => (convex_Icc _ _) ha hb (by linarith [hu.2]) hu.1 (sub_add_cancel 1 u)
    refine hU _ ?_ ?_ (le_norm_rect_circle hρ hu hθ hl hr hb ht)
    · simpa [circleMap_re_eq] using
        comb hmem.1 (b := c.re + ρ * Real.cos (θ - 3 * π / 4)) ⟨by nlinarith, by nlinarith⟩
    · simpa [circleMap_im_eq] using
        comb hmem.2 (b := c.im + ρ * Real.sin (θ - 3 * π / 4)) ⟨by nlinarith, by nlinarith⟩
  · rw [rectLoop_two_pi, show (2 * π - 3 * π / 4) = (0 - 3 * π / 4) + 2 * π by ring,
      periodic_circleMap c ρ]

/-- Circles about one centre, however turned, have conjugate braids if the circles between them
avoid the vertices. -/
theorem IsPointFamily.isConj_circleMap (hE : IsPointFamily m E U) {c : ℂ} {ρ ρ' φ φ' : ℝ}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, circleMap c ((1 - u) * ρ + u * ρ') θ ∈ U)
    {g g' : BraidGroup (m + 1)}
    (hg : PathBraid E (fun θ => circleMap c ρ (θ + φ)) 0 (2 * π) g)
    (hg' : PathBraid E (fun θ => circleMap c ρ' (θ + φ')) 0 (2 * π) g') : IsConj g g' :=
  PathBraid.isConj_of_family hE
    (H := fun u θ => circleMap c ((1 - u) * ρ + u * ρ') (θ + ((1 - u) * φ + u * φ')))
    (by unfold circleMap; fun_prop) (fun u hu θ _ => hU u hu _)
    (fun u _ => by
      rw [show 2 * π + ((1 - u) * φ + u * φ') = (0 + ((1 - u) * φ + u * φ')) + 2 * π by ring,
        periodic_circleMap c _])
    (hg.congr fun θ _ => by simp) (hg'.congr fun θ _ => by simp)

/-- A rectangle all of whose points lie in the family has a trivial braid. -/
theorem IsPointFamily.eq_one_of_rectLoop (hE : IsPointFamily m E U) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hU : ∀ p : ℂ, p.re ∈ Icc x₀ x₁ → p.im ∈ Icc y₀ y₁ → p ∈ U) {g : BraidGroup (m + 1)}
    (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g) : g = 1 := by
  set c : ℂ := ⟨x₀, y₀⟩ with hc
  obtain ⟨g', hg'⟩ := hE.exists_pathBraid (γ := fun _ => c) (α := 0) (β := 2 * π) (by positivity)
    continuousOn_const fun _ _ => hU c ⟨le_rfl, hx⟩ ⟨le_rfl, hy⟩
  have h := PathBraid.isConj_of_family hE
    (H := fun u θ => ((1 - u : ℝ) : ℂ) * rectLoop x₀ x₁ y₀ y₁ θ + (u : ℝ) * c)
    (((by fun_prop : Continuous fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ)).mul
      ((continuous_rectLoop _ _ _ _).comp continuous_snd)).add (by fun_prop))
    (fun u hu θ hθ => by
      have hmem := rectLoop_mem hx hy hθ
      have comb : ∀ {a l r : ℝ}, a ∈ Icc l r → (1 - u) * a + u * l ∈ Icc l r := fun ha =>
        (convex_Icc _ _) ha ⟨le_rfl, ha.1.trans ha.2⟩ (by linarith [hu.2]) hu.1 (sub_add_cancel 1 u)
      exact hU _ (by simpa [hc] using comb hmem.1) (by simpa [hc] using comb hmem.2))
    (fun u _ => by rw [rectLoop_two_pi]) (hg.congr fun θ _ => by simp)
    (hg'.congr fun θ _ => by simp)
  rwa [hg'.eq_one_of_const, isConj_one_left] at h

/-- **Rectangles have quasipositive braids.** -/
theorem IsPointFamily.isQuasipositive_rectLoop (hV : V.Finite) (hE : IsPointFamily m E Vᶜ)
    (hloc : ∀ v ∈ V, IsHalfTwistsAt m E v) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hB : RectBoundaryIn Vᶜ x₀ x₁ y₀ y₁) {g : BraidGroup (m + 1)}
    (hg : PathBraid E (rectLoop x₀ x₁ y₀ y₁) 0 (2 * π) g) : IsQuasipositive g := by
  induction hn : (V ∩ {p : ℂ | p.re ∈ Ioo x₀ x₁ ∧ p.im ∈ Ioo y₀ y₁}).ncard
    using Nat.strong_induction_on generalizing x₀ x₁ y₀ y₁ g with
  | _ n ih =>
  subst hn
  set inner := fun x₀ x₁ y₀ y₁ : ℝ => V ∩ {p : ℂ | p.re ∈ Ioo x₀ x₁ ∧ p.im ∈ Ioo y₀ y₁}
  have hin : ∀ p ∈ V, p.re ∈ Icc x₀ x₁ → p.im ∈ Icc y₀ y₁ → p ∈ inner x₀ x₁ y₀ y₁ := by
    intro p hp h h'
    have hside : ¬(p.re = x₀ ∨ p.re = x₁ ∨ p.im = y₀ ∨ p.im = y₁) := fun hs => hB p h h' hs hp
    push Not at hside
    exact ⟨hp, ⟨h.1.lt_of_ne' hside.1, h.2.lt_of_ne hside.2.1⟩,
      ⟨h'.1.lt_of_ne' hside.2.2.1, h'.2.lt_of_ne hside.2.2.2⟩⟩
  have hfin : (inner x₀ x₁ y₀ y₁).Finite := hV.inter_of_left _
  rcases le_or_gt (inner x₀ x₁ y₀ y₁).ncard 1 with hle | hgt
  · rcases (inner x₀ x₁ y₀ y₁).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · rw [hE.eq_one_of_rectLoop hx hy (fun p h h' hp => by
        have := hin p hp h h'
        rw [he] at this
        exact this) hg]
      exact isQuasipositive_one
    · have honly : ∀ p ∈ inner x₀ x₁ y₀ y₁, p = v := fun p hp =>
        (ncard_le_one hfin).1 hle p hp v hv
      obtain ⟨hvV, hvx, hvy⟩ := hv
      obtain ⟨ρ, hρ, g', hg', hq⟩ := (hloc v hvV).exists_circleMap
          (ε := min (min (v.re - x₀) (x₁ - v.re)) (min (v.im - y₀) (y₁ - v.im))) (by
        simp only [lt_min_iff, sub_pos]
        exact ⟨⟨hvx.1, hvx.2⟩, hvy.1, hvy.2⟩)
      have hρε := hρ.2
      simp only [lt_min_iff] at hρε
      obtain ⟨⟨hl, hr⟩, hb, ht⟩ := hρε
      have hU : ∀ p : ℂ, p.re ∈ Icc x₀ x₁ → p.im ∈ Icc y₀ y₁ → p ≠ v → p ∈ Vᶜ :=
        fun p h h' hne hp => hne (honly p (hin p hp h h'))
      have hcirc : ∀ θ, circleMap v ρ θ ∈ Vᶜ := fun θ => by
        have hs := abs_le.1 (Real.abs_sin_le_one θ)
        have hc := abs_le.1 (Real.abs_cos_le_one θ)
        have e1 := circleMap_re_eq v ρ θ
        have e2 := circleMap_im_eq v ρ θ
        refine hU _ (e1 ▸ ⟨?_, ?_⟩) (e2 ▸ ⟨?_, ?_⟩) (circleMap_ne_center hρ.1.ne') <;>
          nlinarith [hρ.1, hs.1, hs.2, hc.1, hc.2]
      obtain ⟨g'', hg''⟩ := hE.exists_pathBraid (α := 0) (β := 2 * π)
        (γ := fun θ => circleMap v ρ (θ - 3 * π / 4)) (by positivity)
        ((continuous_circleMap v ρ).comp (by fun_prop)).continuousOn fun θ _ => hcirc _
      refine hq.of_isConj ((hE.isConj_rectLoop_circleMap hρ.1.le (by linarith) (by linarith)
        (by linarith) (by linarith) (fun p h h' hp => hU p h h' fun e => ?_) hg hg'').trans
        (hE.isConj_circleMap (ρ := ρ) (φ := -(3 * π / 4)) (φ' := 0) (fun u _ θ => ?_)
          (hg''.congr fun θ _ => ?_) (hg'.congr (γ' := fun θ => circleMap v ρ (θ + 0))
            fun θ _ => by simp)))
      · rw [e, sub_self, norm_zero] at hp
        linarith [hρ.1]
      · rw [← add_mul, sub_add_cancel, one_mul]
        exact hcirc θ
      · simp [sub_eq_add_neg]
  · obtain ⟨v, hv, w, hw, hne⟩ := (one_lt_ncard hfin).1 hgt
    obtain ⟨hvV, hvx, hvy⟩ := hv
    obtain ⟨hwV, hwx, hwy⟩ := hw
    have key : ∀ {s : Set ℂ} {p : ℂ}, p ∈ inner x₀ x₁ y₀ y₁ → p ∉ s →
        s ⊆ inner x₀ x₁ y₀ y₁ → s.ncard < (inner x₀ x₁ y₀ y₁).ncard := fun hp hps hs =>
      ncard_lt_ncard ⟨hs, fun h => hps (h hp)⟩ hfin
    by_cases hre : v.re = w.re
    · have him : v.im ≠ w.im := fun h => hne (Complex.ext hre h)
      wlog hvw : v.im < w.im generalizing v w
      · exact this w v (Ne.symm hne) hwV hwx hwy hvV hvx hvy hre.symm (Ne.symm him)
          (lt_of_le_of_ne (not_lt.1 hvw) (Ne.symm him))
      obtain ⟨t, ht, htV⟩ : ∃ t ∈ Ioo v.im w.im, t ∉ Complex.im '' V :=
        ((Ioo_infinite hvw).sdiff (hV.image _)).nonempty
      have hty : t ∈ Ioo y₀ y₁ := ⟨hvy.1.trans ht.1, ht.2.trans hwy.2⟩
      have hl : RectBoundaryIn Vᶜ x₀ x₁ y₀ t := fun p h h' hs hp => by
        have := hin p hp h ⟨h'.1, h'.2.trans hty.2.le⟩
        rcases hs with e | e | e | e
        · exact this.2.1.1.ne' e
        · exact this.2.1.2.ne e
        · exact this.2.2.1.ne' e
        · exact htV ⟨p, hp, e⟩
      have hu : RectBoundaryIn Vᶜ x₀ x₁ t y₁ := fun p h h' hs hp => by
        have := hin p hp h ⟨hty.1.le.trans h'.1, h'.2⟩
        rcases hs with e | e | e | e
        · exact this.2.1.1.ne' e
        · exact this.2.1.2.ne e
        · exact htV ⟨p, hp, e⟩
        · exact this.2.2.2.ne e
      obtain ⟨c, g₁, g₂, hg₁, hg₂, rfl⟩ := hE.exists_split_horizontal hB hty hx hl hu hg
      refine (ih _ (key (p := w) ⟨hwV, hwx, hwy⟩ ?_ ?_) hx hty.1.le hl hg₁ rfl).mul
        ((ih _ (key (p := v) ⟨hvV, hvx, hvy⟩ ?_ ?_) hx hty.2.le hu hg₂ rfl).conj c)
      · exact fun h => absurd h.2.2.2 (by linarith [ht.2])
      · exact fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hty.2⟩
      · exact fun h => absurd h.2.2.1 (by linarith [ht.1])
      · exact fun p hp => ⟨hp.1, hp.2.1, hty.1.trans hp.2.2.1, hp.2.2.2⟩
    · wlog hvw : v.re < w.re generalizing v w
      · exact this w v (Ne.symm hne) hwV hwx hwy hvV hvx hvy (Ne.symm hre)
          (lt_of_le_of_ne (not_lt.1 hvw) (Ne.symm hre))
      obtain ⟨t, ht, htV⟩ : ∃ t ∈ Ioo v.re w.re, t ∉ Complex.re '' V :=
        ((Ioo_infinite hvw).sdiff (hV.image _)).nonempty
      have htx : t ∈ Ioo x₀ x₁ := ⟨hvx.1.trans ht.1, ht.2.trans hwx.2⟩
      have hl : RectBoundaryIn Vᶜ x₀ t y₀ y₁ := fun p h h' hs hp => by
        have := hin p hp ⟨h.1, h.2.trans htx.2.le⟩ h'
        rcases hs with e | e | e | e
        · exact this.2.1.1.ne' e
        · exact htV ⟨p, hp, e⟩
        · exact this.2.2.1.ne' e
        · exact this.2.2.2.ne e
      have hu : RectBoundaryIn Vᶜ t x₁ y₀ y₁ := fun p h h' hs hp => by
        have := hin p hp ⟨htx.1.le.trans h.1, h.2⟩ h'
        rcases hs with e | e | e | e
        · exact htV ⟨p, hp, e⟩
        · exact this.2.1.2.ne e
        · exact this.2.2.1.ne' e
        · exact this.2.2.2.ne e
      obtain ⟨c, g₁, g₂, hg₁, hg₂, rfl⟩ := hE.exists_split_vertical hB htx hy hl hu hg
      refine ((ih _ (key (p := v) ⟨hvV, hvx, hvy⟩ ?_ ?_) htx.2.le hy hu hg₂ rfl).conj c).mul
        (ih _ (key (p := w) ⟨hwV, hwx, hwy⟩ ?_ ?_) htx.1.le hy hl hg₁ rfl)
      · exact fun h => absurd h.2.1.1 (by linarith [ht.1])
      · exact fun p hp => ⟨hp.1, ⟨htx.1.trans hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩
      · exact fun h => absurd h.2.1.2 (by linarith [ht.2])
      · exact fun p hp => ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans htx.2⟩, hp.2.2⟩

/-- The strands of a family over a circle around the vertices, their monodromy and their
holonomy, radius and height being the imaginary and the real part. -/
theorem IsPointFamily.exists_strands_circleMap (hE : IsPointFamily m E U) {c : ℂ} {R : ℝ}
    (hR : ∀ θ, circleMap c R θ ∈ U) :
    ∃ (π' : Equiv.Perm (Fin (m + 1))) (r z : Fin (m + 1) → ℝ → ℝ) (g : BraidGroup (m + 1)),
      (∀ a, Continuous (r a)) ∧ (∀ a, Continuous (z a)) ∧
      (∀ θ a b, r a θ = r b θ → z a θ = z b θ → a = b) ∧
      (∀ θ, range (fun a => (z a θ : ℂ) + r a θ * I) = E (circleMap c R θ)) ∧
      (∀ a θ, r a (θ + 2 * π) = r (π' a) θ) ∧ (∀ a θ, z a (θ + 2 * π) = z (π' a) θ) ∧
      Holonomy r z 0 (2 * π) g := by
  obtain ⟨e, he⟩ := hE.exists_lift (continuous_circleMap c R) hR
  have hec : ∀ a, Continuous (e a) := fun a => continuousOn_univ.1 (he.continuousOn a)
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq isPreconnected_univ he.continuousOn
    (fun a => ((hec a).comp (continuous_add_const (2 * π))).continuousOn) he.injective
    (fun θ _ => he.injective (θ + 2 * π) trivial) fun θ _ => by
      refine (he.range_eq (θ + 2 * π) trivial).trans ?_
      rw [periodic_circleMap c R θ]
      exact (he.range_eq θ trivial).symm
  obtain ⟨g, hg⟩ := IsLiftOn.exists_holonomy (E := E) (γ := circleMap c R) (α := 0) (β := 2 * π)
    (by positivity) ⟨fun a => (he.continuousOn a).mono (subset_univ _),
      fun t _ => he.injective t trivial, fun t _ => he.range_eq t trivial⟩
  refine ⟨τ, fun a θ => (e a θ).im, fun a θ => (e a θ).re, g,
    fun a => continuous_im.comp (hec a), fun a => continuous_re.comp (hec a),
    fun θ a b h h' => he.injective θ trivial (Complex.ext h' h), fun θ => ?_,
    fun a θ => congrArg Complex.im (hτ θ trivial a),
    fun a θ => congrArg Complex.re (hτ θ trivial a), hg⟩
  simpa [re_add_im] using he.range_eq θ trivial

/-- **The braid of a circle around all the vertices is quasipositive.**  The family has `m + 1`
points over the plane minus the finite set `V`, and makes positive half twists or extends at
every point of `V`. -/
theorem IsPointFamily.isQuasipositive_circleMap (hV : V.Finite) (hE : IsPointFamily m E Vᶜ)
    (hloc : ∀ v ∈ V, IsHalfTwistsAt m E v) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ v ∈ V, ‖v‖ < R) {r z : Fin (m + 1) → ℝ → ℝ}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * π))) (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * π)))
    (hinj : ∀ θ ∈ Icc 0 (2 * π), ∀ a b, r a θ = r b θ → z a θ = z b θ → a = b)
    (hrange : ∀ θ ∈ Icc 0 (2 * π),
      range (fun a => (z a θ : ℂ) + r a θ * I) = E (circleMap 0 R θ))
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * π) g) : IsQuasipositive g := by
  have hge : ∀ p : ℂ, R ≤ ‖p‖ → p ∈ Vᶜ := fun p h hp => (hR p hp).not_ge h
  have hcirc : PathBraid E (fun θ => circleMap 0 R (θ + 0)) 0 (2 * π) g := by
    refine ⟨fun a θ => (z a θ : ℂ) + r a θ * I, ⟨fun a => ?_, fun θ hθ a b h => ?_, ?_⟩, ?_⟩
    · exact (continuous_ofReal.comp_continuousOn (hz a)).add
        ((continuous_ofReal.comp_continuousOn (hr a)).mul continuousOn_const)
    · refine hinj θ hθ a b ?_ ?_
      · simpa using congrArg Complex.im h
      · simpa using congrArg Complex.re h
    · intro θ hθ
      rw [add_zero]
      exact hrange θ hθ
    · exact hg.congr (fun a θ _ => by simp) fun a θ _ => by simp
  have hB : RectBoundaryIn Vᶜ (-(2 * R)) (2 * R) (-(2 * R)) (2 * R) := fun p _ _ hs => hge p <| by
    have h1 := abs_re_le_norm p
    have h2 := abs_im_le_norm p
    rcases hs with e | e | e | e
    · rw [e, abs_neg, abs_of_pos (by positivity)] at h1; linarith
    · rw [e, abs_of_pos (by positivity)] at h1; linarith
    · rw [e, abs_neg, abs_of_pos (by positivity)] at h2; linarith
    · rw [e, abs_of_pos (by positivity)] at h2; linarith
  have hnorm : ∀ ρ θ, 0 ≤ ρ → ‖circleMap 0 ρ θ‖ = ρ := fun ρ θ h => by
    rw [norm_circleMap_zero, abs_of_nonneg h]
  obtain ⟨g₁, hg₁⟩ := hE.exists_rectLoop hB (by linarith) (by linarith)
  obtain ⟨g₂, hg₂⟩ := hE.exists_pathBraid (α := 0) (β := 2 * π)
    (γ := fun θ => circleMap 0 (2 * R) (θ - 3 * π / 4)) (by positivity)
    ((continuous_circleMap 0 (2 * R)).comp (by fun_prop)).continuousOn
    fun θ _ => hge _ (by rw [hnorm _ _ (by positivity)]; linarith)
  have h1 : IsConj g₁ g₂ := hE.isConj_rectLoop_circleMap (c := 0) (ρ := 2 * R) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (fun p _ _ h => hge p (by rw [sub_zero] at h; linarith)) hg₁ hg₂
  have h2 : IsConj g g₂ := hE.isConj_circleMap (c := 0) (φ' := -(3 * π / 4))
    (ρ' := 2 * R) (fun u hu θ => hge _ (by
      rw [hnorm _ _ (by nlinarith [hu.1, hu.2])]
      nlinarith [hu.1, hu.2])) hcirc (hg₂.congr fun θ _ => by simp [sub_eq_add_neg])
  exact (hE.isQuasipositive_rectLoop hV hloc (by linarith) (by linarith) hB hg₁).of_isConj
    (h2.trans h1.symm)

end Braid
