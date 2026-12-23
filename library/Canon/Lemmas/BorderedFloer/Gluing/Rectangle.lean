/-
Two rectangles at the punctures glued through the neck.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered

/-!
# Glued rectangles

A rectangle at the puncture of the first diagram between the ends `q`, `q'` and one of the second
between `q'.rev`, `q.rev` make with the neck between the two curves one rectangle, a region of the
glued diagram whose points outside the two discs are those of the two rectangles.

## Main definitions

* `BorderedFloer.Gluing.stripMap`: the glued coordinates.

## Main results

* `BorderedFloer.Gluing.continuousOn_stripMap`, `BorderedFloer.Gluing.injOn_stripMap`: they are
  coordinates.
* `BorderedFloer.Gluing.mem_image_stripMap_iff`: their points outside the discs are those of the
  two rectangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- Between the values of a decreasing sequence at two neighbours there is no further value. -/
theorem convex_comb_ne {n : ℕ} {a : Fin n → ℝ} (ha : StrictAnti a) {q q' : Fin n}
    (hq : q'.val = q.val + 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (r : Fin n) :
    (1 - s) * a q + s * a q' ≠ a r := by
  have h : a q' < a q := ha (by simp [Fin.lt_def, hq])
  intro e
  rcases le_or_gt r.val q.val with hr | hr
  · have := ha.antitone (show r ≤ q from hr)
    nlinarith [hs.1, hs.2]
  · have := ha.antitone (show q' ≤ r by simp [Fin.le_def, hq]; omega)
    nlinarith [hs.1, hs.2]

/-- Two points between neighbours of a decreasing sequence agree only between the same
neighbours. -/
theorem convex_comb_injective {n : ℕ} {a : Fin n → ℝ} (ha : StrictAnti a) {q q' r r' : Fin n}
    (hq : q'.val = q.val + 1) (hr : r'.val = r.val + 1) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : (1 - s) * a q + s * a q' = (1 - t) * a r + t * a r') :
    q = r := by
  have h1 : a q' < a q := ha (by simp [Fin.lt_def, hq])
  have h2 : a r' < a r := ha (by simp [Fin.lt_def, hr])
  rcases lt_trichotomy q.val r.val with hqr | hqr | hqr
  · have := ha.antitone (show q' ≤ r by simp [Fin.le_def, hq]; omega)
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  · exact Fin.ext hqr
  · have := ha.antitone (show r' ≤ q by simp [Fin.le_def, hr]; omega)
    nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- A combination of two values in an interval stays in it. -/
theorem convex_comb_mem {a b c d s : ℝ} (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d)
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) * a + s * b ∈ Ioo c d :=
  (convex_Ioo c d) ha hb (by linarith [hs.2]) hs.1 (by ring)

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The direction in the neck between the curves of `q` and `q'`. -/
def stripAngle (q q' : Fin (4 * k)) (s ρ : ℝ) : ℝ :=
  (1 - s) * neckAngle H₁ H₂ q ρ + s * neckAngle H₁ H₂ q' ρ

open Classical in
/-- The coordinates of the glued rectangle. -/
def stripMap (q q' : Fin (4 * k)) (h₁ : ℝ × ℝ → H₁.Surface) (h₂ : ℝ × ℝ → H₂.Surface)
    (p : ℝ × ℝ) : GluedSurface H₁ H₂ :=
  if 3 / 4 < p.2 then left H₁ H₂ (h₁ p)
  else if p.2 < 1 / 12 then right H₁ H₂ (h₂ (1 - p.1, 1 / (16 * p.2)))
  else neckAt H₁ H₂ p.2 (stripAngle H₁ H₂ q q' p.1 p.2)

theorem stripAngle_mem (q q' : Fin (4 * k)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ρ : ℝ) :
    stripAngle H₁ H₂ q q' s ρ ∈ Ioo (-(2 * π)) 0 :=
  convex_comb_mem (neckAngle_mem H₁ H₂ q ρ) (neckAngle_mem H₁ H₂ q' ρ) hs

/-- Beyond the bend the neck follows the coordinates of the first rectangle. -/
theorem neckAt_eq_left (q q' : Fin (4 * k)) (s : ℝ) {ρ : ℝ} (hρ : 3 / 8 ≤ ρ) :
    neckAt H₁ H₂ ρ (stripAngle H₁ H₂ q q' s ρ) = left H₁ H₂ (endPoint H₁ q q' s ρ) := by
  simp only [neckAt, stripAngle, neckAngle, bend_of_ge hρ, endPoint]
  ring_nf

/-- Before the bend the neck follows the coordinates of the second rectangle. -/
theorem neckAt_eq_right (q q' : Fin (4 * k)) (s : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (1 / 16 : ℝ) (3 / 16)) :
    neckAt H₁ H₂ ρ (stripAngle H₁ H₂ q q' s ρ) =
      right H₁ H₂ (endPoint H₂ q'.rev q.rev (1 - s) (1 / (16 * ρ))) := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hn := norm_neckAt (θ := stripAngle H₁ H₂ q q' s ρ) hρ0.le
  rw [neckAt, left_symm_eq_right H₁ H₂ (hn.symm ▸ hρ.1) (hn.symm ▸ by linarith [hρ.2]), endPoint]
  congr 2
  rw [show ((((1 - (1 - s)) * H₂.angle q'.rev + (1 - s) * H₂.angle q.rev : ℝ) : ℂ) * Complex.I) =
    -((stripAngle H₁ H₂ q q' s ρ : ℂ) * Complex.I) + (-1 : ℤ) * (2 * (π : ℂ) * Complex.I) by
      simp only [stripAngle, neckAngle, bend_of_le hρ.2]
      push_cast
      ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg]
  push_cast
  field_simp

variable {H₁ H₂} {q q' : Fin (4 * k)} {R₁ : Set H₁.Surface} {R₂ : Set H₂.Surface}
  {h₁ : ℝ × ℝ → H₁.Surface} {h₂ : ℝ × ℝ → H₂.Surface}
  (e₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    (t ≤ 3 / 4 → h₁ (s, t) = endPoint H₁ q q' s t) ∧
    (3 / 4 < t → h₁ (s, t) ∉ H₁.endChart.symm '' closedBall 0 (3 / 4)))
  (e₂ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    (t ≤ 3 / 4 → h₂ (s, t) = endPoint H₂ q'.rev q.rev s t) ∧
    (3 / 4 < t → h₂ (s, t) ∉ H₂.endChart.symm '' closedBall 0 (3 / 4)))

/-- The parameters of the second rectangle on a level of the glued one. -/
theorem second_param {s ρ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (1 / 16 : ℝ) 1) :
    1 - s ∈ Ioo (0 : ℝ) 1 ∧ 1 / (16 * ρ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by have := hρ.1; positivity, by
    rw [div_lt_one (by linarith [hρ.1])]; linarith [hρ.1]⟩

include e₁ in
/-- Beyond the bend the glued coordinates are those of the first rectangle. -/
theorem stripMap_eq_left {s ρ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ico (3 / 8 : ℝ) 1) :
    stripMap H₁ H₂ q q' h₁ h₂ (s, ρ) = left H₁ H₂ (h₁ (s, ρ)) := by
  rcases lt_or_ge (3 / 4 : ℝ) ρ with h | h
  · simp [stripMap, h]
  · rw [(e₁ s hs ρ ⟨by linarith [hρ.1], hρ.2⟩).1 h, ← neckAt_eq_left H₁ H₂ q q' s hρ.1]
    simp [stripMap, not_lt.2 h, show ¬ ρ < 12⁻¹ by linarith [hρ.1]]

include e₂ in
/-- Before the bend the glued coordinates are those of the second rectangle. -/
theorem stripMap_eq_right {s ρ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioc (1 / 16 : ℝ) (3 / 16)) :
    stripMap H₁ H₂ q q' h₁ h₂ (s, ρ) = right H₁ H₂ (h₂ (1 - s, 1 / (16 * ρ))) := by
  rcases lt_or_ge ρ (1 / 12) with h | h
  · simp [stripMap, show ρ < 12⁻¹ by linarith, show ¬ (3 / 4 : ℝ) < ρ by linarith]
  · obtain ⟨h1, h2⟩ := second_param hs ⟨hρ.1, by linarith [hρ.2]⟩
    rw [(e₂ _ h1 _ h2).1 (by rw [div_le_iff₀ (by linarith)]; linarith),
      ← neckAt_eq_right H₁ H₂ q q' s hρ]
    simp [stripMap, show ¬ ρ < 12⁻¹ by linarith,
      show ¬ (3 / 4 : ℝ) < ρ by linarith [hρ.2]]

/-- In the neck the glued coordinates are the neck ones. -/
theorem stripMap_eq_neck {s ρ : ℝ} (hρ : ρ ∈ Icc (1 / 12 : ℝ) (3 / 4)) :
    stripMap H₁ H₂ q q' h₁ h₂ (s, ρ) = neckAt H₁ H₂ ρ (stripAngle H₁ H₂ q q' s ρ) := by
  simp [stripMap, not_lt.2 hρ.2, show ¬ ρ < 12⁻¹ by linarith [hρ.1]]

include e₁ in
/-- The first rectangle is in the piece except for its corner at the puncture. -/
theorem first_mem_source {s ρ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (1 / 16 : ℝ) 1) :
    h₁ (s, ρ) ∈ (left H₁ H₂).source := by
  obtain ⟨ha, hb⟩ := e₁ s hs ρ ⟨by linarith [hρ.1], hρ.2⟩
  rcases le_or_gt ρ (3 / 4) with h | h
  · rw [ha h]
    exact neckAt_mem H₁ H₂ hρ
  · exact mem_piece H₁ H₂ fun hx =>
      hb h (image_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall) hx)

include e₂ in
/-- The second rectangle is in the piece except for its corner at the puncture. -/
theorem second_mem_source {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (1 / 16 : ℝ) 1) :
    h₂ (s, t) ∈ (right H₁ H₂).source := by
  obtain ⟨ha, hb⟩ := e₂ s hs t ⟨by linarith [ht.1], ht.2⟩
  rcases le_or_gt t (3 / 4) with h | h
  · rw [ha h, right_source, endPoint]
    have hn := norm_neckAt (θ := (1 - s) * H₂.angle q'.rev + s * H₂.angle q.rev)
      (show 0 ≤ t by linarith [ht.1])
    rw [symm_notMem_disc_iff H₂ (mem_ball_zero_iff.2 (hn.trans_lt ht.2)), hn]
    exact ht.1
  · exact mem_piece' H₁ H₂ fun hx =>
      hb h (image_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall) hx)

include e₁ in
/-- Far out the first rectangle is none of the neck's points. -/
theorem left_ne_neckAt {s ρ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (3 / 4 : ℝ) 1) {r θ : ℝ}
    (hr : r ∈ Ioc (1 / 16 : ℝ) (3 / 4)) : left H₁ H₂ (h₁ (s, ρ)) ≠ neckAt H₁ H₂ r θ := by
  intro h
  have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  refine (e₁ s hs ρ ⟨by linarith [hρ.1], hρ.2⟩).2 hρ.1 ((left H₁ H₂).injOn
    (first_mem_source e₁ hs ⟨by linarith [hρ.1], hρ.2⟩) (neckAt_mem H₁ H₂ hr') h ▸
    ⟨_, mem_closedBall_zero_iff.2 ((norm_neckAt (by linarith [hr.1])).trans_le hr.2), rfl⟩)

include e₂ in
/-- Far out the second rectangle is none of the neck's points. -/
theorem right_ne_neckAt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (3 / 4 : ℝ) 1) {r θ : ℝ}
    (hr : r ∈ Ico (1 / 12 : ℝ) 1) : right H₁ H₂ (h₂ (s, t)) ≠ neckAt H₁ H₂ r θ := by
  intro h
  obtain ⟨z, hz1, hz2, hz, hy⟩ := (left_eq_right_iff H₁ H₂
    (neckAt_mem H₁ H₂ ⟨by linarith [hr.1], hr.2⟩)
    (second_mem_source e₂ hs ⟨by linarith [ht.1], ht.2⟩)).1 h.symm
  have hn : ‖z‖ = r := by
    rw [← H₁.endChart.symm.injOn (mem_endChart_target H₁
      ((norm_neckAt (θ := θ) (by linarith [hr.1])).trans_lt hr.2)) (mem_endChart_target H₁ hz2) hz,
      norm_neckAt (by linarith [hr.1])]
  refine (e₂ s hs t ⟨by linarith [ht.1], ht.2⟩).2 ht.1 (hy ▸ ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩)
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn, div_le_iff₀ (by linarith [hr.1])]
  linarith [hr.1]

include e₁ e₂ in
/-- The glued coordinates are continuous. -/
theorem continuousOn_stripMap (hc₁ : ContinuousOn h₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hc₂ : ContinuousOn h₂ (Ioo 0 1 ×ˢ Ioo 0 1)) :
    ContinuousOn (stripMap H₁ H₂ q q' h₁ h₂) (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1) := by
  rintro ⟨s, ρ⟩ ⟨hs, hρ⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge (3 / 8 : ℝ) ρ with hA | hA
  · have hev : ∀ᶠ p in 𝓝 (s, ρ), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (3 / 8 : ℝ) 1 :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, hA, hρ.2⟩
    have h1 : ContinuousAt h₁ (s, ρ) :=
      hc₁.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, by linarith, hρ.2⟩)
    refine (ContinuousAt.comp (g := left H₁ H₂)
      ((left H₁ H₂).continuousAt (first_mem_source e₁ hs hρ)) h1).congr ?_
    filter_upwards [hev] with p hp
    exact (stripMap_eq_left e₁ hp.1 ⟨hp.2.1.le, hp.2.2⟩).symm
  rcases lt_or_ge ρ (3 / 16 : ℝ) with hB | hB
  · obtain ⟨h1, h2⟩ := second_param hs hρ
    have hev : ∀ᶠ p in 𝓝 (s, ρ), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) (3 / 16) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, hρ.1, hB⟩
    have hm : ContinuousAt (fun p : ℝ × ℝ => (1 - p.1, 1 / (16 * p.2))) (s, ρ) := by
      have : (16 : ℝ) * ρ ≠ 0 := by linarith [hρ.1]
      fun_prop (disch := exact this)
    have hc : ContinuousAt h₂ (1 - s, 1 / (16 * ρ)) :=
      hc₂.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h1, h2⟩)
    have hsrc : h₂ (1 - s, 1 / (16 * ρ)) ∈ (right H₁ H₂).source :=
      second_mem_source e₂ h1 ⟨by rw [lt_div_iff₀ (by linarith [hρ.1])]; linarith [hρ.2], h2.2⟩
    refine (ContinuousAt.comp (g := right H₁ H₂) (f := fun p : ℝ × ℝ => h₂ (1 - p.1, 1 / (16 * p.2)))
      ((right H₁ H₂).continuousAt hsrc)
      (ContinuousAt.comp (g := h₂) (f := fun p : ℝ × ℝ => (1 - p.1, 1 / (16 * p.2))) hc hm)).congr ?_
    filter_upwards [hev] with p hp
    exact (stripMap_eq_right e₂ hp.1 ⟨hp.2.1, hp.2.2.le⟩).symm
  have hev : ∀ᶠ p in 𝓝 (s, ρ), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 12 : ℝ) (3 / 4) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, by linarith, by linarith⟩
  have hang : Continuous fun p : ℝ × ℝ => stripAngle H₁ H₂ q q' p.1 p.2 :=
    ((continuous_const.sub continuous_fst).mul
      ((contDiff_neckAngle H₁ H₂ q).continuous.comp continuous_snd)).add
      (continuous_fst.mul ((contDiff_neckAngle H₁ H₂ q').continuous.comp continuous_snd))
  have hw : ContinuousAt (fun p : ℝ × ℝ =>
      (p.2 : ℂ) * Complex.exp ((stripAngle H₁ H₂ q q' p.1 p.2 : ℂ) * Complex.I)) (s, ρ) :=
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((Complex.continuous_ofReal.comp hang).mul continuous_const).cexp).continuousAt
  have hs' : (ρ : ℂ) * Complex.exp ((stripAngle H₁ H₂ q q' s ρ : ℂ) * Complex.I) ∈
      H₁.endChart.target :=
    mem_endChart_target H₁ ((norm_neckAt (by linarith [hρ.1])).trans_lt hρ.2)
  refine (ContinuousAt.comp (g := left H₁ H₂) (f := fun p : ℝ × ℝ => H₁.endChart.symm
      ((p.2 : ℂ) * Complex.exp ((stripAngle H₁ H₂ q q' p.1 p.2 : ℂ) * Complex.I)))
    ((left H₁ H₂).continuousAt (neckAt_mem H₁ H₂ hρ))
    (ContinuousAt.comp (g := H₁.endChart.symm) (f := fun p : ℝ × ℝ =>
      (p.2 : ℂ) * Complex.exp ((stripAngle H₁ H₂ q q' p.1 p.2 : ℂ) * Complex.I))
      (H₁.endChart.continuousAt_symm hs') hw)).congr ?_
  filter_upwards [hev] with p hp
  exact (stripMap_eq_neck ⟨hp.2.1.le, hp.2.2.le⟩).symm

include e₁ e₂ in
/-- The glued coordinates are injective. -/
theorem injOn_stripMap (hq : q'.val = q.val + 1) (hi₁ : InjOn h₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hi₂ : InjOn h₂ (Ioo 0 1 ×ˢ Ioo 0 1)) :
    InjOn (stripMap H₁ H₂ q q' h₁ h₂) (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1) := by
  -- the three ranges of radii have disjoint images
  have hA : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1, 3 / 4 < p.2 →
      stripMap H₁ H₂ q q' h₁ h₂ p = left H₁ H₂ (h₁ p) := fun p _ h => by
    unfold stripMap; rw [if_pos h]
  have hC : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1, p.2 < 1 / 12 →
      stripMap H₁ H₂ q q' h₁ h₂ p = right H₁ H₂ (h₂ (1 - p.1, 1 / (16 * p.2))) := fun p _ h => by
    unfold stripMap; rw [if_neg (by linarith : ¬ 3 / 4 < p.2), if_pos h]
  have hfar : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1, p.2 < 1 / 12 →
      (1 - p.1) ∈ Ioo (0 : ℝ) 1 ∧ 1 / (16 * p.2) ∈ Ioo (3 / 4 : ℝ) 1 := fun p hp h =>
    ⟨(second_param hp.1 hp.2).1,
      by rw [lt_div_iff₀ (by linarith [hp.2.1])]; linarith, (second_param hp.1 hp.2).2.2⟩
  intro p hp p' hp' h
  wlog hle : p.2 ≤ p'.2 generalizing p p'
  · exact (this hp' hp h.symm (le_of_not_ge hle)).symm
  obtain ⟨s, ρ⟩ := p
  obtain ⟨s', ρ'⟩ := p'
  rcases lt_or_ge ρ (1 / 12) with c | c
  · rw [hC _ hp c] at h
    obtain ⟨f1, f2⟩ := hfar _ hp c
    rcases lt_or_ge ρ' (1 / 12) with c' | c'
    · rw [hC _ hp' c'] at h
      obtain ⟨g1, g2⟩ := hfar _ hp' c'
      have := hi₂ ⟨f1, by linarith [f2.1], f2.2⟩ ⟨g1, by linarith [g2.1], g2.2⟩
        ((right H₁ H₂).injOn (second_mem_source e₂ f1 ⟨by linarith [f2.1], f2.2⟩)
          (second_mem_source e₂ g1 ⟨by linarith [g2.1], g2.2⟩) h)
      simp only [Prod.mk.injEq, sub_right_inj, div_eq_mul_inv, one_mul, inv_inj] at this
      rw [this.1, mul_left_cancel₀ (by norm_num) this.2]
    rcases le_or_gt ρ' (3 / 4) with b' | b'
    · rw [stripMap_eq_neck ⟨c', b'⟩] at h
      exact absurd h (right_ne_neckAt e₂ f1 f2 ⟨c', by linarith⟩)
    · rw [hA _ hp' b'] at h
      obtain ⟨z, hz1, hz2, hx, hy⟩ := (left_eq_right_iff H₁ H₂
        (first_mem_source e₁ hp'.1 hp'.2)
        (second_mem_source e₂ f1 ⟨by linarith [f2.1], f2.2⟩)).1 h.symm
      have hz : 3 / 4 < ‖z‖ := not_le.1 fun hle' => (e₁ s' hp'.1 ρ' ⟨by linarith, hp'.2.2⟩).2 b'
        (hx ▸ ⟨z, mem_closedBall_zero_iff.2 hle', rfl⟩)
      refine absurd (hy ▸ ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩)
        ((e₂ _ f1 _ ⟨by linarith [f2.1], f2.2⟩).2 f2.1)
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
      linarith
  rcases le_or_gt ρ (3 / 4) with b | b
  · rw [stripMap_eq_neck ⟨c, b⟩] at h
    rcases le_or_gt ρ' (3 / 4) with b' | b'
    · rw [stripMap_eq_neck ⟨c.trans hle, b'⟩] at h
      have h1 := (left H₁ H₂).injOn (neckAt_mem H₁ H₂ hp.2) (neckAt_mem H₁ H₂ hp'.2) h
      have hn := norm_neckAt (θ := stripAngle H₁ H₂ q q' s ρ) (show 0 ≤ ρ by linarith)
      have hn' := norm_neckAt (θ := stripAngle H₁ H₂ q q' s' ρ') (show 0 ≤ ρ' by linarith)
      have h2 := H₁.endChart.symm.injOn (x₁ := (ρ : ℂ) * _) (x₂ := (ρ' : ℂ) * _)
        (mem_endChart_target H₁ (hn.trans_lt hp.2.2))
        (mem_endChart_target H₁ (hn'.trans_lt hp'.2.2)) h1
      have hρ : ρ = ρ' := by rw [← hn, h2, hn']
      subst hρ
      have h3 := eq_of_exp_eq (stripAngle_mem H₁ H₂ q q' ⟨hp.1.1.le, hp.1.2.le⟩ ρ)
        (stripAngle_mem H₁ H₂ q q' ⟨hp'.1.1.le, hp'.1.2.le⟩ ρ)
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h2)
      have hne : neckAngle H₁ H₂ q' ρ - neckAngle H₁ H₂ q ρ ≠ 0 :=
        sub_ne_zero.2 ((neckAngle_strictAnti H₁ H₂ ρ).injective.ne
          fun e => by simp [e] at hq)
      simp only [stripAngle] at h3
      rw [show s = s' from mul_right_cancel₀ hne (by linarith)]
    · rw [hA _ hp' b'] at h
      exact absurd h.symm (left_ne_neckAt e₁ hp'.1 ⟨b', hp'.2.2⟩ ⟨by linarith, b⟩)
  · have b' : 3 / 4 < ρ' := b.trans_le hle
    rw [hA _ hp b, hA _ hp' b'] at h
    exact hi₁ ⟨hp.1, by linarith, hp.2.2⟩ ⟨hp'.1, by linarith, hp'.2.2⟩
      ((left H₁ H₂).injOn (first_mem_source e₁ hp.1 hp.2) (first_mem_source e₁ hp'.1 hp'.2) h)

include e₁ e₂ in
/-- Outside the discs the glued rectangle has the points of the two rectangles. -/
theorem mem_image_stripMap_iff (hR₁ : h₁ '' (Ioo 0 1 ×ˢ Ioo 0 1) = R₁)
    (hR₂ : h₂ '' (Ioo 0 1 ×ˢ Ioo 0 1) = R₂) :
    (∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2),
      (left H₁ H₂ x ∈ stripMap H₁ H₂ q q' h₁ h₂ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1) ↔
        x ∈ R₁)) ∧
    ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2),
      (right H₁ H₂ y ∈ stripMap H₁ H₂ q q' h₁ h₂ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1) ↔
        y ∈ R₂) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨s, ρ⟩, ⟨hs, hρ⟩, h⟩
    rcases lt_or_ge ρ (1 / 2) with hA | hA
    · exfalso
      rcases lt_or_ge ρ (1 / 12) with hB | hB
      · rw [stripMap_eq_right e₂ hs ⟨hρ.1, by linarith⟩] at h
        obtain ⟨h1, h2⟩ := second_param hs hρ
        have ht : 3 / 4 < 1 / (16 * ρ) := by rw [lt_div_iff₀ (by linarith [hρ.1])]; linarith
        obtain ⟨z, hz1, hz2, hz, hy⟩ := (left_eq_right_iff H₁ H₂ (mem_piece H₁ H₂ hx)
          (second_mem_source e₂ h1 ⟨by linarith, h2.2⟩)).1 h.symm
        have hzn : 1 / 2 ≤ ‖z‖ := not_lt.1 fun hlt => hx (hz ▸ ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)
        refine (e₂ _ h1 _ h2).2 ht (hy ▸ ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩)
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
        linarith
      · rw [stripMap_eq_neck ⟨hB, by linarith⟩] at h
        exact hx ((left H₁ H₂).injOn (neckAt_mem H₁ H₂ hρ) (mem_piece H₁ H₂ hx) h ▸
          ⟨_, mem_ball_zero_iff.2 ((norm_neckAt (by linarith)).trans_lt hA), rfl⟩)
    · rw [stripMap_eq_left e₁ hs ⟨by linarith, hρ.2⟩] at h
      rw [← hR₁, ← (left H₁ H₂).injOn (first_mem_source e₁ hs hρ) (mem_piece H₁ H₂ hx) h]
      exact ⟨_, ⟨hs, by linarith, hρ.2⟩, rfl⟩
  · rw [← hR₁]
    rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have ht2 : 1 / 2 ≤ t := not_lt.1 fun hlt => hx (by
      rw [(e₁ s hs t ht).1 (by linarith)]
      exact ⟨_, mem_ball_zero_iff.2 ((norm_neckAt ht.1.le).trans_lt hlt), rfl⟩)
    exact ⟨(s, t), ⟨hs, by linarith, ht.2⟩, stripMap_eq_left e₁ hs ⟨by linarith, ht.2⟩⟩
  · rintro ⟨⟨s, ρ⟩, ⟨hs, hρ⟩, h⟩
    rcases le_or_gt ρ (1 / 8) with hA | hA
    · rw [stripMap_eq_right e₂ hs ⟨hρ.1, by linarith⟩] at h
      obtain ⟨h1, h2⟩ := second_param hs hρ
      have ht : 1 / 16 < 1 / (16 * ρ) := by rw [lt_div_iff₀ (by linarith [hρ.1])]; linarith
      rw [← hR₂, ← (right H₁ H₂).injOn (second_mem_source e₂ h1 ⟨ht, h2.2⟩)
        (mem_piece' H₁ H₂ hy) h]
      exact ⟨_, ⟨h1, h2⟩, rfl⟩
    exfalso
    rcases le_or_gt ρ (3 / 4) with hB | hB
    · rw [stripMap_eq_neck ⟨by linarith, hB⟩] at h
      obtain ⟨z, hz1, hz2, hz, rfl⟩ := (left_eq_right_iff H₁ H₂ (neckAt_mem H₁ H₂ hρ)
        (mem_piece' H₁ H₂ hy)).1 h
      have hn : ‖z‖ = ρ := by
        rw [← H₁.endChart.symm.injOn (mem_endChart_target H₁
          ((norm_neckAt (by linarith)).trans_lt hρ.2)) (mem_endChart_target H₁ hz2) hz,
          norm_neckAt (by linarith)]
      refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn, div_lt_iff₀ (by linarith)]
      linarith
    · rw [stripMap_eq_left e₁ hs ⟨by linarith, hρ.2⟩] at h
      obtain ⟨z, hz1, hz2, hz, rfl⟩ := (left_eq_right_iff H₁ H₂ (first_mem_source e₁ hs hρ)
        (mem_piece' H₁ H₂ hy)).1 h
      have hzn : 3 / 4 < ‖z‖ := not_le.1 fun hle =>
        (e₁ s hs ρ ⟨by linarith, hρ.2⟩).2 hB (hz ▸ ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩)
      refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
      linarith
  · rw [← hR₂]
    rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have ht2 : 1 / 2 ≤ t := not_lt.1 fun hlt => hy (by
      rw [(e₂ s hs t ht).1 (by linarith)]
      exact ⟨_, mem_ball_zero_iff.2 ((norm_neckAt ht.1.le).trans_lt hlt), rfl⟩)
    have hρ : 1 / (16 * t) ∈ Ioc (1 / 16 : ℝ) (3 / 16) := by
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith [ht.2]
      · rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨(1 - s, 1 / (16 * t)), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hρ.1,
      by linarith [hρ.2]⟩, ?_⟩
    rw [stripMap_eq_right e₂ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hρ, sub_sub_cancel]
    congr 3
    field_simp

include e₁ e₂ in
/-- The glued rectangle is off both families. -/
theorem stripMap_notMem (hq : q'.val = q.val + 1) (hR₁ : h₁ '' (Ioo 0 1 ×ˢ Ioo 0 1) = R₁)
    (hR₂ : h₂ '' (Ioo 0 1 ×ˢ Ioo 0 1) = R₂) (o₁ : R₁ ⊆ (H₁.alphaSet ∪ H₁.betaSet)ᶜ)
    (o₂ : R₂ ⊆ (H₂.alphaSet ∪ H₂.betaSet)ᶜ) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 16 : ℝ) 1) :
    stripMap H₁ H₂ q q' h₁ h₂ p ∉
      circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) := by
  obtain ⟨s, ρ⟩ := p
  obtain ⟨hs, hρ⟩ := hp
  rcases le_or_gt (1 / 2 : ℝ) ρ with hA | hA
  · rw [stripMap_eq_left e₁ hs ⟨by linarith, hρ.2⟩]
    have hd : h₁ (s, ρ) ∉ H₁.endChart.symm '' ball 0 (1 / 2) :=
      notMem_of_polar H₁ (e₁ s hs ρ ⟨by linarith, hρ.2⟩).1 (e₁ s hs ρ ⟨by linarith, hρ.2⟩).2
        ⟨hA, hρ.2⟩
    have ho := o₁ (hR₁ ▸ ⟨(s, ρ), ⟨hs, by linarith, hρ.2⟩, rfl⟩ : h₁ (s, ρ) ∈ R₁)
    exact fun h => ho (h.imp (left_mem_lower_iff H₁ H₂ hd).1
      (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hd)).1)
  rcases le_or_gt ρ (1 / 8 : ℝ) with hB | hB
  · rw [stripMap_eq_right e₂ hs ⟨hρ.1, by linarith⟩]
    obtain ⟨h1, h2⟩ := second_param hs hρ
    have ht : 1 / 2 ≤ 1 / (16 * ρ) := by rw [le_div_iff₀ (by linarith [hρ.1])]; linarith
    have hd : h₂ (1 - s, 1 / (16 * ρ)) ∉ H₂.endChart.symm '' ball 0 (1 / 2) :=
      notMem_of_polar H₂ (e₂ _ h1 _ h2).1 (e₂ _ h1 _ h2).2 ⟨ht, h2.2⟩
    have ho := o₂ (hR₂ ▸ ⟨_, ⟨h1, h2⟩, rfl⟩ : h₂ (1 - s, 1 / (16 * ρ)) ∈ R₂)
    exact fun h => ho (h.imp (right_mem_lower_iff H₁ H₂ hd).1
      (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hd)).1)
  rw [stripMap_eq_neck ⟨by linarith, by linarith⟩]
  rintro (h | h)
  · exact neckAt_notMem_lower H₁ H₂ ⟨hB, hA.le⟩
      (Ioo_subset_Ioc_self (stripAngle_mem H₁ H₂ q q' ⟨hs.1.le, hs.2.le⟩ ρ))
      (convex_comb_ne (neckAngle_strictAnti H₁ H₂ ρ) hq hs) h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 ((left_mem_upper_iff H₁ H₂ (neckAt_mem H₁ H₂ hρ)).1 h)
    exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj (H₁.endChart.map_target
      (mem_endChart_target H₁ ((norm_neckAt (by linarith)).trans_lt hρ.2)))

end BorderedFloer.Gluing
