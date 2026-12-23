/-
The bend of a band of a gluing pattern into a rectilinear handle under two legs.
-/
import Canon.Other.Proofs.FactorizationHomology.GluingPatternSurface

/-!
# Bands bent under two legs

The band `(0, 1) × (-2, 2)` of a handle is mapped onto the part of the plane under two places `p`
and `q`: two legs over the quarters `p + 1/4 < x < p + 3/4` and `q + 1/4 < x < q + 3/4` and the bar
between the heights `-2` and `-1` which joins them.  Its ends go onto the legs by the maps that
glue them to the disc.

## Main definitions

* `FactorizationHomology.Bridge.discPlane`: the disc with legs drawn in the strip with legs.
* `FactorizationHomology.Bridge.bandPlane`: the band drawn under two places.

## Main results

* `FactorizationHomology.Bridge.injOn_bandPlane`, `exists_bandPlane_eq`: the band is drawn
  bijectively.
-/

open Set Complex

noncomputable section

namespace FactorizationHomology.Bridge

/-- The disc with legs over `(2 k, 2 k + 1)` drawn in the strip with legs over
`(k + 1/4, k + 3/4)`. -/
def discPlane (z : ℂ) : ℂ :=
  ⟨(z.re + 1 / 2) / 2, z.im / (1 + max 0 z.im)⟩

theorem continuous_discPlane : Continuous discPlane := by
  have h : ∀ z : ℂ, (1 + max 0 z.im : ℝ) ≠ 0 := fun z =>
    (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)).ne'
  have e : discPlane = fun z : ℂ =>
      (((z.re + 1 / 2) / 2 : ℝ) : ℂ) + ((z.im / (1 + max 0 z.im) : ℝ) : ℂ) * I :=
    funext fun z => Complex.ext (by simp [discPlane, -Complex.ofReal_div])
      (by simp [discPlane, -Complex.ofReal_div])
  rw [e]
  fun_prop (disch := exact h)

theorem discPlane_of_im_nonpos {z : ℂ} (h : z.im ≤ 0) :
    discPlane z = ⟨(z.re + 1 / 2) / 2, z.im⟩ := by
  simp [discPlane, max_eq_left h]

/-- The drawing of the disc with legs keeps the sign of the height and stays below height `1`. -/
theorem discPlane_im_lt_one (z : ℂ) : (discPlane z).im < 1 := by
  rw [discPlane, div_lt_one (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))]
  linarith [le_max_right 0 z.im]

theorem injective_discPlane : Function.Injective discPlane := by
  intro z w h
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 h
  simp only [discPlane] at hre him
  refine Complex.ext (by linarith) ?_
  rw [div_eq_div_iff (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)).ne'
    (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)).ne'] at him
  rcases le_total 0 z.im with a | a <;> rcases le_total 0 w.im with b | b <;>
    simp only [max_eq_right, max_eq_left, a, b] at him <;> nlinarith

/-- How far along the bar a height of the band is drawn. -/
def barTime (v : ℝ) : ℝ :=
  max 0 (min 1 (v + 1 / 2))

/-- How deep under the legs a height of the band is drawn. -/
def barDepth (v : ℝ) : ℝ :=
  max 0 (min 1 (2 * (1 - |v|)))

/-- The band drawn under the places `p` and `q`. -/
def bandPlane (p q : ℝ) (w : ℂ) : ℂ :=
  ⟨(1 - barTime w.im) * (p + 3 / 4 - w.re / 2) + barTime w.im * (q + 1 / 4 + w.re / 2),
    -1 - w.re * barDepth w.im + max 0 (|w.im| - 1)⟩

theorem continuous_bandPlane (p q : ℝ) : Continuous (bandPlane p q) := by
  have e : bandPlane p q = fun w : ℂ =>
      (((1 - barTime w.im) * (p + 3 / 4 - w.re / 2) +
        barTime w.im * (q + 1 / 4 + w.re / 2) : ℝ) : ℂ) +
      ((-1 - w.re * barDepth w.im + max 0 (|w.im| - 1) : ℝ) : ℂ) * I :=
    funext fun w => Complex.ext (by simp [bandPlane]) (by simp [bandPlane])
  rw [e]
  unfold barTime barDepth
  fun_prop

theorem bandPlane_of_le_neg_one (p q : ℝ) {w : ℂ} (h : w.im ≤ -1) :
    bandPlane p q w = ⟨p + 3 / 4 - w.re / 2, -w.im - 2⟩ := by
  have ht : barTime w.im = 0 := max_eq_left (min_le_of_right_le (by linarith))
  have hm : barDepth w.im = 0 :=
    max_eq_left (min_le_of_right_le (by rw [abs_of_nonpos (by linarith)]; linarith))
  rw [bandPlane, ht, hm, abs_of_nonpos (show w.im ≤ 0 by linarith),
    max_eq_right (show (0 : ℝ) ≤ -w.im - 1 by linarith)]
  exact Complex.ext (by simp) (by simp; ring)

theorem bandPlane_of_one_le (p q : ℝ) {w : ℂ} (h : 1 ≤ w.im) :
    bandPlane p q w = ⟨q + 1 / 4 + w.re / 2, w.im - 2⟩ := by
  have ht : barTime w.im = 1 := by
    rw [barTime, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hm : barDepth w.im = 0 :=
    max_eq_left (min_le_of_right_le (by rw [abs_of_nonneg (by linarith)]; linarith))
  rw [bandPlane, ht, hm, abs_of_nonneg (show 0 ≤ w.im by linarith),
    max_eq_right (show (0 : ℝ) ≤ w.im - 1 by linarith)]
  exact Complex.ext (by simp) (by simp; ring)

theorem bandPlane_of_le_neg_half (p q : ℝ) {w : ℂ} (h₁ : -1 ≤ w.im) (h₂ : w.im ≤ -(1 / 2)) :
    bandPlane p q w = ⟨p + 3 / 4 - w.re / 2, -1 - w.re * (2 * (1 + w.im))⟩ := by
  have ht : barTime w.im = 0 := max_eq_left (min_le_of_right_le (by linarith))
  have hm : barDepth w.im = 2 * (1 + w.im) := by
    rw [barDepth, abs_of_nonpos (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith), sub_neg_eq_add]
  rw [bandPlane, ht, hm, abs_of_nonpos (show w.im ≤ 0 by linarith),
    max_eq_left (show -w.im - 1 ≤ 0 by linarith)]
  exact Complex.ext (by simp) (by simp)

theorem bandPlane_of_abs_le_half (p q : ℝ) {w : ℂ} (h : |w.im| ≤ 1 / 2) :
    bandPlane p q w = ⟨p + 3 / 4 - w.re / 2 + (w.im + 1 / 2) * (q - p - 1 / 2 + w.re),
      -1 - w.re⟩ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have ht : barTime w.im = w.im + 1 / 2 := by
    rw [barTime, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hm : barDepth w.im = 1 := by
    rw [barDepth, min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [bandPlane, ht, hm, max_eq_left (show |w.im| - 1 ≤ 0 by linarith)]
  exact Complex.ext (by simp; ring) (by simp)

theorem bandPlane_of_half_le (p q : ℝ) {w : ℂ} (h₁ : 1 / 2 ≤ w.im) (h₂ : w.im ≤ 1) :
    bandPlane p q w = ⟨q + 1 / 4 + w.re / 2, -1 - w.re * (2 * (1 - w.im))⟩ := by
  have ht : barTime w.im = 1 := by
    rw [barTime, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hm : barDepth w.im = 2 * (1 - w.im) := by
    rw [barDepth, abs_of_nonneg (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
  rw [bandPlane, ht, hm, abs_of_nonneg (show 0 ≤ w.im by linarith),
    max_eq_left (show w.im - 1 ≤ 0 by linarith)]
  exact Complex.ext (by simp) (by simp)

/-- The band is drawn below the disc. -/
theorem bandPlane_im_neg (p q : ℝ) {w : ℂ} (hw : w ∈ Canon.handleBand) :
    (bandPlane p q w).im < 0 := by
  obtain ⟨⟨h₁, -⟩, h₃, h₄⟩ := hw
  have hu : 0 ≤ w.re * barDepth w.im := mul_nonneg h₁.le (le_max_left _ _)
  have : max 0 (|w.im| - 1) < 1 := max_lt one_pos (by linarith [abs_lt.2 ⟨h₃, h₄⟩])
  simp only [bandPlane]
  linarith

/-- The band is drawn in the legs and the bar under its places. -/
theorem bandPlane_mem {p q : ℝ} (hpq : p + 1 ≤ q) {w : ℂ} (hw : w ∈ Canon.handleBand) :
    -2 < (bandPlane p q w).im ∧
      (((bandPlane p q w).re ∈ Ioo (p + 1 / 4) (p + 3 / 4) ∨
          (bandPlane p q w).re ∈ Ioo (q + 1 / 4) (q + 3 / 4)) ∨
        (bandPlane p q w).im < -1 ∧ (bandPlane p q w).re ∈ Ioo (p + 1 / 4) (q + 3 / 4)) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hw
  rcases le_or_gt w.im (-1) with a | a
  · rw [bandPlane_of_le_neg_one p q a]
    exact ⟨by linarith, Or.inl (Or.inl ⟨by linarith, by linarith⟩)⟩
  rcases le_or_gt 1 w.im with b | b
  · rw [bandPlane_of_one_le p q b]
    exact ⟨by linarith, Or.inl (Or.inr ⟨by linarith, by linarith⟩)⟩
  rcases le_or_gt w.im (-(1 / 2)) with c | c
  · rw [bandPlane_of_le_neg_half p q a.le c]
    exact ⟨by nlinarith, Or.inl (Or.inl ⟨by linarith, by linarith⟩)⟩
  rcases le_or_gt (1 / 2) w.im with d | d
  · rw [bandPlane_of_half_le p q d b.le]
    exact ⟨by nlinarith, Or.inl (Or.inr ⟨by linarith, by linarith⟩)⟩
  rw [bandPlane_of_abs_le_half p q (abs_le.2 ⟨c.le, d.le⟩)]
  exact ⟨by linarith, Or.inr ⟨by linarith, by nlinarith, by nlinarith⟩⟩

/-- The three parts of the drawing of the band. -/
theorem bandPlane_cases (p q : ℝ) (w : ℂ) :
    (w.im ≤ -(1 / 2) ∧ (bandPlane p q w).re = p + 3 / 4 - w.re / 2 ∧
        (w.im ≤ -1 ∧ (bandPlane p q w).im = -w.im - 2 ∨
          -1 < w.im ∧ (bandPlane p q w).im = -1 - w.re * (2 * (1 + w.im)))) ∨
      (1 / 2 ≤ w.im ∧ (bandPlane p q w).re = q + 1 / 4 + w.re / 2 ∧
        (1 ≤ w.im ∧ (bandPlane p q w).im = w.im - 2 ∨
          w.im < 1 ∧ (bandPlane p q w).im = -1 - w.re * (2 * (1 - w.im)))) ∨
      (-(1 / 2) < w.im ∧ w.im < 1 / 2 ∧ (bandPlane p q w).im = -1 - w.re ∧
        (bandPlane p q w).re =
          p + 3 / 4 - w.re / 2 + (w.im + 1 / 2) * (q - p - 1 / 2 + w.re)) := by
  rcases le_or_gt w.im (-(1 / 2)) with a | a
  · refine Or.inl ?_
    rcases le_or_gt w.im (-1) with b | b
    · rw [bandPlane_of_le_neg_one p q b]
      exact ⟨a, rfl, Or.inl ⟨b, rfl⟩⟩
    · rw [bandPlane_of_le_neg_half p q b.le a]
      exact ⟨a, rfl, Or.inr ⟨b, rfl⟩⟩
  rcases le_or_gt (1 / 2) w.im with c | c
  · refine Or.inr (Or.inl ?_)
    rcases le_or_gt 1 w.im with b | b
    · rw [bandPlane_of_one_le p q b]
      exact ⟨c, rfl, Or.inl ⟨b, rfl⟩⟩
    · rw [bandPlane_of_half_le p q c b.le]
      exact ⟨c, rfl, Or.inr ⟨b, rfl⟩⟩
  rw [bandPlane_of_abs_le_half p q (abs_le.2 ⟨a.le, c.le⟩)]
  exact Or.inr (Or.inr ⟨a, c, rfl, rfl⟩)

/-- The band is drawn injectively. -/
theorem injOn_bandPlane {p q : ℝ} (hpq : p + 1 ≤ q) : InjOn (bandPlane p q) Canon.handleBand := by
  intro w hw w' hw' h
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 h
  obtain ⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩ := id hw
  obtain ⟨⟨hu₁', hu₂'⟩, hv₁', hv₂'⟩ := id hw'
  have hslope : ∀ {x u : ℝ}, 0 < x → 0 < u → 0 < x * (q - p - 1 / 2 + u) := fun hx hu =>
    mul_pos hx (by linarith)
  obtain ⟨a, ea, fa⟩ | ⟨a, ea, fa⟩ | ⟨a₁, a₂, fa, ea⟩ := bandPlane_cases p q w <;>
    obtain ⟨b, eb, fb⟩ | ⟨b, eb, fb⟩ | ⟨b₁, b₂, fb, eb⟩ := bandPlane_cases p q w'
  · have hu : w.re = w'.re := by linarith
    refine Complex.ext hu ?_
    rcases fa with ⟨fa₁, fa⟩ | ⟨fa₁, fa⟩ <;> rcases fb with ⟨fb₁, fb⟩ | ⟨fb₁, fb⟩
    · linarith
    · linarith [mul_pos hu₁' (show 0 < 2 * (1 + w'.im) by linarith)]
    · linarith [mul_pos hu₁ (show 0 < 2 * (1 + w.im) by linarith)]
    · rw [hu] at fa
      linarith [mul_left_cancel₀ hu₁'.ne'
        (show w'.re * (2 * (1 + w.im)) = w'.re * (2 * (1 + w'.im)) by linarith)]
  · linarith
  · have := hslope (show 0 < w'.im + 1 / 2 by linarith) hu₁'
    rcases fa with ⟨fa₁, fa⟩ | ⟨fa₁, fa⟩
    · linarith
    · linarith [mul_le_of_le_one_right hu₁.le (show 2 * (1 + w.im) ≤ 1 by linarith)]
  · linarith
  · have hu : w.re = w'.re := by linarith
    refine Complex.ext hu ?_
    rcases fa with ⟨fa₁, fa⟩ | ⟨fa₁, fa⟩ <;> rcases fb with ⟨fb₁, fb⟩ | ⟨fb₁, fb⟩
    · linarith
    · linarith [mul_pos hu₁' (show 0 < 2 * (1 - w'.im) by linarith)]
    · linarith [mul_pos hu₁ (show 0 < 2 * (1 - w.im) by linarith)]
    · rw [hu] at fa
      linarith [mul_left_cancel₀ hu₁'.ne'
        (show w'.re * (2 * (1 - w.im)) = w'.re * (2 * (1 - w'.im)) by linarith)]
  · have := hslope (show 0 < 1 / 2 - w'.im by linarith) hu₁'
    rcases fa with ⟨fa₁, fa⟩ | ⟨fa₁, fa⟩
    · linarith
    · linarith [mul_le_of_le_one_right hu₁.le (show 2 * (1 - w.im) ≤ 1 by linarith)]
  · have := hslope (show 0 < w.im + 1 / 2 by linarith) hu₁
    rcases fb with ⟨fb₁, fb⟩ | ⟨fb₁, fb⟩
    · linarith
    · linarith [mul_le_of_le_one_right hu₁'.le (show 2 * (1 + w'.im) ≤ 1 by linarith)]
  · have := hslope (show 0 < 1 / 2 - w.im by linarith) hu₁
    rcases fb with ⟨fb₁, fb⟩ | ⟨fb₁, fb⟩
    · linarith
    · linarith [mul_le_of_le_one_right hu₁'.le (show 2 * (1 - w'.im) ≤ 1 by linarith)]
  · have hu : w.re = w'.re := by linarith
    refine Complex.ext hu ?_
    rw [hu] at ea
    linarith [mul_right_cancel₀ (show q - p - 1 / 2 + w'.re ≠ 0 by linarith)
      (show (w.im + 1 / 2) * (q - p - 1 / 2 + w'.re) =
        (w'.im + 1 / 2) * (q - p - 1 / 2 + w'.re) by linarith)]

/-- Each point of the legs at height `-1` and of the bar is drawn from the middle of the band. -/
theorem exists_bandPlane_eq {p q : ℝ} (hpq : p + 1 ≤ q) {z : ℂ}
    (hz : z.im = -1 ∧ (z.re ∈ Ioo (p + 1 / 4) (p + 3 / 4) ∨ z.re ∈ Ioo (q + 1 / 4) (q + 3 / 4)) ∨
      z.im ∈ Ioo (-2 : ℝ) (-1) ∧ z.re ∈ Ioo (p + 1 / 4) (q + 3 / 4)) :
    ∃ w ∈ Canon.handleBand, |w.im| ≤ 1 ∧ bandPlane p q w = z := by
  rcases hz with ⟨hy, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ | ⟨⟨hy₁, hy₂⟩, h₁, h₂⟩
  · refine ⟨⟨2 * (p + 3 / 4 - z.re), -1⟩, ⟨⟨by simp; linarith, by simp; linarith⟩, by norm_num,
      by norm_num⟩, by simp, ?_⟩
    rw [bandPlane_of_le_neg_one p q le_rfl]
    exact Complex.ext (by simp) (by simp [hy]; norm_num)
  · refine ⟨⟨2 * (z.re - q - 1 / 4), 1⟩, ⟨⟨by simp; linarith, by simp; linarith⟩, by norm_num,
      by norm_num⟩, by simp, ?_⟩
    rw [bandPlane_of_one_le p q le_rfl]
    exact Complex.ext (by simp) (by simp [hy]; norm_num)
  set u₀ : ℝ := -1 - z.im with hu₀
  rcases lt_or_ge z.re (p + 3 / 4 - u₀ / 2) with a | a
  · set u : ℝ := 2 * (p + 3 / 4 - z.re) with hu
    have hm₁ : 0 < u₀ / u := div_pos (by linarith) (by linarith)
    have hm₂ : u₀ / u < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨⟨u, -1 + u₀ / u / 2⟩, ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith,
      by simp; linarith⟩, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [bandPlane_of_le_neg_half p q (by simp; linarith) (by simp; linarith)]
    refine Complex.ext (by simp [hu]) ?_
    simp only [show 2 * (1 + (-1 + u₀ / u / 2)) = u₀ / u by ring,
      mul_div_cancel₀ u₀ (show u ≠ 0 by linarith)]
    linarith
  rcases lt_or_ge (q + 1 / 4 + u₀ / 2) z.re with b | b
  · set u : ℝ := 2 * (z.re - q - 1 / 4) with hu
    have hm₁ : 0 < u₀ / u := div_pos (by linarith) (by linarith)
    have hm₂ : u₀ / u < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨⟨u, 1 - u₀ / u / 2⟩, ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith,
      by simp; linarith⟩, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [bandPlane_of_half_le p q (by simp; linarith) (by simp; linarith)]
    refine Complex.ext (by simp [hu]) ?_
    simp only [show 2 * (1 - (1 - u₀ / u / 2)) = u₀ / u by ring,
      mul_div_cancel₀ u₀ (show u ≠ 0 by linarith)]
    linarith
  set s : ℝ := q - p - 1 / 2 + u₀ with hs
  set t : ℝ := (z.re - (p + 3 / 4 - u₀ / 2)) / s with ht
  have hs₀ : 0 < s := by linarith
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) hs₀.le
  have ht₁ : t ≤ 1 := (div_le_one hs₀).2 (by linarith)
  refine ⟨⟨u₀, t - 1 / 2⟩, ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith,
    by simp; linarith⟩, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
  rw [bandPlane_of_abs_le_half p q (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)]
  refine Complex.ext ?_ (by simp [hu₀])
  simp only [sub_add_cancel, ← hs, ht, div_mul_cancel₀ _ hs₀.ne']
  ring

end FactorizationHomology.Bridge
