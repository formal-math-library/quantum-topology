import Canon.Lemmas.DefectTQFT.Gray.LevelStraightening
import Canon.Lemmas.DefectTQFT.Gray.PLPush
import Mathlib.Order.Monotone.Union

/-!
# The height function of a zigzag

A valley beside a straight strip, then a layer of straight strips of height `w`, then a straight
strip beside an arch, stacked, are pictures pulled back along a height function on the rectangle
`[0, 3] × [0, 2 + w]` whose level curves have the shape of an S.  Tilting the three legs slightly
makes this height strictly increasing upwards, so away from arbitrarily thin margins of its values
it differs from the height of slanted straight lines by a piecewise affine homeomorphism supported
in the rectangle.  For `w = 0` this is the picture of a zigzag; a positive `w` leaves room for a
hole in the middle leg.

## Main definitions and results

* `DefectTQFT.zigzagHeight w y z`: the height.
* `DefectTQFT.exists_zigzag_straighten`: its straightening, a move along the middle coordinate
  after one along the last.
* `DefectTQFT.tilt_lt_of_left`, `tilt_lt_of_middle`, `tilt_lt_of_right`: along a level of the
  height the tilted coordinate runs against the last on the outer legs and with it on the middle
  one.
* `DefectTQFT.straighten_middle`: on a window in the middle leg every straightening is affine and
  turns the levels by half a turn.
-/

open Set Function

namespace DefectTQFT

/-- The level of the last coordinate with the middle layer of height `w` collapsed. -/
noncomputable def zigzagLevel (w z : ℝ) : ℝ := z - max 0 (min w (z - 1))

/-- The height on `[0, 3] × [0, 2 + w]`: a valley over `[0, 2]` beside a straight strip, three
straight strips, and a straight strip beside an arch over `[1, 3]`. -/
noncomputable def zigzagHeight (w y z : ℝ) : ℝ :=
  max (min y (zigzagLevel w z - |y - 1|)) (y - 2 + max 0 (zigzagLevel w z - 1))

/-- The amount by which the left and the middle leg are tilted. -/
noncomputable def leftTilt (δ w z : ℝ) : ℝ := max 0 (δ / 16 * min z (1 - z / (2 + w)))

/-- The amount by which the right leg is tilted. -/
noncomputable def rightTilt (δ w z : ℝ) : ℝ := max 0 (δ / 16 * min (z / (2 + w)) (2 + w - z))

/-- The middle coordinate after tilting the three legs. -/
noncomputable def tiltMap (δ w c z : ℝ) : ℝ :=
  push (rightTilt δ w z) 2 3 2 (1 / 2)
    (push (leftTilt δ w z) 1 2 2 (1 / 2) (pull (leftTilt δ w z) 0 1 2 (1 / 2) c))

/-- Outside the open interval a pull moves nothing. -/
theorem pull_eq_self {g l r μ ν : ℝ} (hμ : 1 ≤ μ) (hν : ν ≤ 1) (hν₀ : 0 < ν) {w : ℝ}
    (hw : w ≤ l ∨ r ≤ w) : pull g l r μ ν w = w := by
  rw [← push_eq_self (g := g) hμ hν hw, pull_push (by linarith) hν₀, push_eq_self hμ hν hw]

/-- Well inside the interval a pull translates. -/
theorem pull_eq_sub {g l r μ ν : ℝ} (hg : 0 ≤ g) {w : ℝ} (h₁ : l + μ⁻¹ * (w - l) ≤ w - g)
    (h₂ : r - ν⁻¹ * (r - w) ≤ w - g) : pull g l r μ ν w = w - g := by
  rw [pull, max_eq_left (max_le h₁ h₂), min_eq_right (by linarith)]

theorem monotone_push {g l r μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    Monotone (push g l r μ ν) := fun a b h => by
  unfold push
  gcongr

theorem strictMono_push {g l r μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    StrictMono (push g l r μ ν) :=
  (monotone_push hμ hν).strictMono_of_injective
    (LeftInverse.injective (g := pull g l r μ ν) (pull_push hμ hν))

theorem strictMono_pull {g l r μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    StrictMono (pull g l r μ ν) := fun a b h => by
  by_contra hn
  have h' := monotone_push (g := g) (l := l) (r := r) hμ hν (not_lt.1 hn)
  rw [push_pull hμ hν, push_pull hμ hν] at h'
  exact h.not_ge h'

/-- A push is one Lipschitz in the amount pushed. -/
theorem abs_push_sub_push_le (g g' l r μ ν v : ℝ) :
    |push g l r μ ν v - push g' l r μ ν v| ≤ |g - g'| := by
  unfold push
  grind

/-- A pull is one Lipschitz in the amount pulled. -/
theorem abs_pull_sub_pull_le (g g' l r μ ν v : ℝ) :
    |pull g l r μ ν v - pull g' l r μ ν v| ≤ |g - g'| := by
  unfold pull
  grind

theorem strictMono_tiltMap (δ w z : ℝ) : StrictMono fun c => tiltMap δ w c z :=
  (strictMono_push two_pos (by norm_num)).comp
    ((strictMono_push two_pos (by norm_num)).comp (strictMono_pull two_pos (by norm_num)))

theorem surjective_tiltMap (δ w z : ℝ) : Surjective fun c => tiltMap δ w c z := fun y =>
  ⟨push (leftTilt δ w z) 0 1 2 (1 / 2) (pull (leftTilt δ w z) 1 2 2 (1 / 2)
    (pull (rightTilt δ w z) 2 3 2 (1 / 2) y)), by simp [tiltMap, push_pull, pull_push]⟩

/-- Up to the first cut only the pull moves. -/
theorem tiltMap_of_le_one (δ w : ℝ) {c : ℝ} (z : ℝ) (hc : c ≤ 1) :
    tiltMap δ w c z = pull (leftTilt δ w z) 0 1 2 (1 / 2) c := by
  have h : pull (leftTilt δ w z) 0 1 2 (1 / 2) c ≤ 1 :=
    ((strictMono_pull two_pos (by norm_num)).monotone hc).trans
      (pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr le_rfl)).le
  rw [tiltMap, push_eq_self (l := 1) (r := 2) one_le_two (by norm_num) (Or.inl h),
    push_eq_self one_le_two (by norm_num) (Or.inl (h.trans one_le_two))]

/-- Between the cuts only the first push moves. -/
theorem tiltMap_of_mem_Icc (δ w : ℝ) {c : ℝ} (z : ℝ) (hc : c ∈ Icc (1 : ℝ) 2) :
    tiltMap δ w c z = push (leftTilt δ w z) 1 2 2 (1 / 2) c := by
  have h : push (leftTilt δ w z) 1 2 2 (1 / 2) c ≤ 2 :=
    ((strictMono_push two_pos (by norm_num)).monotone hc.2).trans
      (push_eq_self one_le_two (by norm_num) (Or.inr le_rfl)).le
  rw [tiltMap, pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr hc.1),
    push_eq_self (l := 2) (r := 3) one_le_two (by norm_num) (Or.inl h)]

/-- From the second cut on only the last push moves. -/
theorem tiltMap_of_two_le (δ w : ℝ) {c : ℝ} (z : ℝ) (hc : 2 ≤ c) :
    tiltMap δ w c z = push (rightTilt δ w z) 2 3 2 (1 / 2) c := by
  rw [tiltMap, pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr (one_le_two.trans hc)),
    push_eq_self (l := 1) (r := 2) one_le_two (by norm_num) (Or.inr hc)]

/-- Outside the three legs nothing is tilted. -/
theorem tiltMap_of_outside (δ w : ℝ) {c : ℝ} (z : ℝ) (hc : c ≤ 0 ∨ 3 ≤ c) :
    tiltMap δ w c z = c := by
  rcases hc with h | h
  · rw [tiltMap_of_le_one δ w z (h.trans zero_le_one)]
    exact pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inl h)
  · rw [tiltMap_of_two_le δ w z (by linarith)]
    exact push_eq_self one_le_two (by norm_num) (Or.inr h)

section Tilt

variable {δ w : ℝ} (hδ : 0 ≤ δ) (hw : 0 ≤ w)
include hδ hw

theorem leftTilt_mem (z : ℝ) : leftTilt δ w z ∈ Icc 0 (δ / 16) := by
  refine ⟨le_max_left _ _, max_le (by linarith) (mul_le_of_le_one_right (by linarith) ?_)⟩
  rcases le_total z 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (sub_le_self _ (div_nonneg (by linarith) (by linarith)))

theorem rightTilt_mem (z : ℝ) : rightTilt δ w z ∈ Icc 0 (δ / 16) := by
  refine ⟨le_max_left _ _, max_le (by linarith) (mul_le_of_le_one_right (by linarith) ?_)⟩
  rcases le_total z (2 + w) with h | h
  · exact (min_le_left _ _).trans ((div_le_one (by linarith)).2 h)
  · exact (min_le_right _ _).trans (by linarith)

/-- The tilt changes slowly. -/
theorem abs_tiltMap_sub_le (c : ℝ) (z z' : ℝ) :
    |tiltMap δ w c z - tiltMap δ w c z'| ≤ δ / 16 * |z - z'| := by
  have hq : ∀ a b : ℝ, |a / (2 + w) - b / (2 + w)| ≤ |a - b| := fun a b => by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 + w)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hl : |leftTilt δ w z - leftTilt δ w z'| ≤ δ / 16 * |z - z'| := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ δ / 16)]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_))
      (by linarith)
    have := hq z z'
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hr : |rightTilt δ w z - rightTilt δ w z'| ≤ δ / 16 * |z - z'| := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ δ / 16)]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (hq z z') ?_)) (by linarith)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  rcases le_total c 1 with h | h
  · simp only [tiltMap_of_le_one δ w _ h]
    exact (abs_pull_sub_pull_le _ _ _ _ _ _ _).trans hl
  rcases le_total c 2 with h' | h'
  · simp only [tiltMap_of_mem_Icc δ w _ ⟨h, h'⟩]
    exact (abs_push_sub_push_le _ _ _ _ _ _ _).trans hl
  · simp only [tiltMap_of_two_le δ w _ h']
    exact (abs_push_sub_push_le _ _ _ _ _ _ _).trans hr

/-- At the bottom and the top nothing is tilted. -/
theorem tiltMap_of_end (c : ℝ) {z : ℝ} (hz : z ≤ 0 ∨ 2 + w ≤ z) : tiltMap δ w c z = c := by
  have h₁ : leftTilt δ w z = 0 := by
    refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_)
    rcases hz with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (sub_nonpos.2 ((one_le_div (by linarith)).2 h))
  have h₂ : rightTilt δ w z = 0 := by
    refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_)
    rcases hz with h | h
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg h (by linarith))
    · exact (min_le_right _ _).trans (by linarith)
  have h₃ : pull 0 0 1 2 (1 / 2) c = c := by
    conv_lhs => rw [← push_zero (l := 0) (r := 1) (μ := 2) (ν := 1 / 2) c]
    exact pull_push two_pos (by norm_num) c
  simp only [tiltMap, h₁, h₂, h₃, push_zero]

/-- In the middle of the left leg the tilt is a translation. -/
theorem tiltMap_left {c : ℝ} (z : ℝ) (h₁ : δ / 4 ≤ c) (h₂ : c ≤ 1 - δ / 4) :
    tiltMap δ w c z = c - leftTilt δ w z := by
  obtain ⟨h, h'⟩ := leftTilt_mem hδ hw z
  rw [tiltMap_of_le_one δ w z (by linarith), pull_eq_sub h (by norm_num; linarith)
    (by norm_num; linarith)]

/-- In the middle of the middle leg the tilt is a translation. -/
theorem tiltMap_middle {c : ℝ} (z : ℝ) (h₁ : 1 + δ / 4 ≤ c) (h₂ : c ≤ 2 - δ / 4) :
    tiltMap δ w c z = c + leftTilt δ w z := by
  obtain ⟨h, h'⟩ := leftTilt_mem hδ hw z
  rw [tiltMap_of_mem_Icc δ w z ⟨by linarith, by linarith⟩,
    push_eq_add h (by linarith) (by linarith)]

/-- In the middle of the right leg the tilt is a translation. -/
theorem tiltMap_right {c : ℝ} (z : ℝ) (h₁ : 2 + δ / 4 ≤ c) (h₂ : c ≤ 3 - δ / 4) :
    tiltMap δ w c z = c + rightTilt δ w z := by
  obtain ⟨h, h'⟩ := rightTilt_mem hδ hw z
  rw [tiltMap_of_two_le δ w z (by linarith), push_eq_add h (by linarith) (by linarith)]

theorem leftTilt_of_one_le {z : ℝ} (hz : z ∈ Icc 1 (2 + w)) :
    leftTilt δ w z = δ / 16 * (1 - z / (2 + w)) := by
  have h := (div_le_one (by linarith : (0 : ℝ) < 2 + w)).2 hz.2
  have h' : 0 ≤ z / (2 + w) := div_nonneg (by linarith [hz.1]) (by linarith)
  rw [leftTilt, min_eq_right (by linarith [hz.1]),
    max_eq_right (mul_nonneg (by linarith) (by linarith))]

theorem rightTilt_of_le {z : ℝ} (hz : z ∈ Icc 0 (1 + w)) :
    rightTilt δ w z = δ / 16 * (z / (2 + w)) := by
  have h : z / (2 + w) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hz.2])
  rw [rightTilt, min_eq_left (by linarith [hz.2]),
    max_eq_right (mul_nonneg (by linarith) (div_nonneg hz.1 (by linarith)))]

end Tilt

theorem isPiecewiseAffine_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    (l r μ ν : ℝ) (ha : IsPiecewiseAffine a) (hb : IsPiecewiseAffine b) :
    IsPiecewiseAffine fun x => push (a x) l r μ ν (b x) :=
  hb.max ((hb.add ha).min (((IsPiecewiseAffine.const l).add
    ((hb.sub (IsPiecewiseAffine.const l)).const_mul μ)).min
    ((IsPiecewiseAffine.const r).sub (((IsPiecewiseAffine.const r).sub hb).const_mul ν))))

theorem isPiecewiseAffine_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    (l r μ ν : ℝ) (ha : IsPiecewiseAffine a) (hb : IsPiecewiseAffine b) :
    IsPiecewiseAffine fun x => pull (a x) l r μ ν (b x) :=
  hb.min ((hb.sub ha).max (((IsPiecewiseAffine.const l).add
    ((hb.sub (IsPiecewiseAffine.const l)).const_mul μ⁻¹)).max
    ((IsPiecewiseAffine.const r).sub (((IsPiecewiseAffine.const r).sub hb).const_mul ν⁻¹))))

theorem isPiecewiseAffine_tiltMap (δ w : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : IsPiecewiseAffine u) (hv : IsPiecewiseAffine v) :
    IsPiecewiseAffine fun x => tiltMap δ w (u x) (v x) := by
  have hd : IsPiecewiseAffine fun x => v x / (2 + w) := by
    simpa only [div_eq_mul_inv] using hv.mul_const (2 + w)⁻¹
  have hl : IsPiecewiseAffine fun x => leftTilt δ w (v x) :=
    (IsPiecewiseAffine.const (0 : ℝ)).max
      ((hv.min ((IsPiecewiseAffine.const 1).sub hd)).const_mul (δ / 16))
  have hr : IsPiecewiseAffine fun x => rightTilt δ w (v x) :=
    (IsPiecewiseAffine.const (0 : ℝ)).max
      ((hd.min ((IsPiecewiseAffine.const (2 + w)).sub hv)).const_mul (δ / 16))
  exact isPiecewiseAffine_push _ _ _ _ hr
    (isPiecewiseAffine_push _ _ _ _ hl (isPiecewiseAffine_pull _ _ _ _ hl hu))

/-- The lower end of the band of values in which the height is kept. -/
noncomputable def bandLow (δ w z : ℝ) : ℝ := δ / 2 + δ / 4 * (z / (2 + w))

/-- The upper end of the band of values in which the height is kept. -/
noncomputable def bandHigh (δ w z : ℝ) : ℝ := 1 - 3 * δ / 4 + δ / 4 * (z / (2 + w))

theorem band_mem {δ w z : ℝ} (hδ : 0 ≤ δ) (hw : 0 ≤ w) (hz : z ∈ Icc 0 (2 + w)) :
    bandLow δ w z ∈ Icc (δ / 2) δ ∧ bandHigh δ w z ∈ Icc (1 - δ) (1 - δ / 2) := by
  have h₀ := div_nonneg hz.1 (by linarith : (0 : ℝ) ≤ 2 + w)
  have h₁ := (div_le_one (by linarith : (0 : ℝ) < 2 + w)).2 hz.2
  unfold bandLow bandHigh
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem strictMono_band {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) :
    StrictMono (bandLow δ w) ∧ StrictMono (bandHigh δ w) := by
  constructor <;> intro a b h <;> have := div_lt_div_of_pos_right h (by linarith : (0 : ℝ) < 2 + w)
  · unfold bandLow; nlinarith
  · unfold bandHigh; nlinarith

/-- The height of the tilted zigzag, clamped to the band, increases upwards. -/
theorem strictMonoOn_zigzag {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 ≤ w) (c : ℝ) :
    StrictMonoOn (fun z => levelBand (bandLow δ w z) (bandHigh δ w z)
      (zigzagHeight w (tiltMap δ w c z) z)) (Icc 0 (2 + w)) := by
  obtain ⟨mlo, mhi⟩ := strictMono_band hδ hw
  let T := fun z => tiltMap δ w c z
  let b := fun (f : ℝ → ℝ) z => levelBand (bandLow δ w z) (bandHigh δ w z) (f z)
  have incr : ∀ {f : ℝ → ℝ} {S : Set ℝ}, StrictMonoOn f S → StrictMonoOn (b f) S :=
    fun hf => strictMonoOn_levelBand (mlo.strictMonoOn _) (mhi.strictMonoOn _) hf
  have low : ∀ {f : ℝ → ℝ} {S : Set ℝ}, S ⊆ Icc 0 (2 + w) → (∀ z, f z ≤ δ / 2) →
      StrictMonoOn (b f) S := fun hS hf => strictMonoOn_levelBand_of_le (mlo.strictMonoOn _)
    fun z hz => (hf z).trans (band_mem hδ.le hw (hS hz)).1.1
  have high : ∀ {f : ℝ → ℝ} {S : Set ℝ}, S ⊆ Icc 0 (2 + w) → (∀ z, 1 - δ / 2 ≤ f z) →
      StrictMonoOn (b f) S := fun hS hf =>
    strictMonoOn_levelBand_of_ge (mlo.strictMonoOn _) (mhi.strictMonoOn _) fun z hz =>
      (band_mem hδ.le hw (hS hz)).2.2.trans (hf z)
  have mono : ∀ {a a' : ℝ}, a ≤ a' → ∀ z, tiltMap δ w a z ≤ tiltMap δ w a' z :=
    fun h z => (strictMono_tiltMap δ w z).monotone h
  -- each leg, clamped, increases where it is tilted and is constant off its window
  have first : StrictMonoOn (b T) (Icc 1 (2 + w)) := by
    have hS : Icc 1 (2 + w) ⊆ Icc 0 (2 + w) := Icc_subset_Icc zero_le_one le_rfl
    rcases lt_or_ge c (δ / 4) with h | h
    · exact low hS fun z => (mono h.le z).trans (by
        rw [tiltMap_left hδ.le hw z le_rfl (by linarith)]
        linarith [(leftTilt_mem hδ.le hw z).1])
    rcases le_or_gt c (1 - δ / 4) with h' | h'
    · refine incr fun a ha d hd had => ?_
      simp only [T, tiltMap_left hδ.le hw _ h h', leftTilt_of_one_le hδ.le hw ha,
        leftTilt_of_one_le hδ.le hw hd]
      have := div_lt_div_of_pos_right had (by linarith : (0 : ℝ) < 2 + w)
      nlinarith
    · exact high hS fun z => le_trans (by
        rw [tiltMap_left hδ.le hw z (by linarith) le_rfl]
        linarith [(leftTilt_mem hδ.le hw z).2]) (mono h'.le z)
  have second : StrictMonoOn (b fun z => 2 - T z) (Icc 1 (1 + w)) := by
    have hS : Icc 1 (1 + w) ⊆ Icc 0 (2 + w) := Icc_subset_Icc zero_le_one (by linarith)
    rcases lt_or_ge c (1 + δ / 4) with h | h
    · exact high hS fun z => by
        have := (mono h.le z).trans_eq (tiltMap_middle hδ.le hw z le_rfl (by linarith))
        linarith [(leftTilt_mem hδ.le hw z).2]
    rcases le_or_gt c (2 - δ / 4) with h' | h'
    · refine incr fun a ha d hd had => ?_
      have ha' : a ∈ Icc 1 (2 + w) := ⟨ha.1, by linarith [ha.2]⟩
      have hd' : d ∈ Icc 1 (2 + w) := ⟨hd.1, by linarith [hd.2]⟩
      simp only [T, tiltMap_middle hδ.le hw _ h h', leftTilt_of_one_le hδ.le hw ha',
        leftTilt_of_one_le hδ.le hw hd']
      have := div_lt_div_of_pos_right had (by linarith : (0 : ℝ) < 2 + w)
      nlinarith
    · exact low hS fun z => by
        have := (tiltMap_middle hδ.le hw z (by linarith) le_rfl).symm.trans_le (mono h'.le z)
        linarith [(leftTilt_mem hδ.le hw z).1]
  have third : StrictMonoOn (b fun z => T z - 2) (Icc 0 (1 + w)) := by
    have hS : Icc 0 (1 + w) ⊆ Icc 0 (2 + w) := Icc_subset_Icc le_rfl (by linarith)
    rcases lt_or_ge c (2 + δ / 4) with h | h
    · exact low hS fun z => by
        have := (mono h.le z).trans_eq (tiltMap_right hδ.le hw z le_rfl (by linarith))
        linarith [(rightTilt_mem hδ.le hw z).2]
    rcases le_or_gt c (3 - δ / 4) with h' | h'
    · refine incr fun a ha d hd had => ?_
      simp only [T, tiltMap_right hδ.le hw _ h h', rightTilt_of_le hδ.le hw ha,
        rightTilt_of_le hδ.le hw hd]
      have := div_lt_div_of_pos_right had (by linarith : (0 : ℝ) < 2 + w)
      nlinarith
    · exact high hS fun z => by
        have := (tiltMap_right hδ.le hw z (by linarith) le_rfl).symm.trans_le (mono h'.le z)
        linarith [(rightTilt_mem hδ.le hw z).1]
  -- where the level rises at slope one the tilt is too slow to matter
  have slope : ∀ k (S : Set ℝ), StrictMonoOn (fun z => z - |T z - 1| + k) S ∧
      StrictMonoOn (fun z => z + T z + k) S := fun k S => by
    constructor <;> intro a _ d _ had <;>
    · have h := abs_tiltMap_sub_le hδ.le hw c a d
      have h' := mul_lt_of_lt_one_left (sub_pos.2 had) (by linarith : δ / 16 < 1)
      rw [abs_sub_comm a d, abs_of_pos (sub_pos.2 had), abs_le] at h
      simp only [T]
      grind
  rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 2 + w)]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc zero_le_one) (isLeast_Icc (by linarith))
  · refine (strictMonoOn_max (incr (slope 0 (Icc 0 1)).1)
      (third.mono (Icc_subset_Icc le_rfl (by linarith)))).congr fun z hz => ?_
    have e : zigzagHeight w (T z) z = max (z - |T z - 1| + 0) (T z - 2) := by
      have hz₁ := hz.2
      simp only [zigzagHeight, zigzagLevel]
      grind
    exact ((congrArg _ e).trans (levelBand_max _ _ _ _)).symm
  rw [← Icc_union_Icc_eq_Icc (by linarith : (1 : ℝ) ≤ 1 + w) (by linarith : 1 + w ≤ 2 + w)]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
  · refine (strictMonoOn_max (strictMonoOn_min (first.mono (Icc_subset_Icc le_rfl (by linarith)))
      second) (third.mono (Icc_subset_Icc zero_le_one le_rfl))).congr fun z hz => ?_
    have e : zigzagHeight w (T z) z = max (min (T z) (2 - T z)) (T z - 2) := by
      have hz₁ := hz.1
      have hz₂ := hz.2
      simp only [zigzagHeight, zigzagLevel]
      grind
    exact ((congrArg _ e).trans
      ((levelBand_max _ _ _ _).trans (congrArg (max · _) (levelBand_min _ _ _ _)))).symm
  · refine (strictMonoOn_max (strictMonoOn_min (first.mono (Icc_subset_Icc (by linarith) le_rfl))
      (incr (slope (-w) (Icc (1 + w) (2 + w))).1))
      (incr (slope (-w - 3) (Icc (1 + w) (2 + w))).2)).congr fun z hz => ?_
    have e : zigzagHeight w (T z) z =
        max (min (T z) (z - |T z - 1| + -w)) (z + T z + (-w - 3)) := by
      have hz₁ := hz.1
      simp only [zigzagHeight, zigzagLevel]
      grind
    exact ((congrArg _ e).trans
      ((levelBand_max _ _ _ _).trans (congrArg (max · _) (levelBand_min _ _ _ _)))).symm

/-- The zigzag height differs, between the margins, from the slanted lines by a piecewise affine
homeomorphism that moves the last and then the middle coordinate and fixes the outside of the
rectangle `[0, 3] × [0, 2 + w]`. -/
theorem exists_zigzag_straighten {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 ≤ w) :
    ∃ T ψ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      IsPiecewiseAffine ψ ∧ IsPiecewiseAffine ψ.symm ∧
      (∀ q, T q = update q 1 (tiltMap δ w (q 1) (q 2))) ∧ (∀ q j, j ≠ 2 → ψ q j = q j) ∧
      (∀ q, StrictMono fun s => ψ (update q 2 s) 2) ∧
      (∀ q, q 2 ∈ Icc 0 (2 + w) → ψ q 2 ∈ Icc 0 (2 + w)) ∧
      (∀ q, q 1 ∉ Ioo 0 3 ∨ q 2 ∉ Ioo 0 (2 + w) → T (ψ q) = q) ∧
      (∀ q, q 2 ∈ Icc 0 (2 + w) →
        max δ (min (1 - δ) (zigzagHeight w (T (ψ q) 1) (T (ψ q) 2))) =
          max δ (min (1 - δ) (q 1 - 2 + 2 / (2 + w) * q 2))) := by
  have hw' : (0 : ℝ) < 2 + w := by linarith
  have p1 := (IsPiecewiseAffine.id (E := Fin 3 → ℝ)).apply 1
  have p2 := (IsPiecewiseAffine.id (E := Fin 3 → ℝ)).apply 2
  obtain ⟨T, hT, hT', eT⟩ := exists_axisHomeomorph (ι := Fin 3) 1
    (f := fun p => tiltMap δ w p.1 (p.2 2))
    (isPiecewiseAffine_tiltMap δ w IsPiecewiseAffine.fst (IsPiecewiseAffine.snd.apply 2))
    (fun q => strictMono_tiltMap δ w (q 2)) (fun q => surjective_tiltMap δ w (q 2))
    (fun s q r => by simp)
  have hlev : IsPiecewiseAffine fun q : Fin 3 → ℝ => q 2 / (2 + w) := by
    simpa only [div_eq_mul_inv] using p2.mul_const (2 + w)⁻¹
  have hlo : IsPiecewiseAffine fun q : Fin 3 → ℝ => bandLow δ w (q 2) :=
    (IsPiecewiseAffine.const _).add (hlev.const_mul _)
  have hhi : IsPiecewiseAffine fun q : Fin 3 → ℝ => bandHigh δ w (q 2) :=
    (IsPiecewiseAffine.const _).add (hlev.const_mul _)
  let F : (Fin 3 → ℝ) → ℝ := fun q => levelBand (bandLow δ w (q 2)) (bandHigh δ w (q 2))
    (zigzagHeight w (tiltMap δ w (q 1) (q 2)) (q 2))
  let G : (Fin 3 → ℝ) → ℝ := fun q => levelBand (bandLow δ w (q 2)) (bandHigh δ w (q 2))
    (q 1 - 2 + 2 / (2 + w) * q 2)
  have hy := isPiecewiseAffine_tiltMap δ w p1 p2
  have hF : IsPiecewiseAffine F := by
    have hz : IsPiecewiseAffine fun q : Fin 3 → ℝ => zigzagLevel w (q 2) :=
      p2.sub ((IsPiecewiseAffine.const (0 : ℝ)).max
        ((IsPiecewiseAffine.const w).min (p2.sub (IsPiecewiseAffine.const 1))))
    refine ((((hy.min (hz.sub ?_)).max ((hy.sub (IsPiecewiseAffine.const 2)).add
      ((IsPiecewiseAffine.const (0 : ℝ)).max (hz.sub (IsPiecewiseAffine.const 1)))))).min hhi).max
      hlo
    simp only [abs_eq_max_neg]
    exact (hy.sub (IsPiecewiseAffine.const 1)).max (hy.sub (IsPiecewiseAffine.const 1)).neg
  have hG : IsPiecewiseAffine G :=
    (((p1.sub (IsPiecewiseAffine.const 2)).add (p2.const_mul _)).min hhi).max hlo
  have hFm : ∀ q, StrictMonoOn (fun s => F (update q 2 s)) (Icc 0 (2 + w)) := fun q => by
    simpa [F] using strictMonoOn_zigzag hδ hδ' hw (q 1)
  have hGm : ∀ q, StrictMonoOn (fun s => G (update q 2 s)) (Icc 0 (2 + w)) := fun q => by
    simp only [G, update_self, update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
    exact strictMonoOn_levelBand (f := fun s => q 1 - 2 + 2 / (2 + w) * s)
      ((strictMono_band hδ hw).1.strictMonoOn _) ((strictMono_band hδ hw).2.strictMonoOn _)
      fun a _ b _ h => by
        have : (0 : ℝ) < 2 / (2 + w) := by positivity
        nlinarith
  have bottom : ∀ q : Fin 3 → ℝ, q 2 = 0 → F q = G q := fun q hq => by
    have hm := band_mem (z := 0) hδ.le hw ⟨le_rfl, hw'.le⟩
    simp only [mem_Icc] at hm
    simp only [F, G, hq, tiltMap_of_end hδ.le hw _ (Or.inl le_rfl), mul_zero, zigzagHeight,
      zigzagLevel, levelBand]
    grind
  have top : ∀ q : Fin 3 → ℝ, q 2 = 2 + w → F q = G q := fun q hq => by
    have hm := band_mem (z := 2 + w) hδ.le hw ⟨hw'.le, le_rfl⟩
    simp only [mem_Icc] at hm
    simp only [F, G, hq, tiltMap_of_end hδ.le hw _ (Or.inr le_rfl), div_mul_cancel₀ _ hw'.ne',
      zigzagHeight, zigzagLevel, levelBand]
    grind
  obtain ⟨ψ, hψ, hψ', hrest, hout, hfix, hmem, heq⟩ :=
    exists_levelHomeomorph 2 hw'.le hF hG hFm hGm bottom top
  have hinj : ∀ q, StrictMono fun s => ψ (update q 2 s) 2 := fun q => by
    have hline : ∀ s, ψ (update q 2 s) = update q 2 (ψ (update q 2 s) 2) := fun s =>
      funext fun j => by
        by_cases hj : j = 2
        · subst hj; simp
        · simp [hj, hrest _ j hj]
    have hi : Injective fun s => ψ (update q 2 s) 2 := fun s t hst => by
      have := ψ.injective ((hline s).trans ((congrArg (update q 2) hst).trans (hline t).symm))
      simpa using congrFun this 2
    have hc : Continuous fun s => ψ (update q 2 s) 2 :=
      (continuous_apply 2).comp (ψ.continuous.comp (continuous_const.update 2 continuous_id))
    refine (hc.strictMono_of_inj hi).resolve_right fun ha => ?_
    have := ha (show (-1 : ℝ) < 0 by norm_num)
    simp only [hout (update q 2 (-1)) (by simp), hout (update q 2 0) (by simp), update_self] at this
    norm_num at this
  refine ⟨T, ψ, hT, hT', hψ, hψ', eT, hrest, hinj, hmem, fun q hq => ?_, fun q hq => ?_⟩
  · rcases hq with hq | hq
    · have h : q 1 ≤ 0 ∨ 3 ≤ q 1 := (le_or_gt (q 1) 0).imp id fun h0 =>
        not_lt.1 fun h3 => hq ⟨h0, h3⟩
      rw [hfix q fun s hs => ?_, eT, tiltMap_of_outside δ w _ h, update_eq_self]
      have hm := band_mem hδ.le hw hs
      have hd : 0 ≤ 2 / (2 + w) * s ∧ 2 / (2 + w) * s ≤ 2 := ⟨by have := hs.1; positivity,
        by rw [div_mul_eq_mul_div, div_le_iff₀ hw']; linarith [hs.2]⟩
      have := hs.1
      have := hs.2
      simp only [mem_Icc] at hm
      simp only [F, G, update_self, update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        tiltMap_of_outside δ w _ h, zigzagHeight, zigzagLevel, levelBand]
      rcases h with h | h <;> grind
    · rw [hout q hq, eT, tiltMap_of_end hδ.le hw _ ((le_or_gt (q 2) 0).imp id fun h0 =>
          not_lt.1 fun h2 => hq ⟨h0, h2⟩), update_eq_self]
  · have h := heq q hq
    have hm := band_mem hδ.le hw (hmem q hq)
    have hm' := band_mem hδ.le hw hq
    simp only [F, G] at h
    rw [eT, update_self, update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
      ← clamp_levelBand hm.1.2 (by linarith) hm.2.1, h,
      clamp_levelBand hm'.1.2 (by linarith) hm'.2.1]

/-- On the window `[1 + 2δ, 2 - 2δ] × [1, 1 + w]` in the middle leg a straightening is affine: the
point `(y, z)` there comes from the level `2 - y` of the slanted lines at the tilted middle
coordinate, so the window is turned by half a turn and sheared. -/
theorem straighten_middle {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hw : 0 ≤ w)
    {T ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hT : ∀ q, T q = update q 1 (tiltMap δ w (q 1) (q 2)))
    (hψ : ∀ q j, j ≠ 2 → ψ q j = q j) (hψ' : ∀ q, q 2 ∈ Icc 0 (2 + w) → ψ q 2 ∈ Icc 0 (2 + w))
    (heq : ∀ q, q 2 ∈ Icc 0 (2 + w) →
      max δ (min (1 - δ) (zigzagHeight w (T (ψ q) 1) (T (ψ q) 2))) =
        max δ (min (1 - δ) (q 1 - 2 + 2 / (2 + w) * q 2)))
    {x y z : ℝ} (hy : y ∈ Icc (1 + 2 * δ) (2 - 2 * δ)) (hz : z ∈ Icc 1 (1 + w)) :
    T (ψ ![x, y - δ / 16 * (1 - z / (2 + w)),
      (2 + w) / 2 * (4 - 2 * y + δ / 16 * (1 - z / (2 + w)))]) = ![x, y, z] := by
  have hw' : (0 : ℝ) < 2 + w := by linarith
  have hz' : z ∈ Icc 1 (2 + w) := ⟨hz.1, by linarith [hz.2]⟩
  have hzq : 0 ≤ 1 - z / (2 + w) ∧ 1 - z / (2 + w) ≤ 1 :=
    ⟨sub_nonneg.2 ((div_le_one hw').2 hz'.2),
      sub_le_self _ (div_nonneg (by linarith [hz.1]) hw'.le)⟩
  set t := δ / 16 * (1 - z / (2 + w)) with ht
  have ht' : 0 ≤ t ∧ t ≤ δ / 16 := by
    rw [ht]; exact ⟨mul_nonneg (by linarith) hzq.1, mul_le_of_le_one_right (by linarith) hzq.2⟩
  set q : Fin 3 → ℝ := ![x, y - t, (2 + w) / 2 * (4 - 2 * y + t)] with hq
  obtain ⟨hy₁, hy₂⟩ := hy
  have hq₂ : q 2 ∈ Icc (0 : ℝ) (2 + w) := by
    show (2 + w) / 2 * (4 - 2 * y + t) ∈ Icc (0 : ℝ) (2 + w)
    exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
  have e₁ : ψ q 1 = y - t := (hψ q 1 (by decide)).trans (by simp [hq])
  have tilt : tiltMap δ w (y - t) z = y := by
    rw [tiltMap_middle hδ.le hw z (by linarith) (by linarith), leftTilt_of_one_le hδ.le hw hz', ht]
    ring
  have h := heq q hq₂
  rw [hT, update_self, update_of_ne (show (2 : Fin 3) ≠ 1 by decide), e₁] at h
  have hlevel : q 1 - 2 + 2 / (2 + w) * q 2 = 2 - y := by
    simp [hq]
    field_simp
    ring
  have ψz : ψ q 2 = z := by
    have hm' := band_mem hδ.le hw ⟨by linarith [hz.1], hz'.2⟩
    simp only [mem_Icc] at hm'
    have hz₀ : z ∈ Icc (0 : ℝ) (2 + w) := ⟨by linarith [hz.1], hz'.2⟩
    refine (strictMonoOn_zigzag hδ (by linarith) hw (y - t)).injOn (hψ' q hq₂) hz₀ ?_
    have e : zigzagHeight w y z = 2 - y := by
      have := hz.1
      have := hz.2
      simp only [zigzagHeight, zigzagLevel]
      grind
    have e' : zigzagHeight w (tiltMap δ w (y - t) (ψ q 2)) (ψ q 2) = 2 - y := by
      rw [hlevel] at h
      generalize zigzagHeight w (tiltMap δ w (y - t) (ψ q 2)) (ψ q 2) = v at h ⊢
      grind
    have b₁ := band_mem hδ.le hw (hψ' q hq₂)
    simp only [tilt, e, e', levelBand]
    simp only [mem_Icc] at b₁
    grind
  rw [hT, e₁, ψz, tilt]
  funext j
  fin_cases j
  · simpa [hq] using hψ q 0 (by decide)
  · simp
  · simp [ψz]

section Legs

variable {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 ≤ w) {c c' z z' r : ℝ}
  (hr : r ∈ Ioo δ (1 - δ)) (hz : z ∈ Icc 0 (2 + w)) (hz' : z' ∈ Icc 0 (2 + w)) (hzz : z < z')
  (h : zigzagHeight w (tiltMap δ w c z) z = r) (h' : zigzagHeight w (tiltMap δ w c' z') z' = r)
include hδ hδ' hw hr hz hz' hzz h h'

/-- Above a higher point of a level in the same column a higher level is met. -/
theorem not_zigzagHeight_le (hc : zigzagHeight w (tiltMap δ w c z) z ≤
    zigzagHeight w (tiltMap δ w c' z) z) : False := by
  have hb := band_mem hδ.le hw hz
  have hb' := band_mem hδ.le hw hz'
  have hm := strictMonoOn_zigzag hδ hδ' hw c' hz hz' hzz
  obtain ⟨hr₁, hr₂⟩ := hr
  simp only [mem_Icc] at hb hb'
  simp only [levelBand, h'] at hm
  rw [h] at hc
  grind

/-- On the left leg the tilted middle coordinate falls as a level rises. -/
theorem tilt_lt_of_left (hc' : c' ≤ 1) : c' < c := by
  by_contra hcc
  refine not_zigzagHeight_le hδ hδ' hw hr hz hz' hzz h h' ?_
  have := (strictMono_tiltMap δ w z).monotone (not_lt.1 hcc)
  have e₁ : tiltMap δ w c' z ≤ 1 :=
    ((strictMono_tiltMap δ w z).monotone hc').trans (by
      rw [tiltMap_of_le_one δ w z le_rfl]
      exact (pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr le_rfl)).le)
  simp only [zigzagHeight]
  grind

/-- On the middle leg it rises with the level. -/
theorem tilt_lt_of_middle (hc : c ∈ Icc (1 : ℝ) 2) (hc' : c' ∈ Icc (1 : ℝ) 2) : c < c' := by
  by_contra hcc
  refine not_zigzagHeight_le hδ hδ' hw hr hz hz' hzz h h' ?_
  have e : ∀ a ∈ Icc (1 : ℝ) 2, tiltMap δ w a z ∈ Icc (1 : ℝ) 2 := fun a ha => by
    have m := (strictMono_tiltMap δ w z).monotone
    have f₁ : tiltMap δ w 1 z = 1 := by
      rw [tiltMap_of_le_one δ w z le_rfl]
      exact pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr le_rfl)
    have f₂ : tiltMap δ w 2 z = 2 := by
      rw [tiltMap_of_two_le δ w z le_rfl]
      exact push_eq_self one_le_two (by norm_num) (Or.inl le_rfl)
    exact ⟨f₁.symm.trans_le (m ha.1), (m ha.2).trans_eq f₂⟩
  have := (strictMono_tiltMap δ w z).monotone (not_lt.1 hcc)
  obtain ⟨a₁, a₂⟩ := e c hc
  obtain ⟨b₁, b₂⟩ := e c' hc'
  have hr' := hr.1
  simp only [zigzagHeight] at h ⊢
  grind

/-- On the right leg it falls again. -/
theorem tilt_lt_of_right (hc : 2 ≤ c) : c' < c := by
  by_contra hcc
  refine not_zigzagHeight_le hδ hδ' hw hr hz hz' hzz h h' ?_
  have := (strictMono_tiltMap δ w z).monotone (not_lt.1 hcc)
  have e₁ : 2 ≤ tiltMap δ w c z :=
    (by rw [tiltMap_of_two_le δ w z le_rfl]
        exact (push_eq_self one_le_two (by norm_num) (Or.inl le_rfl)).symm.le :
      2 ≤ tiltMap δ w 2 z).trans ((strictMono_tiltMap δ w z).monotone hc)
  simp only [zigzagHeight]
  grind

end Legs

end DefectTQFT
