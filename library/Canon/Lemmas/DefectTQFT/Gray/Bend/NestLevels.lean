/-
Levels of the valley of a composite.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagFrame
import Canon.Lemmas.DefectTQFT.Gray.Drawing.ColumnTime

/-!
# Levels of nested valleys

The valley of a composite is, up to margins, a valley inside a valley: below the height `5/2` the
second diagram bends around the middle `5/2` of five columns, above it the first diagram bends in
the middle column between the second one and its reverse. The depth from the middle at which such
a picture shows the level of a time of two columns is an increasing piecewise affine coordinate.

## Main definitions and results

* `DefectTQFT.nestWidth`, `DefectTQFT.nestDrop`, `DefectTQFT.nestLevel`, `DefectTQFT.nestDepth`.
* `DefectTQFT.oddExt`: an increasing function continued oddly.
* `DefectTQFT.nestLevel_nestDepth`: along the depth the nested valleys show the level of the time.
* `DefectTQFT.exists_squeezedTime`: a time of two columns from `0` to `3`.
-/

noncomputable section

open Set

namespace DefectTQFT

/-- The distance from the middle at which the outer valley is lower by `w`: slow up to `3/2`, then
a translation. -/
def nestWidth (ε w : ℝ) : ℝ := min (w / ε) (w + 3 / 2)

/-- How much lower the outer valley is at the distance `d` from its middle. -/
def nestDrop (ε d : ℝ) : ℝ := max (ε * d) (d - 3 / 2)

/-- The level of the nested valleys at the distance `d` from the middle and the height `Z`. -/
def nestLevel (ε d Z : ℝ) : ℝ :=
  if Z < 5 / 2 then max 0 (min 1 Z) - nestDrop ε d
  else if 1 ≤ d then 5 / 2 - d else max (3 / 2) (2 + max 0 (min 1 (Z - 5 / 2)) - 2 * d)

/-- A ramp that is negative away from the ends of a valley and leaves the five columns at them. -/
def nestRamp (η e : ℝ) : ℝ := 3 / η * (e - 1) + 4

/-- The distance from the middle at which the nested valleys show the level of the time `τ` that
is reached `e` before `l`. -/
def nestDepth (ε η : ℝ) (τ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  max (nestRamp η p.2)
    (max (nestWidth ε (min (τ p.1) 1 - τ (p.1 - p.2))) ((τ p.1 - τ (p.1 - p.2)) / 2))

/-- An increasing function that vanishes at `0`, continued oddly. -/
def oddExt (f : ℝ → ℝ) (w : ℝ) : ℝ := max 0 (f w) - max 0 (f (-w))

section Odd

variable {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0)
include hf h0

/-- The odd continuation keeps distances from `0`. -/
theorem abs_oddExt (w : ℝ) : |oddExt f w| = f |w| := by
  rcases le_total 0 w with h | h
  · have h₁ := h0.symm.trans_le (hf.monotone h)
    have h₂ := (hf.monotone (neg_nonpos.2 h)).trans_eq h0
    rw [oddExt, max_eq_right h₁, max_eq_left h₂, sub_zero, abs_of_nonneg h₁, abs_of_nonneg h]
  · have h₁ := h0.symm.trans_le (hf.monotone (neg_nonneg.2 h))
    have h₂ := (hf.monotone h).trans_eq h0
    rw [oddExt, max_eq_right h₁, max_eq_left h₂, zero_sub, abs_neg, abs_of_nonneg h₁,
      abs_of_nonpos h]

/-- The odd continuation keeps signs. -/
theorem oddExt_nonpos_iff (w : ℝ) : oddExt f w ≤ 0 ↔ w ≤ 0 := by
  constructor
  · intro h
    by_contra hw
    have h₁ := h0.symm.trans_lt (hf (not_le.1 hw))
    have h₂ := (hf (neg_neg_of_pos (not_le.1 hw))).trans_eq h0
    rw [oddExt, max_eq_right h₁.le, max_eq_left h₂.le] at h
    linarith
  · intro h
    rw [oddExt, max_eq_left ((hf.monotone h).trans_eq h0)]
    exact sub_nonpos.2 (le_max_left _ _)

/-- The odd continuation increases. -/
theorem strictMono_oddExt : StrictMono (oddExt f) := fun w w' h => by
  simp only [oddExt]
  have a := hf h
  have b := hf (neg_lt_neg h)
  rcases le_or_gt w' 0 with hw' | hw'
  · have := h0.symm.trans_lt (hf (neg_pos.2 (h.trans_le hw')))
    have := h0.symm.trans_le (hf.monotone (neg_nonneg.2 hw'))
    grind
  · have := h0.symm.trans_lt (hf hw')
    have := (hf (neg_neg_of_pos hw')).trans_eq h0
    grind

/-- The odd continuation of a continuous function that grows beyond every bound takes every
value. -/
theorem surjective_oddExt (hc : Continuous f) (htop : ∀ M, ∃ w, M ≤ f w) :
    Function.Surjective (oddExt f) := fun M => by
  have hco : Continuous (oddExt f) := by unfold oddExt; fun_prop
  obtain ⟨w, hw⟩ := htop |M|
  have hw₀ : 0 ≤ w := hf.le_iff_le.1 (h0.trans_le ((abs_nonneg M).trans hw))
  have e : oddExt f w = f w := by
    rw [oddExt, max_eq_right ((abs_nonneg M).trans hw),
      max_eq_left ((hf.monotone (neg_nonpos.2 hw₀)).trans_eq h0), sub_zero]
  have e' : oddExt f (-w) = -f w := by
    rw [oddExt, neg_neg, max_eq_right ((abs_nonneg M).trans hw),
      max_eq_left ((hf.monotone (neg_nonpos.2 hw₀)).trans_eq h0), zero_sub]
  refine mem_range_of_exists_le_of_exists_ge hco ⟨-w, ?_⟩ ⟨w, ?_⟩
  · linarith [neg_abs_le M]
  · linarith [le_abs_self M]

end Odd

variable {ε η θ : ℝ}

/-- Levels between the two columns agree up to the margins. -/
theorem marginClamp_between {a b : ℝ} (hθ : θ ≤ 1 / 2) (ha : a ∈ Icc (1 - θ) (2 + θ))
    (hb : b ∈ Icc (1 - θ) (2 + θ)) :
    marginClamp θ a = marginClamp θ b ∧ marginClamp θ (a - 2) = marginClamp θ (b - 2) := by
  rw [marginClamp, marginClamp, marginClamp, marginClamp, min_eq_left ha.1, min_eq_left hb.1,
    min_eq_right (show a - 2 ≤ 1 - θ by linarith [ha.2]),
    min_eq_right (show b - 2 ≤ 1 - θ by linarith [hb.2]),
    max_eq_left (show a - 2 ≤ θ by linarith [ha.2]),
    max_eq_left (show b - 2 ≤ θ by linarith [hb.2])]
  exact ⟨rfl, rfl⟩

/-- The drop undoes the width. -/
theorem nestDrop_nestWidth (hε : 0 < ε) (w : ℝ) :
    nestDrop ε (nestWidth ε w) = w := by
  have e : ε * (w / ε) = w := by field_simp
  simp only [nestDrop, nestWidth]
  rcases le_total (w / ε) (w + 3 / 2) with h | h
  · rw [min_eq_left h, e, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by nlinarith)]
    ring

/-- The width increases. -/
theorem strictMono_nestWidth (hε : 0 < ε) : StrictMono (nestWidth ε) := fun w w' h =>
  lt_min ((min_le_left _ _).trans_lt (div_lt_div_of_pos_right h hε))
    ((min_le_right _ _).trans_lt (by linarith))

/-- The drop increases. -/
theorem monotone_nestDrop (hε : 0 < ε) : Monotone (nestDrop ε) := fun d d' h =>
  max_le_max (mul_le_mul_of_nonneg_left h hε.le) (by linarith)

/-- The width is piecewise affine. -/
theorem isPiecewiseAffine_nestWidth (ε : ℝ) : IsPiecewiseAffine (nestWidth ε) := by
  rw [show nestWidth ε = fun w => min (ε⁻¹ * w) (w + 3 / 2) from
    funext fun w => by rw [nestWidth, div_eq_inv_mul]]
  exact (IsPiecewiseAffine.id.const_mul ε⁻¹).min
    (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const (3 / 2 : ℝ)))

/-- The ramp increases. -/
theorem strictMono_nestRamp (hη : 0 < η) : StrictMono (nestRamp η) := fun e e' h => by
  simp only [nestRamp]
  have : 0 < 3 / η := by positivity
  nlinarith

/-- The ramp takes every large value. -/
theorem exists_le_nestRamp (hη : 0 < η) (M : ℝ) : ∃ e, M ≤ nestRamp η e :=
  ⟨1 + η / 3 * (M - 4), le_of_eq (by simp only [nestRamp]; field_simp; ring)⟩

/-- The ramp is not positive away from the ends. -/
theorem nestRamp_nonpos (hη : 0 < η) {e : ℝ} (he : e ≤ 1 - 2 * η) : nestRamp η e ≤ 0 := by
  have h : 3 / η * η = 3 := by field_simp
  simp only [nestRamp]
  nlinarith [mul_le_mul_of_nonneg_left (show e - 1 ≤ -(2 * η) by linarith)
    (show (0 : ℝ) ≤ 3 / η by positivity)]

section Depth

variable {τ : ℝ → ℝ} (hε : 0 < ε) (hη : 0 < η) (hτ : StrictMono τ)

include hε hη hτ in
/-- The depth increases. -/
theorem strictMono_nestDepth (l : ℝ) : StrictMono fun e => nestDepth ε η τ (l, e) :=
  fun e e' h => by
    have ht := hτ (show l - e' < l - e by linarith)
    simp only [nestDepth]
    exact max_lt_max (strictMono_nestRamp hη h) (max_lt_max
      (strictMono_nestWidth hε (by linarith)) (by linarith))

/-- The depth is piecewise affine. -/
theorem isPiecewiseAffine_nestDepth (hp : IsPiecewiseAffine τ) (ε η : ℝ) :
    IsPiecewiseAffine (nestDepth ε η τ) := by
  have hR : IsPiecewiseAffine fun p : ℝ × ℝ => τ p.1 := hp.comp IsPiecewiseAffine.fst
  have ht : IsPiecewiseAffine fun p : ℝ × ℝ => τ (p.1 - p.2) :=
    hp.comp (IsPiecewiseAffine.fst.sub IsPiecewiseAffine.snd)
  have hr : IsPiecewiseAffine fun p : ℝ × ℝ => nestRamp η p.2 :=
    ((IsPiecewiseAffine.snd.sub (IsPiecewiseAffine.const (1 : ℝ))).const_mul (3 / η)).add
      (IsPiecewiseAffine.const (4 : ℝ))
  exact hr.max (((isPiecewiseAffine_nestWidth ε).comp
    ((hR.min (IsPiecewiseAffine.const (1 : ℝ))).sub ht)).max
      (by simpa [div_eq_inv_mul] using (hR.sub ht).const_mul (2 : ℝ)⁻¹))

include hε hη in
/-- The depth starts in the middle. -/
theorem nestDepth_zero (hη₁ : η ≤ 1 / 4) (l : ℝ) : nestDepth ε η τ (l, 0) = 0 := by
  have hw : nestWidth ε (min (τ l) 1 - τ l) ≤ 0 :=
    (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by simp) hε.le)
  have hr := nestRamp_nonpos hη (show (0 : ℝ) ≤ 1 - 2 * η by linarith)
  simp only [nestDepth, sub_zero, sub_self, zero_div, max_eq_right hw]
  exact max_eq_right hr

variable (h0 : τ 0 = 0) (h1 : τ 1 = 3) (hlow : ∀ y ≤ 0, y - 1 ≤ τ y)

include hη hτ hlow in
/-- Far out the depth is the ramp, whatever the height of the bend. -/
theorem nestDepth_eq_ramp (hη₁ : η ≤ 1 / 4) {l e : ℝ} (hl : τ l ≤ 3)
    (he : 2 ≤ e ∧ 0 ≤ l ∨ 1 ≤ e ∧ l = 1) : nestDepth ε η τ (l, e) = nestRamp η e := by
  have hr : 12 ≤ 3 / η := by rw [le_div_iff₀ hη]; linarith
  have ht : τ (l - e) ≥ -e - 1 ∧ (l = 1 → τ (l - e) ≥ -e) := by
    rcases he with ⟨h₂, hl₀⟩ | ⟨h₁, hl₁⟩
    · exact ⟨(hlow _ (by linarith)).trans (hτ.monotone (by linarith : -e ≤ l - e)),
        fun h => by subst h; exact le_trans (by linarith) (hlow _ (by linarith))⟩
    · have := hlow (l - e) (by linarith)
      exact ⟨by linarith, fun _ => by linarith⟩
  have key : max (nestWidth ε (min (τ l) 1 - τ (l - e))) ((τ l - τ (l - e)) / 2) ≤
      nestRamp η e := by
    simp only [nestRamp]
    refine max_le ((min_le_right _ _).trans ?_) ?_
    · rcases he with ⟨h₂, -⟩ | ⟨h₁, hl₁⟩
      · nlinarith [min_le_right (τ l) 1, ht.1,
          mul_le_mul_of_nonneg_right hr (show 0 ≤ e - 1 by linarith)]
      · nlinarith [min_le_right (τ l) 1, ht.2 hl₁,
          mul_le_mul_of_nonneg_right hr (show 0 ≤ e - 1 by linarith)]
    · rcases he with ⟨h₂, -⟩ | ⟨h₁, hl₁⟩
      · nlinarith [hl, ht.1, mul_le_mul_of_nonneg_right hr (show 0 ≤ e - 1 by linarith)]
      · nlinarith [hl, ht.2 hl₁, mul_le_mul_of_nonneg_right hr (show 0 ≤ e - 1 by linarith)]
  exact max_eq_left key

include hη hτ h0 h1 in
/-- Within a valley the depth at its highest stays between the middle and the planes of the
faces. -/
theorem nestDepth_le_four {e : ℝ} (he : e ≤ 1) : nestDepth ε η τ (1, e) ≤ 4 := by
  have ht : 0 ≤ τ (1 - e) := h0.symm.trans_le (hτ.monotone (by linarith))
  simp only [nestDepth, h1]
  refine max_le ?_ (max_le ((min_le_right _ _).trans ?_) (by linarith))
  · exact (strictMono_nestRamp hη).monotone he |>.trans_eq (by simp [nestRamp])
  · linarith [min_le_right (3 : ℝ) 1]

include hε hτ h1 in
/-- Near the ends of a valley the depth at its highest is beyond the middle three columns. -/
theorem le_nestDepth_of_margin (hεθ : ε ≤ θ / 3) (hθ : θ ≤ 1 / 4) (hητ : τ (2 * η) ≤ θ) {e : ℝ}
    (he : 1 - 2 * η ≤ e) : 5 / 2 - θ ≤ nestDepth ε η τ (1, e) := by
  have ht : τ (1 - e) ≤ θ := (hτ.monotone (by linarith)).trans hητ
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [nestWidth, h1, min_eq_right (show (1 : ℝ) ≤ 3 by norm_num)]
  refine le_min ?_ (by linarith)
  rw [le_div_iff₀ hε]
  nlinarith

include hε hη hτ h0 h1 in
/-- Along the depth the nested valleys show the level of the time, up to the margins of both
columns. -/
theorem nestLevel_nestDepth (hεθ : ε ≤ θ / 3) (hθ : θ ≤ 1 / 4) (hητ : τ (2 * η) ≤ θ) {l e Z : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e) (hiff : Z < 5 / 2 ↔ τ l < 2)
    (hlo : τ l < 2 → max 0 (min 1 Z) = min (τ l) 1)
    (hhi : 2 ≤ τ l → max 0 (min 1 (Z - 5 / 2)) = τ l - 2) :
    marginClamp θ (nestLevel ε (nestDepth ε η τ (l, e)) Z) = marginClamp θ (τ (l - e)) ∧
      marginClamp θ (nestLevel ε (nestDepth ε η τ (l, e)) Z - 2) =
        marginClamp θ (τ (l - e) - 2) := by
  have hR₀ : 0 ≤ τ l := h0.symm.trans_le (hτ.monotone hl.1)
  have hR₃ : τ l ≤ 3 := (hτ.monotone hl.2).trans_eq h1
  have htR : τ (l - e) ≤ τ l := hτ.monotone (by linarith)
  have hramp : θ < τ (l - e) → nestRamp η e ≤ 0 := fun h => nestRamp_nonpos hη <| by
    by_contra hn
    linarith [(hτ.monotone (show l - e ≤ 2 * η by linarith [hl.2])).trans hητ]
  simp only [nestDepth]
  set R := τ l
  set t := τ (l - e)
  set m := min R 1 with hm
  have hm₀ : 0 ≤ m := le_min hR₀ zero_le_one
  have hw := nestDrop_nestWidth hε (m - t)
  rcases lt_or_ge R 2 with hR | hR
  · rw [nestLevel, if_pos (hiff.2 hR), hlo hR, (monotone_nestDrop hε).map_max,
      (monotone_nestDrop hε).map_max, hw]
    set L := m - max (nestDrop ε (nestRamp η e)) (max (m - t) (nestDrop ε ((R - t) / 2))) with hL
    have hLt : L ≤ t := by
      have := le_max_of_le_right (a := m - t) (b := nestDrop ε (nestRamp η e))
        (le_max_left (m - t) (nestDrop ε ((R - t) / 2)))
      linarith
    rcases le_or_gt t θ with ht | ht
    · simp only [marginClamp]; grind
    have r0 : nestDrop ε (nestRamp η e) ≤ 0 :=
      ((monotone_nestDrop hε) (hramp ht)).trans (by norm_num [nestDrop])
    have hd : nestDrop ε ((R - t) / 2) ≤ ε * ((R - t) / 2) ∧ (R - t) / 2 ≤ 1 := by
      refine ⟨max_le le_rfl ?_, by linarith⟩
      nlinarith
    have he₁ : ε * ((R - t) / 2) ≤ (R - t) / 2 ∧ ε * ((R - t) / 2) ≤ θ := by
      constructor <;> nlinarith
    simp only [marginClamp]
    grind
  · rw [nestLevel, if_neg (fun h => (hiff.1 h).not_ge hR), hhi hR]
    rw [hm, min_eq_right (show (1 : ℝ) ≤ R by linarith)] at hw ⊢
    have hg : nestWidth ε (1 - t) ≤ 5 / 2 - t := (min_le_right _ _).trans_eq (by ring)
    have hg' : t ≤ 1 - θ → 5 / 2 - t ≤ nestWidth ε (1 - t) := fun h => by
      refine le_min ?_ (by linarith)
      rw [le_div_iff₀ hε]
      nlinarith
    have hg₀ : 1 ≤ t → nestWidth ε (1 - t) ≤ 0 := fun h =>
      (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    rcases le_or_gt t θ with ht | ht
    · have := hg' (by linarith)
      simp only [marginClamp]
      grind
    have hr := hramp ht
    set D := max (nestRamp η e) (max (nestWidth ε (1 - t)) ((R - t) / 2)) with hD
    have d₁ : nestWidth ε (1 - t) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have d₂ : (R - t) / 2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have d₃ : D ≤ max (nestWidth ε (1 - t)) ((R - t) / 2) :=
      max_le (hr.trans (le_max_of_le_right (by linarith))) le_rfl
    rcases le_or_gt t (1 - θ) with h₁ | h₁
    · have e₁ : D = 5 / 2 - t :=
        le_antisymm (d₃.trans (max_le hg (by linarith))) ((hg' h₁).trans d₁)
      rw [if_pos (by linarith), e₁, sub_sub_cancel]
      exact ⟨rfl, rfl⟩
    rcases le_or_gt t 2 with h₂ | h₂
    · refine marginClamp_between (by linarith) ?_ ⟨h₁.le, by linarith⟩
      split_ifs with h
      · exact ⟨by linarith [d₃.trans (max_le (hg.trans (le_refl (5 / 2 - t))) (by linarith :
          (R - t) / 2 ≤ 5 / 2 - t))], by linarith⟩
      · exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
    · have e₁ : D = (R - t) / 2 :=
        le_antisymm (d₃.trans (max_le ((hg₀ (by linarith)).trans (by linarith)) le_rfl)) d₂
      rw [e₁, if_neg (by linarith),
        show 2 + (R - 2) - 2 * ((R - t) / 2) = t by ring, max_eq_right (by linarith)]
      exact ⟨rfl, rfl⟩

end Depth

/-- Below the height `5/2` from `1` on, the nested valleys are constant up to the margins. -/
theorem nestLevel_middle (hε : 0 < ε) (hεθ : ε ≤ θ / 3) (hθ : θ ≤ 1 / 4) {d Z : ℝ} (hd : 0 ≤ d)
    (hZ : Z ∈ Icc (1 : ℝ) (5 / 2)) :
    marginClamp θ (nestLevel ε d Z) = marginClamp θ (1 - nestDrop ε d) ∧
      marginClamp θ (nestLevel ε d Z - 2) = marginClamp θ (1 - nestDrop ε d - 2) := by
  simp only [nestLevel, nestDrop]
  split_ifs with h h'
  · rw [min_eq_left hZ.1, max_eq_right zero_le_one]
    exact ⟨rfl, rfl⟩
  · rcases le_or_gt (ε * d) (d - 3 / 2) with h₁ | h₁
    · rw [max_eq_right h₁, show 1 - (d - 3 / 2) = 5 / 2 - d by ring]
      exact ⟨rfl, rfl⟩
    · have h₂ : d < 3 := by nlinarith
      have h₃ : ε * d ≤ θ := by nlinarith
      rw [max_eq_left h₁.le]
      exact marginClamp_between (by linarith) ⟨by linarith, by linarith⟩
        ⟨by linarith, by nlinarith⟩
  · rw [max_eq_left ((min_le_right 1 (Z - 5 / 2)).trans (by linarith [hZ.2])), add_zero]
    refine marginClamp_between (by linarith) ⟨le_max_of_le_left (by linarith),
      max_le (by linarith) (by linarith)⟩ ⟨?_, by nlinarith [le_max_left (ε * d) (d - 3 / 2)]⟩
    have : max (ε * d) (d - 3 / 2) ≤ θ := max_le (by nlinarith) (by linarith)
    linarith

/-- Far from the middle the nested valleys are below their margin. -/
theorem nestLevel_le (hθ : θ ≤ 1 / 4) {d Z : ℝ} (hd : 5 / 2 - θ ≤ d) : nestLevel ε d Z ≤ θ := by
  have : d - 3 / 2 ≤ nestDrop ε d := le_max_right _ _
  simp only [nestLevel]
  split_ifs with h h'
  · linarith [max_le (zero_le_one (α := ℝ)) (min_le_left 1 Z)]
  · linarith
  · linarith

/-- A time of two columns from `0` to `3` in place of one from below to beyond them, the same up to
the margins. -/
theorem exists_squeezedTime (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4) {V : ℝ → ℝ} (V1 : IsPiecewiseAffine V)
    (V2 : StrictMono V) (V3 : ∀ y ≤ 0, V y = y) (V4 : ∀ y, 1 ≤ y → V y = y + 1) :
    ∃ τ : ℝ → ℝ, IsPiecewiseAffine τ ∧ StrictMono τ ∧ Function.Surjective τ ∧ τ 0 = 0 ∧ τ 1 = 3 ∧
      (∀ y ≤ 0, y - 1 ≤ τ y) ∧ ∀ y, marginClamp θ (τ y) = marginClamp θ (columnTime V y) ∧
        marginClamp θ (τ y - 2) = marginClamp θ (columnTime V y - 2) := by
  set c := (1 / 8) / (θ + 1 / 8) with hc
  have hd : 0 < θ + 1 / 8 := by linarith
  have hc₀ : 0 < c := div_pos (by norm_num) hd
  have hc₁ : c < 1 := (div_lt_one hd).2 (by linarith)
  have hcd : c * (θ + 1 / 8) = 1 / 8 := div_mul_cancel₀ _ hd.ne'
  set σ : ℝ → ℝ := fun t => t + c * max 0 (θ - t) - c * max 0 (t - (3 - θ)) with hσ
  have hσm : StrictMono σ := fun t t' h => by
    have h₁ : max 0 (θ - t) - max 0 (θ - t') ≤ t' - t := by grind
    have h₂ : max 0 (t' - (3 - θ)) - max 0 (t - (3 - θ)) ≤ t' - t := by grind
    rcases le_or_gt t θ with ht | ht
    · rcases le_or_gt t' (3 - θ) with ht' | ht'
      · rw [show max 0 (t' - (3 - θ)) = 0 by grind, show max 0 (t - (3 - θ)) = 0 by grind] at *
        simp only [hσ]
        rw [show max 0 (t' - (3 - θ)) = 0 by grind, show max 0 (t - (3 - θ)) = 0 by grind]
        nlinarith
      · simp only [hσ]
        rw [show max 0 (t - (3 - θ)) = 0 by grind, show max 0 (θ - t') = 0 by grind,
          show max 0 (θ - t) = θ - t by grind, show max 0 (t' - (3 - θ)) = t' - (3 - θ) by grind]
        nlinarith
    · simp only [hσ]
      rw [show max 0 (θ - t) = 0 by grind, show max 0 (θ - t') = 0 by grind]
      nlinarith
  have hσp : IsPiecewiseAffine σ :=
    (IsPiecewiseAffine.id.add (((IsPiecewiseAffine.const (0 : ℝ)).max
      ((IsPiecewiseAffine.const θ).sub IsPiecewiseAffine.id)).const_mul c)).sub
      (((IsPiecewiseAffine.const (0 : ℝ)).max
        (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const (3 - θ)))).const_mul c)
  have hσs : Function.Surjective σ := fun y => by
    refine mem_range_of_exists_le_of_exists_ge hσp.continuous
      ⟨min θ ((y - c * θ) / (1 - c)), ?_⟩ ⟨max (3 - θ) ((y - c * (3 - θ)) / (1 - c)), ?_⟩
    · have h₁ := min_le_left θ ((y - c * θ) / (1 - c))
      have h₂ := (le_div_iff₀ (sub_pos.2 hc₁)).1 (min_le_right θ ((y - c * θ) / (1 - c)))
      simp only [hσ]
      rw [max_eq_right (sub_nonneg.2 h₁), max_eq_left (by linarith)]
      linarith
    · have h₁ := le_max_left (3 - θ) ((y - c * (3 - θ)) / (1 - c))
      have h₂ := (div_le_iff₀ (sub_pos.2 hc₁)).1
        (le_max_right (3 - θ) ((y - c * (3 - θ)) / (1 - c)))
      simp only [hσ]
      generalize max (3 - θ) ((y - c * (3 - θ)) / (1 - c)) = M at h₁ h₂ ⊢
      rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.2 h₁)]
      linarith
  have hT := strictMono_columnTime V2
  have hTs : Function.Surjective (columnTime V) := fun w => mem_range_of_exists_le_of_exists_ge
    (isPiecewiseAffine_columnTime V1).continuous
    ⟨min w (-1 / 4), (columnTime_low V3 (min_le_right _ _)).trans_le (min_le_left _ _)⟩
    ⟨max w (5 / 4), by
      rw [columnTime_high V4 (le_max_right _ _)]
      linarith [le_max_left w (5 / 4)]⟩
  refine ⟨fun y => σ (columnTime V y), hσp.comp (isPiecewiseAffine_columnTime V1), hσm.comp hT,
    hσs.comp hTs, ?_, ?_, fun y hy => ?_, fun y => ?_⟩
  · simp only [hσ, columnTime_zero (V3 0 le_rfl)]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · simp only [hσ, columnTime_one ((V4 1 le_rfl).trans (by norm_num))]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  · have h₁ : columnTime V y ≤ -1 / 8 :=
      (hT.monotone hy).trans_eq (columnTime_zero (V3 0 le_rfl))
    have h₂ : y - 1 ≤ columnTime V y := by
      rcases le_or_gt y (-1 / 4) with h | h
      · rw [columnTime_low V3 h]; linarith
      · linarith [(columnTime_low V3 le_rfl).symm.trans_le (hT.monotone h.le)]
    simp only [hσ]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · simp only [hσ, marginClamp]
    generalize columnTime V y = t
    rcases le_or_gt t θ with h | h
    · rw [show max 0 (θ - t) = θ - t by grind, show max 0 (t - (3 - θ)) = 0 by grind]
      have : c * (θ - t) ≤ θ - t := by nlinarith
      have : 0 ≤ c * (θ - t) := by nlinarith
      grind
    · rw [show max 0 (θ - t) = 0 by grind]
      have : c * max 0 (t - (3 - θ)) ≤ max 0 (t - (3 - θ)) := by
        nlinarith [le_max_left 0 (t - (3 - θ))]
      have : 0 ≤ c * max 0 (t - (3 - θ)) := by positivity
      grind

end DefectTQFT

end
