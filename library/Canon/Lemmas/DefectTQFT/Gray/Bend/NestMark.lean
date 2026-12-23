/-
The picture of nested valleys.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.NestLevels
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagMark
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns

/-!
# The picture of nested valleys

Two diagrams in columns, read along the levels of nested valleys, show below the height `1` the
valley of the second one spread over five columns, from `5/2` on the valley of the first one
between the second and its dagger, and along the depth of a time of two columns the valley of the
composite.

## Main definitions and results

* `DefectTQFT.nestMark`, `DefectTQFT.nestMark_properties`.
* `DefectTQFT.nestMark_low`, `DefectTQFT.nestMark_high`, `DefectTQFT.nestMark_nestDepth`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g h : SurfaceWord A.data a b} {θ ε η : ℝ}

/-- Two diagrams in columns read along the levels of nested valleys around the middle of five
columns, upright up to the middle. -/
def nestMark (ε : ℝ) (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    (Fin 3 → ℝ) → Mark D.Label :=
  levelMark (StepSequence.columns FoldedLabel.glyph X Y)
    (fun p => nestLevel ε |p.1 - 5 / 2| p.2) {p | p.1 ≤ 5 / 2}

/-- A diagram followed by its dagger, drawn along the level of a valley. -/
theorem drawing_dagger_comp_level (X : FoldedSequence f g) (x y : ℝ) :
    (StepSequence.comp (FoldedSequence.dagger X) X).drawing FoldedLabel.glyph x y =
      if y ≤ 1 / 2 then X.drawing FoldedLabel.glyph x (1 - |2 * y - 1|)
      else (X.drawing FoldedLabel.glyph x (1 - |2 * y - 1|)).reverseLine := by
  rw [drawing_dagger_comp]
  rcases lt_trichotomy y (1 / 2) with h | rfl | h
  · rw [if_pos h, if_pos h.le, abs_of_nonpos (by linarith)]
    ring_nf
  · rw [if_neg (lt_irrefl _), if_pos le_rfl]
    norm_num [X.drawing_of_one_le FoldedLabel.glyph le_rfl, SurfaceWord.reverseLine_drawing_eq]
  · rw [if_neg h.not_gt, if_neg h.not_ge, abs_of_pos (by linarith)]
    ring_nf

variable {X : FoldedSequence f g} {Y : FoldedSequence g h}
  (hX : StepSequence.HasMargin FoldedLabel.glyph θ X)
  (hY : StepSequence.HasMargin FoldedLabel.glyph θ Y) (hθ₀ : 0 < θ) (hθ : θ ≤ 1 / 4)
include hX hY hθ₀ hθ

/-- Columns only see the level up to the margins of both. -/
theorem columns_congr {x v v' : ℝ} (e : marginClamp θ v = marginClamp θ v')
    (e' : marginClamp θ (v - 2) = marginClamp θ (v' - 2)) :
    StepSequence.columns FoldedLabel.glyph X Y x v =
      StepSequence.columns FoldedLabel.glyph X Y x v' := by
  have hXc := (drawing_margin_plain hX hθ₀.le (by linarith)).1 x
  have hYc := (drawing_margin_plain hY hθ₀.le (by linarith)).1 x
  simp only [StepSequence.columns]
  have mix : ∀ {w w' : ℝ}, 3 / 2 ≤ w → w' < 3 / 2 → marginClamp θ w = marginClamp θ w' →
      marginClamp θ (w - 2) = marginClamp θ (w' - 2) →
      X.drawing FoldedLabel.glyph x (w - 2) = Y.drawing FoldedLabel.glyph x w' :=
    fun {w w'} h h' e e' => by
    have hX₀ : X.drawing FoldedLabel.glyph x (w - 2) = g.drawing x := by
      rw [← hXc, e', marginClamp_eq_low (by linarith : w' - 2 ≤ θ),
        ← marginClamp_eq_low (θ := θ) (v := 0) hθ₀.le, hXc,
        X.drawing_of_nonpos FoldedLabel.glyph le_rfl]
    have hY₁ : Y.drawing FoldedLabel.glyph x w' = g.drawing x := by
      rw [← hYc w', ← e, marginClamp_eq_high hθ (by linarith : 1 - θ ≤ w),
        ← marginClamp_eq_high (v := 1) hθ (by linarith : 1 - θ ≤ 1), hYc,
        Y.drawing_of_one_le FoldedLabel.glyph le_rfl]
    rw [hX₀, hY₁]
  split_ifs with h h'
  · rw [← hXc, e', hXc]
  · exact mix h (not_le.1 h') e e'
  · exact (mix (by assumption) (not_le.1 h) e.symm e'.symm).symm
  · rw [← hYc, e, hYc]

/-- Below the margin the columns show their last word. -/
theorem columns_of_le {x v : ℝ} (hv : v ≤ θ) :
    StepSequence.columns FoldedLabel.glyph X Y x v = h.drawing x := by
  refine (columns_congr hX hY hθ₀ hθ (x := x) (v' := 0) ?_ ?_).trans ?_
  · rw [marginClamp_eq_low hv, marginClamp_eq_low hθ₀.le]
  · rw [marginClamp_eq_low (by linarith), marginClamp_eq_low (by linarith)]
  · rw [StepSequence.columns, if_neg (by norm_num)]
    exact Y.drawing_of_nonpos FoldedLabel.glyph le_rfl x

omit hX hY hθ₀ hθ in
/-- A nested picture at a point. -/
theorem nestMark_apply (x v Z : ℝ) :
    nestMark ε X Y ![x, v, Z] =
      if v ≤ 5 / 2 then StepSequence.columns FoldedLabel.glyph X Y x (nestLevel ε |v - 5 / 2| Z)
      else (StepSequence.columns FoldedLabel.glyph X Y x
        (nestLevel ε |v - 5 / 2| Z)).reverseLine := by
  by_cases h : v ≤ 5 / 2 <;> simp [nestMark, levelMark, h]

/-- Below the margin a nested picture shows its last word. -/
theorem nestMark_of_le {x v Z : ℝ} (hv : nestLevel ε |v - 5 / 2| Z ≤ θ) :
    nestMark ε X Y ![x, v, Z] = h.drawing x := by
  rw [nestMark_apply, columns_of_le hX hY hθ₀ hθ hv, SurfaceWord.reverseLine_drawing_eq, ite_self]

/-- A nested picture only sees the levels up to the margins. -/
theorem nestMark_congr {x v v' Z Z' : ℝ} (hup : v ≤ 5 / 2 ↔ v' ≤ 5 / 2)
    (e : marginClamp θ (nestLevel ε |v - 5 / 2| Z) = marginClamp θ (nestLevel ε |v' - 5 / 2| Z'))
    (e' : marginClamp θ (nestLevel ε |v - 5 / 2| Z - 2) =
      marginClamp θ (nestLevel ε |v' - 5 / 2| Z' - 2)) :
    nestMark ε X Y ![x, v, Z] = nestMark ε X Y ![x, v', Z'] := by
  rw [nestMark_apply, nestMark_apply, columns_congr hX hY hθ₀ hθ e e']
  simp only [hup]

variable (hε : 0 < ε) (hεθ : ε ≤ θ / 3)
include hε hεθ

/-- A nested picture only sees the nearest middle coordinate of five columns, does not see the
margins across, shows bulks beyond them and is constant beyond the two balls it stacks. -/
theorem nestMark_properties :
    (∀ x v Z, nestMark ε X Y ![x, max 0 (min 5 v), Z] = nestMark ε X Y ![x, v, Z]) ∧
    (∀ η ≤ θ, ∀ x x' v Z, marginClamp η x = marginClamp η x' →
      nestMark ε X Y ![x, v, Z] = nestMark ε X Y ![x', v, Z]) ∧
    (∀ x v Z, x ≤ 0 → nestMark ε X Y ![x, v, Z] = .bulk b) ∧
    (∀ x v Z, 1 ≤ x → nestMark ε X Y ![x, v, Z] = .bulk a) ∧
    (∀ x v Z, Z ≤ 5 / 2 → nestMark ε X Y ![x, v, max 0 (min 1 Z)] = nestMark ε X Y ![x, v, Z]) ∧
    ∀ x v Z, -3 / 2 ≤ Z → nestMark ε X Y ![x, v, 5 / 2 + max 0 (min 1 Z)] =
      nestMark ε X Y ![x, v, 5 / 2 + Z] := by
  have middle : ∀ x v Z Z', Z ∈ Icc (1 : ℝ) (5 / 2) → Z' ∈ Icc (1 : ℝ) (5 / 2) →
      nestMark ε X Y ![x, v, Z] = nestMark ε X Y ![x, v, Z'] := fun x v Z Z' hZ hZ' => by
    obtain ⟨a₁, a₂⟩ := nestLevel_middle (θ := θ) hε hεθ hθ (abs_nonneg (v - 5 / 2)) hZ
    obtain ⟨b₁, b₂⟩ := nestLevel_middle (θ := θ) hε hεθ hθ (abs_nonneg (v - 5 / 2)) hZ'
    exact nestMark_congr hX hY hθ₀ hθ Iff.rfl (a₁.trans b₁.symm) (a₂.trans b₂.symm)
  refine ⟨fun x v Z => ?_, fun η hη x x' v Z e => ?_, fun x v Z hx => ?_, fun x v Z hx => ?_,
    fun x v Z hZ => ?_, fun x v Z hZ => ?_⟩
  · by_cases hv : v ∈ Icc (0 : ℝ) 5
    · rw [min_eq_right hv.2, max_eq_right hv.1]
    · have h₁ : 5 / 2 - θ ≤ |v - 5 / 2| := by simp only [mem_Icc] at hv; grind
      have h₂ : 5 / 2 - θ ≤ |max 0 (min 5 v) - 5 / 2| := by simp only [mem_Icc] at hv; grind
      rw [nestMark_of_le hX hY hθ₀ hθ (nestLevel_le hθ h₁),
        nestMark_of_le hX hY hθ₀ hθ (nestLevel_le hθ h₂)]
  · have hx : marginClamp θ x = marginClamp θ x' := by
      simp only [marginClamp] at e ⊢; grind
    have key : ∀ w, StepSequence.columns FoldedLabel.glyph X Y x w =
        StepSequence.columns FoldedLabel.glyph X Y x' w := fun w => by
      simp only [StepSequence.columns]
      rw [hX x, hX x', hY x, hY x', hx]
    simp only [nestMark_apply, key]
  · have key : ∀ w, StepSequence.columns FoldedLabel.glyph X Y x w = .bulk b := fun w => by
      simp only [StepSequence.columns, StepSequence.drawing,
        (X.drawingAt_outside FoldedLabel.glyph _ x).2 hx,
        (Y.drawingAt_outside FoldedLabel.glyph _ x).2 hx, ite_self]
    simp [nestMark_apply, key, Mark.reverseLine]
  · have key : ∀ w, StepSequence.columns FoldedLabel.glyph X Y x w = .bulk a := fun w => by
      simp only [StepSequence.columns, StepSequence.drawing,
        (X.drawingAt_outside FoldedLabel.glyph _ x).1 hx,
        (Y.drawingAt_outside FoldedLabel.glyph _ x).1 hx, ite_self]
    simp [nestMark_apply, key, Mark.reverseLine]
  · rcases lt_or_ge Z 1 with h₁ | h₁
    · have e : nestLevel ε |v - 5 / 2| (max 0 (min 1 Z)) = nestLevel ε |v - 5 / 2| Z := by
        simp only [nestLevel]; grind
      simp only [nestMark_apply, e]
    · rw [min_eq_left h₁, max_eq_right zero_le_one]
      exact middle x v 1 Z ⟨le_rfl, by norm_num⟩ ⟨h₁, hZ⟩
  · rcases lt_or_ge Z 0 with h₁ | h₁
    · rw [max_eq_left ((min_le_right _ _).trans h₁.le), add_zero]
      exact middle x v (5 / 2) _ ⟨by norm_num, le_rfl⟩ ⟨by linarith, by linarith⟩
    · have e : nestLevel ε |v - 5 / 2| (5 / 2 + max 0 (min 1 Z)) =
          nestLevel ε |v - 5 / 2| (5 / 2 + Z) := by
        simp only [nestLevel]; grind
      simp only [nestMark_apply, e]

omit hX hY hθ₀ hθ hεθ in
/-- The valley of the second diagram, spread over five columns, is a nested picture below `1`. -/
theorem nestMark_low (hε₁ : ε < 1) (r : Fin 3 → ℝ) :
    nestMark ε X Y ![r 0, 5 / 2 + oddExt (nestWidth ε) (2 * r 1 - 1),
      max 0 (min 1 (innerCoord (r 2)))] = coevMark Y r := by
  have hm := strictMono_nestWidth hε
  have h0 : nestWidth ε 0 = 0 := by norm_num [nestWidth]
  rw [nestMark_apply, add_sub_cancel_left, abs_oddExt hm h0]
  have hb : max 0 (min 1 (innerCoord (r 2))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have e : nestLevel ε (nestWidth ε |2 * r 1 - 1|) (max 0 (min 1 (innerCoord (r 2)))) =
      innerClamp r 2 - |2 * r 1 - 1| := by
    rw [nestLevel, if_pos (by linarith), nestDrop_nestWidth hε]
    simp only [innerClamp]
    grind
  have hlt : innerClamp r 2 - |2 * r 1 - 1| < 3 / 2 := by
    simp only [innerClamp]
    linarith [abs_nonneg (2 * r 1 - 1)]
  simp only [e, StepSequence.columns, if_neg (not_le.2 hlt)]
  have hup : 5 / 2 + oddExt (nestWidth ε) (2 * r 1 - 1) ≤ 5 / 2 ↔ r 1 ≤ 1 / 2 := by
    rw [add_le_iff_nonpos_right, oddExt_nonpos_iff hm h0]
    constructor <;> intro <;> linarith
  simp only [hup]
  rfl

omit hX hY hθ₀ hθ hε hεθ in
/-- The valley of the first diagram between the second one and its dagger is a nested picture from
`5/2` on. -/
theorem nestMark_high (r : Fin 3 → ℝ) :
    nestMark ε X Y ![r 0, r 1, 5 / 2 + max 0 (min 1 (innerCoord (r 2)))] =
      besideMark 1 1 (besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X))
        (productMark FoldedLabel.glyph (FoldedSequence.dagger Y)) r := by
  set l := max 0 (min 1 (innerCoord (r 2))) with hl
  have hl₀ : 0 ≤ l := le_max_left _ _
  have hl₁ : l ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [nestMark_apply, nestLevel, if_neg (show ¬5 / 2 + l < 5 / 2 by linarith), add_sub_cancel_left,
    min_eq_right hl₁, max_eq_right hl₀]
  simp only [besideMark, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
  have rev := fun (w : SurfaceWord A.data a b) => SurfaceWord.reverseLine_drawing_eq w (r 0)
  rcases le_or_gt (2 + 3 / 2) (r 1) with h₁ | h₁
  · rw [if_pos h₁, abs_of_nonneg (show 0 ≤ r 1 - 5 / 2 by linarith),
      if_neg (show ¬r 1 ≤ 5 / 2 by linarith), if_pos (show 1 ≤ r 1 - 5 / 2 by linarith),
      productMark_dagger_eq_levelMark]
    have e : (r - Pi.single 1 (2 + 2) : Fin 3 → ℝ) 1 = r 1 - 4 := by simp; norm_num
    simp only [levelMark, mem_empty_iff_false, if_false, e, StepSequence.columns]
    rw [show (r - Pi.single 1 (2 + 2) : Fin 3 → ℝ) 0 = r 0 by simp]
    split_ifs with h₂
    · rw [X.drawing_of_nonpos FoldedLabel.glyph (by linarith),
        Y.drawing_of_one_le FoldedLabel.glyph (by linarith)]
    · rw [show 5 / 2 - (r 1 - 5 / 2) = 1 - (r 1 - 4) by ring]
  rw [if_neg (not_le.2 h₁)]
  rcases le_or_gt (3 / 2) (r 1) with h₂ | h₂
  · rw [if_pos h₂]
    have e0 : (r - Pi.single 1 (2 : ℝ) : Fin 3 → ℝ) 0 = r 0 := by simp
    have e1 : (r - Pi.single 1 (2 : ℝ) : Fin 3 → ℝ) 1 = r 1 - 2 := by simp
    have e2 : innerClamp (r - Pi.single 1 (2 : ℝ) : Fin 3 → ℝ) 2 = l := by
      simp [innerClamp, hl]
    have ed : |2 * (r 1 - 2) - 1| = 2 * |r 1 - 5 / 2| := by grind
    have hup : r 1 - 2 ≤ 1 / 2 ↔ r 1 ≤ 5 / 2 := by constructor <;> intro <;> linarith
    simp only [coevMark, valleyMark, e0, e1, e2, ed, hup]
    have hd : |r 1 - 5 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rcases hd.eq_or_lt with hd₁ | hd₁
    · rw [if_pos hd₁.ge, hd₁, X.drawing_of_nonpos FoldedLabel.glyph
          (show l - 2 * 1 ≤ 0 by linarith), StepSequence.columns,
        X.drawing_of_nonpos FoldedLabel.glyph (show (5 / 2 - 1 - 2 : ℝ) ≤ 0 by norm_num),
        if_pos (show (3 / 2 : ℝ) ≤ 5 / 2 - 1 by norm_num)]
    · rw [if_neg (not_le.2 hd₁), StepSequence.columns, if_pos (le_max_left _ _)]
      rcases le_total (3 / 2) (2 + l - 2 * |r 1 - 5 / 2|) with h₃ | h₃
      · rw [max_eq_right h₃, show 2 + l - 2 * |r 1 - 5 / 2| - 2 = l - 2 * |r 1 - 5 / 2| by ring]
      · rw [max_eq_left h₃, X.drawing_of_nonpos FoldedLabel.glyph (by norm_num),
          X.drawing_of_nonpos FoldedLabel.glyph (by linarith)]
  · rw [if_neg (not_le.2 h₂), if_pos (show r 1 ≤ 5 / 2 by linarith),
      abs_of_neg (show r 1 - 5 / 2 < 0 by linarith),
      if_pos (show 1 ≤ -(r 1 - 5 / 2) by linarith),
      StepSequence.columns, if_neg (by linarith)]
    simp [productMark]

/-- Along the depth of a time of two columns that reads a composite, a nested picture shows the
valley of the composite. -/
theorem nestMark_nestDepth {τ : ℝ → ℝ} (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ 1 = 3)
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hητ : τ (2 * η) ≤ θ)
    (hdraw : ∀ x y, (StepSequence.comp X Y).drawing FoldedLabel.glyph x y =
      StepSequence.columns FoldedLabel.glyph X Y x (τ y))
    {l u Z : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hiff : Z < 5 / 2 ↔ τ l < 2)
    (hlo : τ l < 2 → max 0 (min 1 Z) = min (τ l) 1)
    (hhi : 2 ≤ τ l → max 0 (min 1 (Z - 5 / 2)) = τ l - 2) (x : ℝ) :
    nestMark ε X Y ![x, 5 / 2 + oddExt (fun e => nestDepth ε η τ (l, e)) (2 * u - 1), Z] =
      if u ≤ 1 / 2 then
        (StepSequence.comp X Y).drawing FoldedLabel.glyph x (l - |2 * u - 1|)
      else ((StepSequence.comp X Y).drawing FoldedLabel.glyph x (l - |2 * u - 1|)).reverseLine := by
  have hm := strictMono_nestDepth (η := η) hε hη hτ l
  have h00 := nestDepth_zero (τ := τ) hε hη hη₁ l
  obtain ⟨e, e'⟩ := nestLevel_nestDepth (θ := θ) hε hη hτ h0 h1 hεθ hθ hητ hl
    (abs_nonneg (2 * u - 1)) hiff hlo hhi
  rw [nestMark_apply, add_sub_cancel_left, abs_oddExt hm h00]
  have hup : 5 / 2 + oddExt (fun e => nestDepth ε η τ (l, e)) (2 * u - 1) ≤ 5 / 2 ↔ u ≤ 1 / 2 := by
    rw [add_le_iff_nonpos_right, oddExt_nonpos_iff hm h00]
    constructor <;> intro <;> linarith
  simp only [hup, hdraw, columns_congr hX hY hθ₀ hθ e e']

end DefectTQFT

end
