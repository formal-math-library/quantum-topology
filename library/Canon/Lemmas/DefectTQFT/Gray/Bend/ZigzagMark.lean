/-
The picture of a zigzag and those of its two columns.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Marks
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagFrame
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch

/-!
# The pictures of zigzags

A diagram read along the levels of a zigzag on the rectangle `[0, 3] × [0, 7/2]`, upright on the
outer legs or, for the mirrored zigzag, on the middle one, shows a bend beside a straight strip in
its lower and in its upper unit of height, up to widening the column of the bend.

## Main definitions and results

* `DefectTQFT.zigzagMark`, `DefectTQFT.mirrorZigzagMark`, `DefectTQFT.bendWidth`.
* `DefectTQFT.levelMark_congr`: level pictures at points with the same levels up to a margin.
* `DefectTQFT.besideMark_valley_strip`, `DefectTQFT.besideMark_strip_arch`,
  `DefectTQFT.besideMark_strip_valley`, `DefectTQFT.besideMark_arch_strip`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- The diagram along the levels of a zigzag, upright outside the middle leg. -/
def zigzagMark (draw : ℝ → ℝ → Mark L) : (Fin 3 → ℝ) → Mark L :=
  levelMark draw (fun p => zigzagHeight (3 / 2) p.1 (max 0 (min (7 / 2) p.2)))
    {p | p.1 ∉ Ioo 1 2}

/-- The diagram along the levels of a mirrored zigzag, upright on the middle leg. -/
def mirrorZigzagMark (draw : ℝ → ℝ → Mark L) : (Fin 3 → ℝ) → Mark L :=
  levelMark draw (fun p => zigzagHeight (3 / 2) (3 - p.1) (max 0 (min (7 / 2) p.2)))
    {p | p.1 ∈ Icc 1 2}

/-- The column `[0, 1]` of a bend widened to `[0, 2]`, the column `[2, 3]` left in place, up to
the margin `θ`. -/
def bendWidth (θ v : ℝ) : ℝ :=
  v + max 0 (min v ((1 - θ / 2) / (1 + 3 * θ / 2) * (2 + θ - v)))

/-- Level pictures agree at points whose levels agree up to a margin, if they are upright alike
strictly inside. -/
theorem levelMark_congr {draw : ℝ → ℝ → Mark L} {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hclamp : ∀ x v, draw x (marginClamp θ v) = draw x v)
    (hrev : ∀ x, (draw x θ).reverseLine = draw x θ ∧
      (draw x (1 - θ)).reverseLine = draw x (1 - θ))
    {r r' : ℝ × ℝ → ℝ} {up up' : Set (ℝ × ℝ)} {q q' : Fin 3 → ℝ}
    (hx : ∀ v, draw (q 0) v = draw (q' 0) v)
    (hl : marginClamp θ (r (q 1, q 2)) = marginClamp θ (r' (q' 1, q' 2)))
    (hup : marginClamp θ (r (q 1, q 2)) ∈ Ioo θ (1 - θ) →
      ((q 1, q 2) ∈ up ↔ (q' 1, q' 2) ∈ up')) :
    levelMark draw r up q = levelMark draw r' up' q' := by
  simp only [levelMark]
  rw [← hclamp (q 0), hx, ← hclamp (q' 0) (r' _), ← hl]
  by_cases h : marginClamp θ (r (q 1, q 2)) ∈ Ioo θ (1 - θ)
  · by_cases hq : (q 1, q 2) ∈ up
    · rw [if_pos hq, if_pos ((hup h).1 hq)]
    · rw [if_neg hq, if_neg (mt (hup h).2 hq)]
  · have he : marginClamp θ (r (q 1, q 2)) = θ ∨ marginClamp θ (r (q 1, q 2)) = 1 - θ := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · exact .inl (le_antisymm h (le_max_left _ _))
      · exact .inr (le_antisymm (max_le (by linarith) (min_le_left _ _)) h)
    have key : (draw (q' 0) (marginClamp θ (r (q 1, q 2)))).reverseLine =
        draw (q' 0) (marginClamp θ (r (q 1, q 2))) := by
      rcases he with e | e <;> rw [e]
      exacts [(hrev _).1, (hrev _).2]
    simp only [key, ite_self]

section Width

variable {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4)
include hθ hθ₁

/-- The four pieces of the widening. -/
theorem bendWidth_cases (v : ℝ) :
    (v ≤ 0 → bendWidth θ v = v) ∧ (v ∈ Icc 0 (1 - θ / 2) → bendWidth θ v = 2 * v) ∧
      (2 + θ ≤ v → bendWidth θ v = v) ∧
      (v ∈ Icc (1 - θ / 2) (2 + θ) → bendWidth θ v ∈ Icc (2 - θ) (2 + θ)) := by
  set s := (1 - θ / 2) / (1 + 3 * θ / 2) with hs
  have hd : (0 : ℝ) < 1 + 3 * θ / 2 := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hd
  have hs1 : s * (1 + 3 * θ / 2) = 1 - θ / 2 := div_mul_cancel₀ _ hd.ne'
  have hlt : s < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [bendWidth, ← hs]
  · rw [max_eq_left ((min_le_left _ _).trans h), add_zero]
  · rw [min_eq_left (by nlinarith [h.1, h.2]), max_eq_right h.1]
    ring
  · rw [max_eq_left ((min_le_right _ _).trans (by nlinarith)), add_zero]
  · rw [min_eq_right (by nlinarith [h.1, h.2]), max_eq_right (by nlinarith [h.1, h.2])]
    constructor <;> nlinarith [h.1, h.2]

/-- The widening increases. -/
theorem strictMono_bendWidth : StrictMono (bendWidth θ) := by
  intro v v' h
  set s := (1 - θ / 2) / (1 + 3 * θ / 2) with hs
  have hd : (0 : ℝ) < 1 + 3 * θ / 2 := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hd
  have hlt : s < 1 := (div_lt_one hd).2 (by linarith)
  have key : s * (2 + θ - v) - s * (2 + θ - v') < v' - v := by nlinarith
  simp only [bendWidth, ← hs]
  grind

omit hθ hθ₁ in
/-- The widening is piecewise affine. -/
theorem isPiecewiseAffine_bendWidth (θ : ℝ) : IsPiecewiseAffine (bendWidth θ) :=
  IsPiecewiseAffine.id.add ((IsPiecewiseAffine.const 0).max (IsPiecewiseAffine.id.min
    (((IsPiecewiseAffine.const (2 + θ)).sub IsPiecewiseAffine.id).const_mul
      ((1 - θ / 2) / (1 + 3 * θ / 2)))))

variable {v b : ℝ}

/-- Below, the column of a bend shows the levels of a valley. -/
theorem zigzagHeight_valley (hb : b ∈ Icc (0 : ℝ) 1) (hv : v ≤ 3 / 2) :
    marginClamp θ (b - |2 * v - 1|) = marginClamp θ (zigzagHeight (3 / 2) (bendWidth θ v) b) ∧
      (marginClamp θ (b - |2 * v - 1|) ∈ Ioo θ (1 - θ) →
        v ∈ Ioo (0 : ℝ) 1 ∧ bendWidth θ v = 2 * v) := by
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := bendWidth_cases hθ hθ₁ v
  have hL : zigzagLevel (3 / 2) b = b := by simp only [zigzagLevel]; grind
  simp only [marginClamp, zigzagHeight, hL, mem_Icc, mem_Ioo] at *
  set W := bendWidth θ v
  rcases le_or_gt v 0 with h | h
  · rw [c1 h] at *; grind
  rcases le_or_gt v (1 - θ / 2) with h' | h'
  · rw [c2 ⟨h.le, h'⟩] at *; grind
  · obtain ⟨c5, c6⟩ := c4 ⟨h'.le, by linarith⟩
    grind

/-- Below, the straight column shows its own levels. -/
theorem zigzagHeight_strip_below (hb : b ∈ Icc (0 : ℝ) 1) (hv : 3 / 2 ≤ v) :
    marginClamp θ (v - 2) = marginClamp θ (zigzagHeight (3 / 2) (bendWidth θ v) b) ∧
      (marginClamp θ (v - 2) ∈ Ioo θ (1 - θ) → v ∈ Ioo (2 : ℝ) 3 ∧ bendWidth θ v = v) := by
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := bendWidth_cases hθ hθ₁ v
  have hL : zigzagLevel (3 / 2) b = b := by simp only [zigzagLevel]; grind
  simp only [marginClamp, zigzagHeight, hL, mem_Icc, mem_Ioo] at *
  set W := bendWidth θ v
  rcases le_or_gt (2 + θ) v with h | h
  · rw [c3 h] at *; grind
  · obtain ⟨c5, c6⟩ := c4 ⟨by linarith, h.le⟩
    grind

/-- Above, the column of a bend shows the levels of an arch. -/
theorem zigzagHeight_arch (hb : b ∈ Icc (0 : ℝ) 1) (hv : v ≤ 3 / 2) :
    marginClamp θ (|2 * v - 1| + b) =
        marginClamp θ (zigzagHeight (3 / 2) (3 - bendWidth θ v) (5 / 2 + b)) ∧
      (marginClamp θ (|2 * v - 1| + b) ∈ Ioo θ (1 - θ) →
        v ∈ Ioo (0 : ℝ) 1 ∧ bendWidth θ v = 2 * v) := by
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := bendWidth_cases hθ hθ₁ v
  have hL : zigzagLevel (3 / 2) (5 / 2 + b) = 1 + b := by simp only [zigzagLevel]; grind
  simp only [marginClamp, zigzagHeight, hL, mem_Icc, mem_Ioo] at *
  set W := bendWidth θ v
  rcases le_or_gt v 0 with h | h
  · rw [c1 h] at *; grind
  rcases le_or_gt v (1 - θ / 2) with h' | h'
  · rw [c2 ⟨h.le, h'⟩] at *; grind
  · obtain ⟨c5, c6⟩ := c4 ⟨h'.le, by linarith⟩
    grind

/-- Above, the straight column shows its own levels. -/
theorem zigzagHeight_strip_above (hb : b ∈ Icc (0 : ℝ) 1) (hv : 3 / 2 ≤ v) :
    marginClamp θ (3 - v) =
        marginClamp θ (zigzagHeight (3 / 2) (3 - bendWidth θ v) (5 / 2 + b)) ∧
      (marginClamp θ (3 - v) ∈ Ioo θ (1 - θ) → v ∈ Ioo (2 : ℝ) 3 ∧ bendWidth θ v = v) := by
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := bendWidth_cases hθ hθ₁ v
  have hL : zigzagLevel (3 / 2) (5 / 2 + b) = 1 + b := by simp only [zigzagLevel]; grind
  simp only [marginClamp, zigzagHeight, hL, mem_Icc, mem_Ioo] at *
  set W := bendWidth θ v
  rcases le_or_gt (2 + θ) v with h | h
  · rw [c3 h] at *; grind
  · obtain ⟨c5, c6⟩ := c4 ⟨by linarith, h.le⟩
    grind

end Width

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} {X : FoldedSequence f g} {θ : ℝ}

/-- A margin of a diagram does not see the clamp, and its two levels show no lines. -/
theorem drawing_margin_plain (hX : StepSequence.HasMargin FoldedLabel.glyph θ X)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    (∀ x v, X.drawing FoldedLabel.glyph x (marginClamp θ v) = X.drawing FoldedLabel.glyph x v) ∧
      ∀ x, (X.drawing FoldedLabel.glyph x θ).reverseLine = X.drawing FoldedLabel.glyph x θ ∧
        (X.drawing FoldedLabel.glyph x (1 - θ)).reverseLine =
          X.drawing FoldedLabel.glyph x (1 - θ) := by
  have hc : ∀ x v, X.drawing FoldedLabel.glyph x (marginClamp θ v) =
      X.drawing FoldedLabel.glyph x v := fun x v => by
    rw [hX x, hX x v]
    congr 1
    simp only [marginClamp]; grind
  refine ⟨hc, fun x => ?_⟩
  have h0 : marginClamp θ 0 = θ := by simp only [marginClamp]; grind
  have h1 : marginClamp θ 1 = 1 - θ := by simp only [marginClamp]; grind
  refine ⟨?_, ?_⟩
  · rw [← h0, hc, X.drawing_of_nonpos FoldedLabel.glyph le_rfl, SurfaceWord.reverseLine_drawing_eq]
  · rw [← h1, hc, X.drawing_of_one_le FoldedLabel.glyph le_rfl, SurfaceWord.reverseLine_drawing_eq]

/-- The product of a diagram is the diagram at the level of the middle coordinate, upright. -/
theorem productMark_eq_levelMark :
    productMark FoldedLabel.glyph X = levelMark (X.drawing FoldedLabel.glyph) Prod.fst univ :=
  funext fun q => by simp [productMark, levelMark]

/-- The product of a dagger is the diagram at the mirrored level, reversed. -/
theorem productMark_dagger_eq_levelMark :
    productMark FoldedLabel.glyph (FoldedSequence.dagger X) =
      levelMark (X.drawing FoldedLabel.glyph) (fun p => 1 - p.1) ∅ := funext fun q => by
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  simp only [productMark, levelMark, mem_empty_iff_false, if_false, StepSequence.drawing,
    FoldedSequence.drawingAt_dagger (fun s => FoldedLabel.glyph_dagger s), hd]
  congr 2
  ring

variable (hX : StepSequence.HasMargin FoldedLabel.glyph θ X) (hθ₀ : 0 < θ) (hθ : θ ≤ 1 / 4)
include hX hθ₀ hθ

/-- A valley low and a strip high are the bottom of a zigzag. -/
theorem besideMark_valley_strip (r : Fin 3 → ℝ) :
    besideMark 1 0 (coevMark X) (productMark FoldedLabel.glyph X) r =
      zigzagMark (X.drawing FoldedLabel.glyph) ![r 0, bendWidth θ (r 1), bendRise (r 2)] := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX hθ₀.le (by linarith)
  have hb : bendRise (r 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hZ : max 0 (min (7 / 2) (bendRise (r 2))) = bendRise (r 2) := by
    rw [min_eq_right (by linarith [hb.2]), max_eq_right hb.1]
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add]
  split_ifs with h
  · obtain ⟨e, k⟩ := zigzagHeight_strip_below hθ₀ hθ hb h
    rw [productMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [hZ] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa using hm)
      simp [hw, h2.le]
  · obtain ⟨e, k⟩ := zigzagHeight_valley hθ₀ hθ hb (not_le.1 h).le
    rw [coevMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [valleyLevel, hZ] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa [valleyLevel] using hm)
      simp [hw]
      constructor <;> intro <;> grind

/-- A strip low and an arch high are the top of a zigzag. -/
theorem besideMark_strip_arch (r : Fin 3 → ℝ) :
    besideMark 1 0 (productMark FoldedLabel.glyph X) (evMark X) r =
      zigzagMark (X.drawing FoldedLabel.glyph)
        ![r 0, 3 - bendWidth θ (3 - r 1), 5 / 2 + bendRise (r 2)] := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX hθ₀.le (by linarith)
  have hb : bendRise (r 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hZ : max 0 (min (7 / 2) (5 / 2 + bendRise (r 2))) = 5 / 2 + bendRise (r 2) := by
    rw [min_eq_right (by linarith [hb.2]), max_eq_right (by linarith [hb.1])]
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add]
  split_ifs with h
  · obtain ⟨e, k⟩ := zigzagHeight_arch hθ₀ hθ hb (v := 3 - r 1) (by linarith)
    have ha : |2 * (r 1 - 2) - 1| = |2 * (3 - r 1) - 1| := by
      rw [← abs_neg]; ring_nf
    rw [evMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [archLevel, hZ, ha] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa [archLevel, ha] using hm)
      simp [hw]
      constructor <;> intro <;> grind
  · obtain ⟨e, k⟩ := zigzagHeight_strip_above hθ₀ hθ hb (v := 3 - r 1) (by linarith)
    rw [sub_sub_cancel] at e k
    rw [productMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [hZ] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa using hm)
      simp [hw]
      intro; linarith

/-- A mirrored strip low and a valley high are the bottom of a mirrored zigzag. -/
theorem besideMark_strip_valley (r : Fin 3 → ℝ) :
    besideMark 1 0 (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) (coevMark X) r =
      mirrorZigzagMark (X.drawing FoldedLabel.glyph)
        ![r 0, 3 - bendWidth θ (3 - r 1), bendRise (r 2)] := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX hθ₀.le (by linarith)
  have hb : bendRise (r 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hZ : max 0 (min (7 / 2) (bendRise (r 2))) = bendRise (r 2) := by
    rw [min_eq_right (by linarith [hb.2]), max_eq_right hb.1]
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add]
  split_ifs with h
  · obtain ⟨e, k⟩ := zigzagHeight_valley hθ₀ hθ hb (v := 3 - r 1) (by linarith)
    have ha : |2 * (r 1 - 2) - 1| = |2 * (3 - r 1) - 1| := by
      rw [← abs_neg]; ring_nf
    rw [coevMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [valleyLevel, hZ, ha] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa [valleyLevel, ha] using hm)
      simp [hw]
      exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩
  · obtain ⟨e, k⟩ := zigzagHeight_strip_below hθ₀ hθ hb (v := 3 - r 1) (by linarith)
    rw [show 3 - r 1 - 2 = 1 - r 1 by ring] at e k
    rw [productMark_dagger_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [hZ] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa using hm)
      simp [hw]
      intro; linarith

/-- An arch low and a mirrored strip high are the top of a mirrored zigzag. -/
theorem besideMark_arch_strip (r : Fin 3 → ℝ) :
    besideMark 1 0 (evMark X) (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) r =
      mirrorZigzagMark (X.drawing FoldedLabel.glyph)
        ![r 0, bendWidth θ (r 1), 5 / 2 + bendRise (r 2)] := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX hθ₀.le (by linarith)
  have hb : bendRise (r 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hZ : max 0 (min (7 / 2) (5 / 2 + bendRise (r 2))) = 5 / 2 + bendRise (r 2) := by
    rw [min_eq_right (by linarith [hb.2]), max_eq_right (by linarith [hb.1])]
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add]
  split_ifs with h
  · obtain ⟨e, k⟩ := zigzagHeight_strip_above hθ₀ hθ hb h
    rw [productMark_dagger_eq_levelMark]
    have e' : (1 : ℝ) - (r 1 - 2) = 3 - r 1 := by ring
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [hZ, e'] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa [e'] using hm)
      simp [hw]
      intro; linarith
  · obtain ⟨e, k⟩ := zigzagHeight_arch hθ₀ hθ hb (not_le.1 h).le
    rw [evMark_eq_levelMark]
    refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [archLevel, hZ] using e
    · obtain ⟨⟨h2, h3⟩, hw⟩ := k (by simpa [archLevel] using hm)
      simp [hw]
      exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩

end DefectTQFT

end
