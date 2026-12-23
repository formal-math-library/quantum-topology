import Canon.Lemmas.DefectTQFT.Gray.Bend.Marks
import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnOver
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns
import Canon.Lemmas.DefectTQFT.Gray.ZigzagHeight

/-!
# The zigzag picture of the mate

The mate of the 3-morphisms from `X` to `Y` is drawn in the box `[0, 1] × [0, 3] × [0, 5]`: the
dagger of `Y` and a valley of `X` at the bottom, three strips with the sphere of `X` and `Y` as a
hole in the middle, an arch of `Y` and the dagger of `X` at the top.  The three legs are the levels
of a zigzag with a middle layer of height `3`; the strips are squeezed onto adjacent legs.

## Main definitions and results

* `DefectTQFT.gapSqueeze`, `DefectTQFT.bendSqueeze`, `DefectTQFT.bendSqueezeTop`.
* `DefectTQFT.mateMark`: the picture, and `DefectTQFT.mateMark_clamp`.
* `DefectTQFT.slotCoord`, `DefectTQFT.exists_mateSlot`: the place of the hole in the box.
* `DefectTQFT.mateMark_bottom`, `DefectTQFT.mateMark_middle`, `DefectTQFT.mateMark_top`: its three
  layers in columns.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

variable {η : ℝ}

/-- The gap between `a` and `a + 1` squeezed into a neighbourhood of `a` of radius `η`. -/
def gapSqueeze (η a s : ℝ) : ℝ := max (s - 1) (min s (a - η + η * (s - a + η)))

/-- Two columns onto a leg and two adjacent legs above it. -/
def bendSqueeze (η s : ℝ) : ℝ := max (min s (1 - η + η * (s - 1 + η))) (min s (2 * s - 3))

/-- Two columns onto two adjacent legs and a leg above them. -/
def bendSqueezeTop (η s : ℝ) : ℝ := 3 - bendSqueeze η (3 - s)

/-- Where a squeezed gap lies, and the translations beside it. -/
theorem gapSqueeze_spec (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (a s : ℝ) :
    (s ≤ a - η → gapSqueeze η a s = s) ∧ (a + 1 + η ≤ s → gapSqueeze η a s = s - 1) ∧
      (a - η ≤ s → s ≤ a + 1 + η → gapSqueeze η a s ∈ Icc (a - η) (a + η)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ⟨?_, ?_⟩⟩ <;> rw [gapSqueeze]
  · rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
  · exact max_eq_left ((min_le_right _ _).trans (by nlinarith))
  · exact le_max_of_le_right (le_min h (by nlinarith))
  · exact max_le (by linarith) ((min_le_right _ _).trans (by nlinarith))

/-- Squeezing a gap is piecewise affine, increases and is onto. -/
theorem gapSqueeze_homeo (hη₀ : 0 < η) (a : ℝ) :
    IsPiecewiseAffine (gapSqueeze η a) ∧ StrictMono (gapSqueeze η a) ∧
      Surjective (gapSqueeze η a) := by
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
  have hp : IsPiecewiseAffine (gapSqueeze η a) := (IsPiecewiseAffine.id.sub (c 1)).max
    (IsPiecewiseAffine.id.min
      ((c (a - η)).add (((IsPiecewiseAffine.id.sub (c a)).add (c η)).const_mul η)))
  refine ⟨hp, fun s t h => ?_, fun u => ?_⟩
  · simp only [gapSqueeze]
    exact max_lt_max (by linarith) (min_lt_min h (by nlinarith))
  · refine mem_range_of_exists_le_of_exists_ge hp.continuous ⟨u, ?_⟩
      ⟨u + 1, le_max_of_le_left (by linarith)⟩
    exact max_le (by linarith) (min_le_left _ _)

/-- The middle coordinate of the hole of the mate: the middle one of three strips squeezed onto
adjacent legs. -/
def slotCoord (η t : ℝ) : ℝ := gapSqueeze η 2 (gapSqueeze η 1 (2 + t))

/-- The hole of the mate is the image of the unit cube under an axis map. -/
theorem exists_mateSlot (hη₀ : 0 < η) :
    ∃ S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox S ∧
      ∀ q, S q = ![q 0, slotCoord η (q 1), 2 + q 2] := by
  obtain ⟨p₁, m₁, s₁⟩ := gapSqueeze_homeo hη₀ 1
  obtain ⟨p₂, m₂, s₂⟩ := gapSqueeze_homeo hη₀ 2
  have hp : IsPiecewiseAffine (slotCoord η) :=
    (p₂.comp p₁).comp ((IsPiecewiseAffine.const 2).add IsPiecewiseAffine.id)
  have hm : StrictMono (slotCoord η) := fun s t h => m₂ (m₁ (by linarith))
  have hs : Surjective (slotCoord η) :=
    (s₂.comp s₁).comp fun u => ⟨u - 2, by ring⟩
  let g : Fin 3 → ℝ → ℝ := ![id, slotCoord η, fun t => 2 + t]
  obtain ⟨S, S₁, S₂, hS⟩ := exists_axisMap (g := g)
    (fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.id, hp, (IsPiecewiseAffine.const 2).add IsPiecewiseAffine.id])
    (fun i => by
      fin_cases i
      exacts [strictMono_id, hm, fun s t h => add_lt_add_right h 2])
    fun i => by
      fin_cases i
      exacts [surjective_id, hs, fun u => ⟨u - 2, by show 2 + (u - 2) = u; ring⟩]
  refine ⟨S, ⟨S₁, S₂, g, fun i => ?_, hS⟩, fun q => funext fun i => ?_⟩
  · fin_cases i
    exacts [strictMono_id, hm, fun s t h => add_lt_add_right h 2]
  · fin_cases i <;> simp [hS, g]

/-- Where the squeezed gap of a bend lies, and the maps beside it. -/
theorem bendSqueeze_spec (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (s : ℝ) :
    (s ≤ 1 - η → bendSqueeze η s = s) ∧
      (2 + η ≤ s → bendSqueeze η s = min s (2 * s - 3)) ∧
      (1 - η ≤ s → s ≤ 2 + η → bendSqueeze η s ∈ Icc (1 - η) (1 + 2 * η)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ⟨?_, ?_⟩⟩ <;> rw [bendSqueeze]
  · rw [min_eq_left (by nlinarith : s ≤ 1 - η + η * (s - 1 + η)), max_eq_left (min_le_left _ _)]
  · refine max_eq_right ((min_le_right _ _).trans (le_min (by nlinarith) ?_))
    nlinarith
  · exact le_max_of_le_left (le_min h (by nlinarith))
  · refine max_le ((min_le_right _ _).trans (by nlinarith)) ((min_le_right _ _).trans (by linarith))

/-- The height on the bottom layer. -/
theorem zigzagHeight_bottom (y : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    zigzagHeight 3 y w = max (min y (w - |y - 1|)) (y - 2) := by
  obtain ⟨h₀, h₁⟩ := hw
  rw [zigzagHeight, zigzagLevel, max_eq_left ((min_le_right _ _).trans (by linarith : w - 1 ≤ 0)),
    sub_zero, max_eq_left (by linarith : w - 1 ≤ 0), add_zero]

/-- The height on the middle layer. -/
theorem zigzagHeight_middle (y : ℝ) {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 4) :
    zigzagHeight 3 y z = max (min y (1 - |y - 1|)) (y - 2) := by
  obtain ⟨h₀, h₁⟩ := hz
  rw [zigzagHeight, zigzagLevel, min_eq_right (by linarith : z - 1 ≤ 3),
    max_eq_right (by linarith : 0 ≤ z - 1), sub_sub_cancel, sub_self, max_self, add_zero]

/-- The height on the top layer. -/
theorem zigzagHeight_top (y : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    zigzagHeight 3 y (4 + w) = max (min y (1 + w - |y - 1|)) (y - 2 + w) := by
  obtain ⟨h₀, h₁⟩ := hw
  rw [zigzagHeight, zigzagLevel, min_eq_left (by linarith : (3 : ℝ) ≤ 4 + w - 1),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 3), max_eq_right (by linarith : 0 ≤ 4 + w - 3 - 1)]
  congr 2 <;> ring_nf

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

open Classical in
/-- The zigzag of the legs of the mate, showing `X` on the side of its valley and `Y` on the side
of its arch. -/
def mateMark (X Y : FoldedSequence f g) (q : Fin 3 → ℝ) : Mark D.Label :=
  levelMark ((if 2 ≤ q 1 ∨ 1 ≤ q 1 ∧ q 2 ≤ 5 / 2 then X else Y).drawing FoldedLabel.glyph)
    (fun p => zigzagHeight 3 (3 - p.1) (max 0 (min 5 p.2))) {p | p.1 ∈ Icc (1 : ℝ) 2} q

section Values

variable (X Y : FoldedSequence f g)

/-- A diagram at levels with the same clamp is the same. -/
theorem FoldedSequence.drawing_congr_clamp (x : ℝ) {v v' : ℝ}
    (h : max 0 (min 1 v) = max 0 (min 1 v')) :
    X.drawing FoldedLabel.glyph x v = X.drawing FoldedLabel.glyph x v' := by
  rw [← X.drawing_clamp FoldedLabel.glyph x v, h, X.drawing_clamp]

/-- A diagram in its low margin shows its last word, with or without reversed lines. -/
theorem FoldedSequence.drawing_low {m : ℝ} (hm₀ : 0 ≤ m) (hm : m ≤ 1 / 2)
    (hX : StepSequence.HasMargin FoldedLabel.glyph m X) (x : ℝ) {v : ℝ} (hv : v ≤ m) :
    X.drawing FoldedLabel.glyph x v = g.drawing x ∧
      (X.drawing FoldedLabel.glyph x v).reverseLine = g.drawing x := by
  have e : marginClamp m v = marginClamp m 0 := by simp only [marginClamp]; grind
  have h : X.drawing FoldedLabel.glyph x v = g.drawing x := by
    rw [hX, e, ← hX, X.drawing_of_nonpos FoldedLabel.glyph le_rfl]
  exact ⟨h, (congrArg Mark.reverseLine h).trans (SurfaceWord.reverseLine_drawing_eq _ _)⟩

/-- A diagram in its high margin shows its first word, with or without reversed lines. -/
theorem FoldedSequence.drawing_high {m : ℝ} (hm₀ : 0 ≤ m)
    (hX : StepSequence.HasMargin FoldedLabel.glyph m X) (x : ℝ) {v : ℝ} (hv : 1 - m ≤ v) :
    X.drawing FoldedLabel.glyph x v = f.drawing x ∧
      (X.drawing FoldedLabel.glyph x v).reverseLine = f.drawing x := by
  have e : marginClamp m v = marginClamp m 1 := by simp only [marginClamp]; grind
  have h : X.drawing FoldedLabel.glyph x v = f.drawing x := by
    rw [hX, e, ← hX, X.drawing_of_one_le FoldedLabel.glyph le_rfl]
  exact ⟨h, (congrArg Mark.reverseLine h).trans (SurfaceWord.reverseLine_drawing_eq _ _)⟩

open Classical in
/-- The mark of the picture at given coordinates. -/
theorem mateMark_apply (x y z : ℝ) : mateMark X Y ![x, y, z] =
    let m := (if 2 ≤ y ∨ 1 ≤ y ∧ z ≤ 5 / 2 then X else Y).drawing FoldedLabel.glyph x
      (zigzagHeight 3 (3 - y) (max 0 (min 5 z)))
    if y ∈ Icc (1 : ℝ) 2 then m else m.reverseLine := by
  by_cases h : 1 ≤ y ∧ y ≤ 2 <;> by_cases h' : 2 ≤ y ∨ 1 ≤ y ∧ z ≤ 5 / 2 <;>
    simp [mateMark, levelMark, h, h']

/-- The picture only sees the nearest point of its box. -/
theorem mateMark_clamp (r : Fin 3 → ℝ) :
    mateMark X Y (boxClamp 0 ![1, 3, 5] r) = mateMark X Y r := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, r = ![x, y, z] :=
    ⟨r 0, r 1, r 2, by funext i; fin_cases i <;> rfl⟩
  have e : boxClamp 0 ![1, 3, 5] ![x, y, z] =
      ![max 0 (min 1 x), max 0 (min 3 y), max 0 (min 5 z)] := by
    funext i; fin_cases i <;> simp [boxClamp]
  have hx : ∀ (Z : FoldedSequence f g) (v : ℝ),
      Z.drawing FoldedLabel.glyph (max 0 (min 1 x)) v = Z.drawing FoldedLabel.glyph x v :=
    fun Z v => by
      rw [← Z.drawing_clamp FoldedLabel.glyph (max 0 (min 1 x)) v,
        ← Z.drawing_clamp FoldedLabel.glyph x v]
      congr 1
      grind
  rw [e, mateMark_apply, mateMark_apply]
  simp only [hx]
  have hz : max 0 (min 5 (max 0 (min 5 z))) = max 0 (min 5 z) := by grind
  have hz' : max 0 (min 5 z) ≤ 5 / 2 ↔ z ≤ 5 / 2 := by grind
  simp only [hz, hz']
  set w := max 0 (min 5 z) with hw
  have hwI : w ∈ Icc (0 : ℝ) 5 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rcases lt_or_ge y 0 with hy | hy
  · rw [max_eq_left ((min_le_right _ _).trans hy.le)]
    have h : ∀ y ≤ 0, 1 ≤ zigzagHeight 3 (3 - y) w := fun y hy => by
      simp only [zigzagHeight, zigzagLevel]; grind
    simp only [mem_Icc]
    rw [if_neg (by norm_num : ¬((2 : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ 0 ∧ z ≤ 5 / 2)),
      if_neg (by norm_num : ¬((1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2)),
      if_neg (by grind : ¬(2 ≤ y ∨ 1 ≤ y ∧ z ≤ 5 / 2)),
      if_neg (by grind : ¬(1 ≤ y ∧ y ≤ 2))]
    rw [Y.drawing_of_one_le _ (h 0 le_rfl), Y.drawing_of_one_le _ (h y hy.le)]
  rcases lt_or_ge 3 y with hy3 | hy3
  · rw [min_eq_left hy3.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 3)]
    have h : ∀ y, 3 ≤ y → zigzagHeight 3 (3 - y) w ≤ 0 := fun y hy => by
      simp only [zigzagHeight, zigzagLevel, mem_Icc] at hwI ⊢; grind
    simp only [mem_Icc]
    rw [if_neg (by norm_num), if_pos (Or.inl (by norm_num)), if_neg (fun h => by linarith [h.2]),
      if_pos (Or.inl (by linarith))]
    rw [X.drawing_of_nonpos _ (h 3 le_rfl), X.drawing_of_nonpos _ (h y hy3.le)]
  · rw [min_eq_right hy3, max_eq_right hy]

variable (hη₀ : 0 < η) (hη : η ≤ 1 / 8)
  (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
  (hY : StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y)
include hη₀ hη hX hY

/-- The bottom layer: the dagger of `Y` beside the valley of `X`. -/
theorem mateMark_bottom (x s : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    mateMark X Y ![x, bendSqueeze η s, w] =
      if 3 / 2 ≤ s then
        if s - 2 ≤ 1 / 2 then X.drawing FoldedLabel.glyph x (w - |2 * (s - 2) - 1|)
        else (X.drawing FoldedLabel.glyph x (w - |2 * (s - 2) - 1|)).reverseLine
      else (FoldedSequence.dagger Y).drawing FoldedLabel.glyph x s := by
  obtain ⟨lo, hi, mid⟩ := bendSqueeze_spec hη₀ (by linarith) s
  rw [FoldedSequence.drawing_dagger_flip, mateMark_apply,
    min_eq_right (by linarith [hw.2] : w ≤ 5), max_eq_right hw.1]
  obtain ⟨hw₀, hw₁⟩ := id hw
  rcases le_or_gt s (1 - η) with h | h
  · rw [lo h, if_neg (by linarith : ¬3 / 2 ≤ s),
      if_neg (by grind : ¬(2 ≤ s ∨ 1 ≤ s ∧ w ≤ 5 / 2))]
    simp only [mem_Icc]
    rw [if_neg (by grind : ¬(1 ≤ s ∧ s ≤ 2))]
    refine congrArg _ (Y.drawing_congr_clamp x ?_)
    rw [zigzagHeight_bottom _ hw]
    grind
  rcases lt_or_ge s (2 + η) with h' | h'
  · obtain ⟨hy₀, hy₁⟩ := mid h.le h'.le
    have hh : zigzagHeight 3 (3 - bendSqueeze η s) w ≤ 2 * η := by
      rw [zigzagHeight_bottom _ hw]; grind
    obtain ⟨a₁, a₂⟩ := X.drawing_low (by linarith) (by linarith) hX x hh
    obtain ⟨b₁, b₂⟩ := Y.drawing_low (by linarith) (by linarith) hY x hh
    refine Eq.trans (b := g.drawing x) (by dsimp only; split_ifs <;> assumption) (Eq.symm ?_)
    split_ifs with k k'
    · exact (X.drawing_low (by linarith) (by linarith) hX x (by grind)).1
    · exact (X.drawing_low (by linarith) (by linarith) hX x (by grind)).2
    · exact (Y.drawing_low (by linarith) (by linarith) hY x (by linarith)).2
  rw [hi h', if_pos (by linarith : (3 : ℝ) / 2 ≤ s)]
  rcases le_or_gt s 3 with h3 | h3
  · rw [min_eq_right (by linarith : 2 * s - 3 ≤ s),
      if_pos (Or.inr ⟨by linarith, by linarith⟩)]
    have hc := X.drawing_congr_clamp x (v := zigzagHeight 3 (3 - (2 * s - 3)) w)
      (v' := w - |2 * (s - 2) - 1|) (by rw [zigzagHeight_bottom _ hw]; grind)
    simp only [mem_Icc, hc]
    by_cases k : s - 2 ≤ 1 / 2
    · rw [if_pos k, if_pos ⟨by linarith, by linarith⟩]
    · rw [if_neg k, if_neg (fun k' => k (by linarith [k'.2]))]
  · rw [min_eq_left (by linarith : s ≤ 2 * s - 3), if_pos (Or.inl (by linarith)),
      if_neg (fun k : s ∈ Icc (1 : ℝ) 2 => by linarith [k.2]),
      if_neg (by linarith : ¬s - 2 ≤ 1 / 2)]
    rw [X.drawing_of_nonpos _ (by rw [zigzagHeight_bottom _ hw]; grind),
      X.drawing_of_nonpos _ (by grind)]

/-- The middle layer: three strips, the middle one changing from `X` to `Y` at half height. -/
theorem mateMark_middle (x s : ℝ) {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 4) :
    mateMark X Y ![x, gapSqueeze η 2 (gapSqueeze η 1 s), z] =
      if 3 / 2 ≤ s then
        if 7 / 2 ≤ s then (FoldedSequence.dagger X).drawing FoldedLabel.glyph x (s - 4)
        else (if z ≤ 5 / 2 then X else Y).drawing FoldedLabel.glyph x (s - 2)
      else (FoldedSequence.dagger Y).drawing FoldedLabel.glyph x s := by
  obtain ⟨lo, hi, mid⟩ := gapSqueeze_spec hη₀ (by linarith) 1 s
  obtain ⟨lo', hi', mid'⟩ := gapSqueeze_spec hη₀ (by linarith) 2 (gapSqueeze η 1 s)
  rw [FoldedSequence.drawing_dagger_flip, FoldedSequence.drawing_dagger_flip, mateMark_apply,
    min_eq_right (by linarith [hz.2] : z ≤ 5), max_eq_right (by linarith [hz.1] : 0 ≤ z)]
  obtain ⟨hz₀, hz₁⟩ := id hz
  rcases le_or_gt s (1 - η) with h | h
  · rw [lo h] at lo' ⊢
    rw [lo' (by linarith), if_neg (by linarith : ¬3 / 2 ≤ s),
      if_neg (by grind : ¬(2 ≤ s ∨ 1 ≤ s ∧ z ≤ 5 / 2))]
    simp only [mem_Icc]
    rw [if_neg (by grind : ¬(1 ≤ s ∧ s ≤ 2))]
    refine congrArg _ (Y.drawing_congr_clamp x ?_)
    rw [zigzagHeight_middle _ hz]
    grind
  rcases lt_or_ge s (2 + η) with h' | h'
  · obtain ⟨hy₀, hy₁⟩ := mid h.le (by linarith)
    rw [lo' (by linarith)]
    have hh : zigzagHeight 3 (3 - gapSqueeze η 1 s) z ≤ 2 * η := by
      rw [zigzagHeight_middle _ hz]; grind
    obtain ⟨a₁, a₂⟩ := X.drawing_low (by linarith) (by linarith) hX x hh
    obtain ⟨b₁, b₂⟩ := Y.drawing_low (by linarith) (by linarith) hY x hh
    refine Eq.trans (b := g.drawing x) (by dsimp only; split_ifs <;> assumption) (Eq.symm ?_)
    rw [if_neg (by linarith : ¬7 / 2 ≤ s)]
    split_ifs with k k'
    · exact (X.drawing_low (by linarith) (by linarith) hX x (by linarith)).1
    · exact (Y.drawing_low (by linarith) (by linarith) hY x (by linarith)).1
    · exact (Y.drawing_low (by linarith) (by linarith) hY x (by linarith)).2
  rw [hi (by linarith)] at lo' hi' mid' ⊢
  rw [if_pos (by linarith : (3 : ℝ) / 2 ≤ s)]
  rcases le_or_gt s (3 - η) with h'' | h''
  · rw [lo' (by linarith), if_neg (by linarith : ¬7 / 2 ≤ s)]
    simp only [mem_Icc]
    rw [if_pos ⟨by linarith, by linarith⟩]
    have hs : (2 ≤ s - 1 ∨ 1 ≤ s - 1 ∧ z ≤ 5 / 2) ↔ z ≤ 5 / 2 := by grind
    simp only [hs]
    refine FoldedSequence.drawing_congr_clamp _ x ?_
    rw [zigzagHeight_middle _ hz]
    grind
  rcases lt_or_ge s (4 + η) with h4 | h4
  · obtain ⟨hy₀, hy₁⟩ := mid' (by linarith) (by linarith)
    have hh : 1 - 2 * η ≤ zigzagHeight 3 (3 - gapSqueeze η 2 (s - 1)) z := by
      rw [zigzagHeight_middle _ hz]; grind
    obtain ⟨a₁, a₂⟩ := X.drawing_high (by linarith) hX x hh
    obtain ⟨b₁, b₂⟩ := Y.drawing_high (by linarith) hY x hh
    refine Eq.trans (b := f.drawing x) (by dsimp only; split_ifs <;> assumption) (Eq.symm ?_)
    split_ifs with k k'
    · exact (X.drawing_high (by linarith) hX x (by linarith)).2
    · exact (X.drawing_high (by linarith) hX x (by linarith)).1
    · exact (Y.drawing_high (by linarith) hY x (by linarith)).1
  · rw [hi' (by linarith), if_pos (by linarith : (7 : ℝ) / 2 ≤ s),
      if_pos (Or.inl (by linarith : (2 : ℝ) ≤ s - 1 - 1))]
    simp only [mem_Icc]
    rw [if_neg (fun k => by linarith [k.2])]
    refine congrArg _ (X.drawing_congr_clamp x ?_)
    rw [zigzagHeight_middle _ hz]
    grind

/-- The top layer: the arch of `Y` beside the dagger of `X`. -/
theorem mateMark_top (x s : ℝ) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    mateMark X Y ![x, bendSqueezeTop η s, 4 + w] =
      if 3 / 2 ≤ s then (FoldedSequence.dagger X).drawing FoldedLabel.glyph x (s - 2)
      else
        if 1 / 2 ≤ s then Y.drawing FoldedLabel.glyph x (|2 * s - 1| + w)
        else (Y.drawing FoldedLabel.glyph x (|2 * s - 1| + w)).reverseLine := by
  obtain ⟨lo, hi, mid⟩ := bendSqueeze_spec hη₀ (by linarith) (3 - s)
  obtain ⟨hw₀, hw₁⟩ := id hw
  rw [FoldedSequence.drawing_dagger_flip, mateMark_apply,
    min_eq_right (by linarith : 4 + w ≤ 5), max_eq_right (by linarith : 0 ≤ 4 + w), bendSqueezeTop]
  rcases le_or_gt (3 - s) (1 - η) with h | h
  · rw [lo h, if_pos (by linarith : 3 / 2 ≤ s), if_pos (Or.inl (by linarith))]
    simp only [mem_Icc]
    rw [if_neg (fun k => by linarith [k.2])]
    refine congrArg _ (X.drawing_congr_clamp x ?_)
    rw [zigzagHeight_top _ hw]
    grind
  rcases lt_or_ge (3 - s) (2 + η) with h' | h'
  · obtain ⟨hy₀, hy₁⟩ := mid h.le h'.le
    have hh : 1 - 2 * η ≤ zigzagHeight 3 (3 - (3 - bendSqueeze η (3 - s))) (4 + w) := by
      rw [zigzagHeight_top _ hw]; grind
    obtain ⟨a₁, a₂⟩ := X.drawing_high (by linarith) hX x hh
    obtain ⟨b₁, b₂⟩ := Y.drawing_high (by linarith) hY x hh
    refine Eq.trans (b := f.drawing x) (by dsimp only; split_ifs <;> assumption) (Eq.symm ?_)
    split_ifs with k k'
    · exact (X.drawing_high (by linarith) hX x (by linarith)).2
    · exact (Y.drawing_high (by linarith) hY x (by grind)).1
    · exact (Y.drawing_high (by linarith) hY x (by grind)).2
  rw [hi h', if_neg (by linarith : ¬3 / 2 ≤ s)]
  rcases le_or_gt 0 s with h0 | h0
  · rw [min_eq_right (by linarith : 2 * (3 - s) - 3 ≤ 3 - s),
      if_neg (by grind : ¬(2 ≤ 3 - (2 * (3 - s) - 3) ∨
      1 ≤ 3 - (2 * (3 - s) - 3) ∧ 4 + w ≤ 5 / 2))]
    have hc := Y.drawing_congr_clamp x
      (v := zigzagHeight 3 (3 - (3 - (2 * (3 - s) - 3))) (4 + w))
      (v' := |2 * s - 1| + w) (by
        rw [zigzagHeight_top _ hw]
        rw [abs_of_nonneg (by linarith : 0 ≤ 3 - (3 - (2 * (3 - s) - 3)) - 1)]
        rcases le_total (1 + w - (3 - (3 - (2 * (3 - s) - 3)) - 1))
          (3 - (3 - (2 * (3 - s) - 3))) with k | k
        · rw [min_eq_right k, abs_eq_max_neg, ← max_add_add_right]
          congr 3 <;> ring
        · rw [min_eq_left k, min_eq_left (le_max_of_le_left (by linarith)),
            min_eq_left (by linarith [le_abs_self (2 * s - 1)])])
    simp only [mem_Icc, hc]
    by_cases k : 1 / 2 ≤ s
    · rw [if_pos k, if_pos ⟨by linarith, by linarith⟩]
    · rw [if_neg k, if_neg (fun k' => k (by linarith [k'.1]))]
  · rw [min_eq_left (by linarith : 3 - s ≤ 2 * (3 - s) - 3),
      if_neg (by grind : ¬(2 ≤ 3 - (3 - s) ∨ 1 ≤ 3 - (3 - s) ∧ 4 + w ≤ 5 / 2))]
    simp only [mem_Icc]
    rw [if_neg (fun k => by linarith [k.1]), if_neg (by linarith : ¬1 / 2 ≤ s),
      Y.drawing_of_one_le _ (by rw [zigzagHeight_top _ hw]; grind),
      Y.drawing_of_one_le _ (by grind)]

end Values

end DefectTQFT

end
