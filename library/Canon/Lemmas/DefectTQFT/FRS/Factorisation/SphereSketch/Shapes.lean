/-
The rectangles of the drawing of the two-point sphere.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Bounds

/-!
# The rectangles of the drawing of the two-point sphere

The drawing has ten ribbons and eight rectangles: the two caps at the bottom, the pair and the
field of each pole and the two edges.

## Main results

* `DefectTQFT.FRS.SphereSketch.Ribbon.apart`: the ribbons do not meet.
* `DefectTQFT.FRS.SphereSketch.Rect.avoid`: they meet the rectangles only at their ends.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The ribbons: the columns, the middle ribbon and the second ribbon of each pair, and the
ribbons which leave the fields. -/
inductive Ribbon
  | column (b above : Bool)
  | middle (b : Bool)
  | leg (b : Bool)
  | out (b : Bool)
  deriving DecidableEq

instance : Fintype Ribbon :=
  ⟨{.column true true, .column true false, .column false true, .column false false,
    .middle true, .middle false, .leg true, .leg false, .out true, .out false},
    fun r => by rcases r with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> simp⟩

/-- The rectangles. -/
inductive Rect
  | cap (above : Bool)
  | pair (b : Bool)
  | field (b : Bool)
  | edge (inner : Bool)
  deriving DecidableEq

instance : Fintype Rect :=
  ⟨{.cap true, .cap false, .pair true, .pair false, .field true, .field false, .edge true,
    .edge false},
    fun r => by rcases r with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> simp⟩

/-- The place on the screen of a place of the drawing. -/
def screen (X : ℝ) : ℝ :=
  (X + 10) / 13

theorem screen_lt {X X' : ℝ} : screen X < screen X' ↔ X < X' := by
  simp only [screen]
  constructor <;> intro h <;> linarith

theorem screen_inj {X X' : ℝ} : screen X = screen X' ↔ X = X' := by
  simp only [screen]
  constructor <;> intro h <;> linarith

/-- The depth on the screen of the height `η` over the point of a place on a level. -/
def drawDepth (η X Z : ℝ) : ℝ :=
  1 / 2 + (η - lift X Z) / 40

namespace Ribbon

/-- The place of a ribbon on a level. -/
def place : Ribbon → ℝ → ℝ
  | column b above => columnPlace b above
  | middle b => middlePlace b
  | leg b => legPlace b
  | out b => outPlace b

/-- The height of a ribbon. -/
def elevation : Ribbon → ℝ → ℝ
  | column b above => fun Z => SphereSketch.level above (segment b Z)
  | _ => fun _ => 0

/-- The depth of a ribbon on the screen. -/
def depth (r : Ribbon) (Z : ℝ) : ℝ :=
  drawDepth (r.elevation Z) (r.place Z) Z

/-- The levels on which a ribbon starts and ends. -/
def ends : Ribbon → ℝ × ℝ
  | column b true => (-(19 / 5), poleLevel b + scale)
  | column b false => (-(24 / 5), poleLevel b + scale)
  | middle b => (poleLevel b - 11 / 20, poleLevel b + scale)
  | leg b => (poleLevel b - 11 / 20, if b then 7 / 5 else 17 / 10)
  | out b => (poleLevel b + 2 * scale, if b then 17 / 10 else 7 / 5)

theorem contDiff_place (r : Ribbon) : ContDiff ℝ ∞ r.place := by
  cases r
  exacts [contDiff_columnPlace _ _, contDiff_middlePlace _, contDiff_legPlace _,
    contDiff_outPlace _]

theorem contDiff_elevation (r : Ribbon) : ContDiff ℝ ∞ r.elevation := by
  cases r
  exacts [(contDiff_level _).comp (contDiff_segment _), contDiff_const, contDiff_const,
    contDiff_const]

theorem contDiff_depth (r : Ribbon) : ContDiff ℝ ∞ r.depth :=
  contDiff_const.add ((r.contDiff_elevation.sub
    (contDiff_lift.comp (r.contDiff_place.prodMk contDiff_id))).div_const _)

theorem ends_lt (r : Ribbon) : r.ends.1 < r.ends.2 := by
  rcases r with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [ends, poleLevel, scale]

theorem segment_le_one {b above : Bool} {Z : ℝ}
    (h : Z ∈ Icc (column b above).ends.1 (column b above).ends.2) : segment b Z ≤ 1 :=
  segment_le_iff.2 (by cases above <;> simp only [ends, mem_Icc] at h <;> linarith [h.2])

end Ribbon

theorem abs_lift_le (X Z : ℝ) : |lift X Z| ≤ 8 := by
  have hp : ∀ b, |poleLift b X Z| ≤ 4 := fun b => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2
      fun a _ => ?_).trans (by norm_num))
    obtain ⟨p0, p1⟩ := plateau_mem_Icc 0
      ((X - columnPlace b a Z) / (scale * gap (segment b Z)))
    rw [abs_mul, abs_of_nonneg p0]
    exact (mul_le_of_le_one_right (abs_nonneg _) p1).trans (abs_level_le a _)
  obtain ⟨a1, a2⟩ := abs_le.1 (hp true)
  obtain ⟨b1, b2⟩ := abs_le.1 (hp false)
  have h0 : 0 ≤ followed Z := smoothTransition.nonneg _
  have h1 : followed Z ≤ 1 := smoothTransition.le_one _
  have s0 : 0 ≤ smoothStep (-(13 / 2)) (-(63 / 10)) X := smoothTransition.nonneg _
  have s1 : smoothStep (-(13 / 2)) (-(63 / 10)) X ≤ 1 := smoothTransition.le_one _
  rw [lift]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

namespace Rect

/-- The sides and the bases of a rectangle. -/
def sides : Rect → (ℝ × ℝ) × (ℝ × ℝ)
  | cap true => ((-(17 / 2), -(33 / 5)), (-4, -(19 / 5)))
  | cap false => ((-(31 / 5), -(9 / 2)), (-5, -(24 / 5)))
  | pair b =>
    ((stand b + scale / 2, stand b + 3 / 2 * scale), (poleLevel b - 3 / 5, poleLevel b - 11 / 20))
  | field b => ((0, 4 * scale), (poleLevel b + scale, poleLevel b + 2 * scale))
  | edge true => ((3 / 10, 6 / 5), (7 / 5, 29 / 20))
  | edge false => ((-(1 / 10), 11 / 5), (17 / 10, 7 / 4))

open Ribbon in
/-- The ribbons which enter a rectangle. -/
def below : Rect → List Ribbon
  | cap _ => []
  | pair _ => []
  | .field b => [column b true, middle b, column b false]
  | .edge true => [leg true, out false]
  | .edge false => [out true, leg false]

open Ribbon in
/-- The ribbons which leave a rectangle. -/
def above : Rect → List Ribbon
  | cap a => [column true a, column false a]
  | pair b => [middle b, leg b]
  | .field b => [out b]
  | .edge _ => []

theorem sides_mem (c : Rect) :
    -10 < c.sides.1.1 ∧ c.sides.1.1 < c.sides.1.2 ∧ c.sides.1.2 < 3 ∧ c.sides.2.1 < c.sides.2.2 := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [sides, stand, poleLevel, scale]

theorem sides_disjoint {c c' : Rect} (h : c ≠ c') :
    c.sides.2.2 < c'.sides.2.1 ∨ c'.sides.2.2 < c.sides.2.1 := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    rcases c' with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    first
      | exact absurd rfl h
      | norm_num [sides, poleLevel, scale]

end Rect

theorem legPlace_of_le (b : Bool) {Z : ℝ} (h : Z ≤ poleLevel b - 9 / 20) :
    legPlace b Z = stand b + 5 / 4 * scale := by
  rw [legPlace, smoothStep_of_le (by linarith) h]
  ring

theorem legPlace_of_ge (b : Bool) {Z : ℝ} (h : poleLevel b - 7 / 20 ≤ Z) :
    legPlace b Z = legTarget b := by
  rw [legPlace, smoothStep_of_ge (by linarith) h]
  ring

theorem legPlace_mem (b : Bool) (Z : ℝ) :
    legPlace b Z ∈ Icc (stand b + 5 / 4 * scale) (legTarget b) := by
  have h0 : 0 ≤ smoothStep (poleLevel b - 9 / 20) (poleLevel b - 7 / 20) Z :=
    smoothTransition.nonneg _
  have h1 : smoothStep (poleLevel b - 9 / 20) (poleLevel b - 7 / 20) Z ≤ 1 :=
    smoothTransition.le_one _
  rw [legPlace]
  cases b <;> norm_num [stand, legTarget, scale] <;> constructor <;> nlinarith

theorem outPlace_north (Z : ℝ) : outPlace true Z = 2 * scale := by
  simp [outPlace]

theorem outPlace_south_mem (Z : ℝ) : outPlace false Z ∈ Icc (2 * scale) 1 := by
  have h0 : 0 ≤ smoothStep (-(9 / 10)) (-(4 / 5)) Z := smoothTransition.nonneg _
  have h1 : smoothStep (-(9 / 10)) (-(4 / 5)) Z ≤ 1 := smoothTransition.le_one _
  simp only [outPlace, Bool.false_eq_true, if_false, scale]
  constructor <;> nlinarith

theorem outPlace_south_of_ge {Z : ℝ} (h : -(4 / 5) ≤ Z) : outPlace false Z = 1 := by
  simp only [outPlace, Bool.false_eq_true, if_false, smoothStep_of_ge (show
    (-(9 / 10) : ℝ) < -(4 / 5) by norm_num) h]
  ring

/-- Below the blend the middle ribbon stands still. -/
theorem middlePlace_of_le (b : Bool) {Z : ℝ} (h : Z ≤ poleLevel b - 1 / 5) :
    middlePlace b Z = stand b + 3 / 4 * scale := by
  have hg : segment b Z ≤ -1 := segment_le_iff.2 (h.trans (by rw [scale]; linarith))
  rw [middlePlace, smoothStep_of_le (by linarith) h, standPlace_of_le b true hg,
    gap_of_le (hg.trans (by norm_num))]
  simp only [if_true]
  ring

/-- At the field the middle ribbon enters in the middle. -/
theorem middlePlace_end (b : Bool) : middlePlace b (poleLevel b + scale) = 2 * scale := by
  have hs : segment b (poleLevel b + scale) = 1 := by
    rw [segment, add_sub_cancel_left, div_self scale_pos.ne']
  rw [middlePlace, hs, standPlace_of_ge b true (by norm_num), gap, odd, height_of_ge le_rfl,
    mul_zero, shear_zero, smoothStep_of_ge (by linarith) (by linarith [scale_pos])]
  simp
  ring

theorem columnPlace_end (b above : Bool) :
    columnPlace b above (poleLevel b + scale) = if above then scale else 3 * scale := by
  have := columnPlace_of_mem b above (g := 1) (by norm_num)
  rw [mul_one, height_of_ge le_rfl, mul_zero, shear_zero, add_zero, mul_one] at this
  simpa using this

namespace Ribbon

/-- The height of a column vanishes only at its end. -/
theorem eq_end_of_elevation {b above : Bool} {Z : ℝ}
    (h : Z ∈ Icc (column b above).ends.1 (column b above).ends.2)
    (h0 : (column b above).elevation Z = 0) : Z = poleLevel b + scale := by
  have hs := segment_le_one h
  rcases hs.eq_or_lt with e | e
  · rw [segment, div_eq_iff scale_pos.ne'] at e
    linarith
  · have hp := level_pos e
    cases above <;> simp only [elevation, level_false] at h0 <;> linarith

/-- At the end of a column it meets no ribbon of the slice. -/
theorem end_ne_slice (b above : Bool) (r : Ribbon) (hr : ∀ b' a, r ≠ column b' a)
    (h : poleLevel b + scale ∈ Icc r.ends.1 r.ends.2) :
    r.place (poleLevel b + scale) ≠ columnPlace b above (poleLevel b + scale) := by
  have hε : scale = 1 / 100 := rfl
  rw [columnPlace_end]
  rcases r with ⟨b', a⟩ | b' | b' | b'
  · exact absurd rfl (hr b' a)
  · cases b <;> cases b' <;>
      simp only [ends, poleLevel, mem_Icc, hε, Bool.false_eq_true, if_false, if_true] at h <;>
      first
        | linarith [h.1, h.2]
        | (simp only [place, middlePlace_end]
           cases above <;> norm_num [hε])
  · simp only [place]
    intro e
    cases b' <;> cases b <;>
      simp only [ends, poleLevel, mem_Icc, hε, Bool.false_eq_true, if_false, if_true] at h <;>
      first
        | linarith [h.1, h.2]
        | (rw [legPlace_of_ge _ (by norm_num [poleLevel, hε])] at e
           cases above <;> norm_num [legTarget, hε] at e)
  · simp only [place]
    intro e
    cases b' <;> cases b <;>
      simp only [ends, poleLevel, mem_Icc, hε, Bool.false_eq_true, if_false, if_true] at h <;>
      first
        | linarith [h.1, h.2]
        | (rw [outPlace_south_of_ge (by norm_num [poleLevel, hε])] at e
           cases above <;> norm_num [hε] at e)

theorem middle_ne_leg (b : Bool) {Z : ℝ}
    (h : Z ∈ Icc (middle b).ends.1 (middle b).ends.2) :
    (middle b).place Z ≠ (leg b).place Z ∧ (middle b).place Z ≤ 6 * scale := by
  have hε : scale = 1 / 100 := rfl
  simp only [ends, mem_Icc] at h
  have hb : -1 ≤ poleLevel b := by cases b <;> norm_num [poleLevel]
  have hu := standPlace_le b false (g := segment b Z) (segment_le_iff.2 (by linarith [h.2]))
  obtain ⟨-, m2⟩ := middlePlace_mem b (Z := Z) (by linarith [h.1])
  rw [← columnPlace_of_ge b false (by linarith [h.1])] at hu
  have hp := mul_pos scale_pos (gap_pos (segment b Z))
  simp only [place]
  refine ⟨fun e => ?_, by linarith⟩
  rcases le_or_gt Z (poleLevel b - 1 / 5) with hZ | hZ
  · rw [middlePlace_of_le b hZ] at e
    have := (legPlace_mem b Z).1
    rw [hε] at this e
    linarith
  · rw [legPlace_of_ge b (by linarith)] at e
    have : (6 : ℝ) * scale < legTarget b := by cases b <;> norm_num [legTarget, hε]
    linarith

/-- The ribbons of the slice do not meet. -/
theorem slice_apart (r r' : Ribbon) (hr : ∀ b a, r ≠ column b a) (hr' : ∀ b a, r' ≠ column b a)
    {Z : ℝ} (h : Z ∈ Icc r.ends.1 r.ends.2) (h' : Z ∈ Icc r'.ends.1 r'.ends.2)
    (e : r.place Z = r'.place Z) : r = r' := by
  have hε : scale = 1 / 100 := rfl
  have legF : -(27 / 20) ≤ Z → (leg false).place Z = 2 := fun hZ => by
    simp only [place]
    rw [legPlace_of_ge false (by norm_num [poleLevel]; linarith)]
    rfl
  have outF : -(4 / 5) ≤ Z → (out false).place Z = 1 := outPlace_south_of_ge
  have legT : (leg true).place Z ≤ 1 / 2 := by
    simpa [place, legTarget] using (legPlace_mem true Z).2
  have outT : (out true).place Z = 2 * scale := outPlace_north Z
  have midT := fun hm => (middle_ne_leg true (Z := Z) hm).2
  have outF' := (outPlace_south_mem Z).2
  have legT' : 13 / 20 ≤ Z → (leg true).place Z = 1 / 2 := fun hZ => by
    simp only [place]
    rw [legPlace_of_ge true (by norm_num [poleLevel]; linarith)]
    rfl
  rcases r with ⟨b, a⟩ | b | b | b
  · exact absurd rfl (hr b a)
  all_goals rcases r' with ⟨b', a⟩ | b' | b' | b'
  all_goals first | exact absurd rfl (hr' b' a) | (cases b <;> cases b')
  all_goals first
    | rfl
    | (exfalso
       simp only [ends, poleLevel, mem_Icc, hε, Bool.false_eq_true, if_false, if_true] at h h'
       linarith [h.1, h.2, h'.1, h'.2])
    | exact absurd e (middle_ne_leg _ h).1
    | exact absurd e.symm (middle_ne_leg _ h').1
    | skip
  all_goals exfalso
  all_goals simp only [ends, poleLevel, mem_Icc, hε, Bool.false_eq_true, if_false, if_true] at h h' midT
  all_goals
    first
      | (have := legF (by linarith [h.1, h'.1]); have := midT ⟨by linarith [h.1, h'.1],
          by linarith [h.2, h'.2]⟩; linarith)
      | (have := outF (by linarith [h.1, h'.1]); have := midT ⟨by linarith [h.1, h'.1],
          by linarith [h.2, h'.2]⟩; linarith)
      | (have := legF (by linarith [h.1, h'.1]); simp only [place] at *; linarith)
      | (have := outF (by linarith [h.1, h'.1]); simp only [place] at *; done)
      | (have := legT' (by linarith [h.1, h'.1]); simp only [place] at *; linarith)

theorem elevation_eq_of_depth {r r' : Ribbon} {Z : ℝ} (hd : r.depth Z = r'.depth Z)
    (hp : r.place Z = r'.place Z) : r.elevation Z = r'.elevation Z := by
  simp only [depth, drawDepth, hp] at hd
  linarith

/-- **The ribbons do not meet.** -/
theorem apart (r r' : Ribbon) {Z : ℝ} (h : Z ∈ Icc r.ends.1 r.ends.2)
    (h' : Z ∈ Icc r'.ends.1 r'.ends.2) (hd : r.depth Z = r'.depth Z)
    (hp : r.place Z = r'.place Z) : r = r' := by
  have he := elevation_eq_of_depth hd hp
  have key : ∀ b a (s : Ribbon), (∀ b' a', s ≠ column b' a') →
      Z ∈ Icc (column b a).ends.1 (column b a).ends.2 → Z ∈ Icc s.ends.1 s.ends.2 →
      (column b a).elevation Z = s.elevation Z → (column b a).place Z ≠ s.place Z := by
    intro b a s hs h1 h2 he' hp'
    have h0 : s.elevation Z = 0 := by
      rcases s with ⟨b', a'⟩ | b' | b' | b'
      exacts [absurd rfl (hs b' a'), rfl, rfl, rfl]
    obtain rfl := eq_end_of_elevation h1 (he'.trans h0)
    exact end_ne_slice b a s hs h2 hp'.symm
  by_cases hc : ∃ b a, r = column b a
  · obtain ⟨b, a, rfl⟩ := hc
    by_cases hc' : ∃ b' a', r' = column b' a'
    · obtain ⟨b', a', rfl⟩ := hc'
      by_cases haa : a = a'
      · subst haa
        cases b <;> cases b' <;> first | rfl | exfalso
        · exact (columnPlace_ne a (segment_le_one h)).ne hp.symm
        · exact (columnPlace_ne a (segment_le_one h')).ne hp
      · exfalso
        have h0 : (column b a).elevation Z = 0 ∧ (column b' a').elevation Z = 0 := by
          have := level_nonneg (segment b Z)
          have := level_nonneg (segment b' Z)
          rcases Bool.eq_false_or_eq_true a with rfl | rfl <;>
            rcases Bool.eq_false_or_eq_true a' with rfl | rfl <;>
            first
              | exact absurd rfl haa
              | (simp only [elevation, level_false] at he ⊢; constructor <;> linarith)
        have e1 := eq_end_of_elevation h h0.1
        have e2 := eq_end_of_elevation h' h0.2
        obtain rfl : b = b' := by
          cases b <;> cases b' <;> first | rfl | (norm_num [e1, poleLevel, scale] at e2)
        subst e1
        simp only [place, columnPlace_end] at hp
        have := scale_pos
        cases a <;> cases a' <;>
          first
            | exact haa rfl
            | (simp only [Bool.false_eq_true, if_false, if_true] at hp; linarith)
    · exact absurd hp (key b a r' (fun b' a' e => hc' ⟨b', a', e⟩) h h' he)
  · by_cases hc' : ∃ b' a', r' = column b' a'
    · obtain ⟨b', a', rfl⟩ := hc'
      exact absurd hp.symm (key b' a' r (fun b a e => hc ⟨b, a, e⟩) h' h he.symm)
    · exact slice_apart r r' (fun b a e => hc ⟨b, a, e⟩) (fun b a e => hc' ⟨b, a, e⟩) h h' hp

end Ribbon

namespace Rect

/-- The columns pass a rectangle over or under the pole at the place where they stand. -/
theorem column_stand (b above : Bool) {Z : ℝ} (h₁ : -(12 / 5) ≤ Z)
    (h₂ : Z ≤ poleLevel b - 1 / 5) :
    columnPlace b above Z = stand b + if above then 0 else 2 * scale := by
  rw [columnPlace_of_ge b above h₁]
  exact standPlace_of_le b above (segment_le_iff.2 (h₂.trans (by rw [scale]; linarith)))

/-- The ribbon `r` passes the rectangle `c` on the level `Z` outside its sides or ends there. -/
abbrev Passes (r : Ribbon) (c : Rect) (Z : ℝ) : Prop :=
  Z ∈ Icc r.ends.1 r.ends.2 → Z ∈ Icc c.sides.2.1 c.sides.2.2 →
    r.place Z ∈ Icc c.sides.1.1 c.sides.1.2 →
      (r ∈ c.below ∧ Z = r.ends.2) ∨ (r ∈ c.above ∧ Z = r.ends.1)

theorem avoid_column (b a : Bool) (c : Rect) (Z : ℝ) : Passes (.column b a) c Z := by
  intro ⟨h1, h2⟩ ⟨c1, c2⟩ ⟨X1, X2⟩
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩ <;> cases u <;> cases b <;> cases a <;>
    simp only [Ribbon.ends, sides, poleLevel, stand, hε, Bool.false_eq_true, if_false,
      if_true] at h1 h2 c1 c2 X1 X2 <;>
    first
    | (exfalso; linarith)
    | (left; refine ⟨by simp [below], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)
    | (right; refine ⟨by simp [above], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)
    | (exfalso; simp only [Ribbon.place] at X1 X2
       rw [columnPlace_of_le _ _ (by linarith)] at X1 X2
       simp only [bottomPlace, hε, Bool.false_eq_true, if_false, if_true] at X1 X2
       linarith)
    | (exfalso; simp only [Ribbon.place] at X1 X2
       rw [column_stand _ _ (by linarith) (by norm_num [poleLevel]; linarith)] at X1 X2
       simp only [stand, hε, Bool.false_eq_true, if_false, if_true] at X1 X2
       linarith)

theorem avoid_middle (b : Bool) (c : Rect) (Z : ℝ) : Passes (.middle b) c Z := by
  intro ⟨h1, h2⟩ ⟨c1, c2⟩ ⟨X1, X2⟩
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩ <;> cases u <;> cases b <;>
    simp only [Ribbon.ends, sides, poleLevel, stand, hε, Bool.false_eq_true, if_false,
      if_true] at h1 h2 c1 c2 X1 X2 <;>
    first
    | (exfalso; linarith)
    | (left; refine ⟨by simp [below], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)
    | (right; refine ⟨by simp [above], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)

theorem avoid_leg (b : Bool) (c : Rect) (Z : ℝ) : Passes (.leg b) c Z := by
  intro ⟨h1, h2⟩ ⟨c1, c2⟩ ⟨X1, X2⟩
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩ <;> cases u <;> cases b <;>
    simp only [Ribbon.ends, sides, poleLevel, stand, hε, Bool.false_eq_true, if_false,
      if_true] at h1 h2 c1 c2 X1 X2 <;>
    first
    | (exfalso; linarith)
    | (left; refine ⟨by simp [below], ?_⟩
       simp only [Ribbon.ends, poleLevel, Bool.false_eq_true, if_false, if_true]; linarith)
    | (right; refine ⟨by simp [above], ?_⟩
       simp only [Ribbon.ends, poleLevel, Bool.false_eq_true, if_false, if_true]; linarith)
    | (exfalso; simp only [Ribbon.place] at X1 X2
       rw [legPlace_of_ge _ (by norm_num [poleLevel]; linarith)] at X1 X2
       simp only [legTarget, Bool.false_eq_true, if_false, if_true] at X1 X2
       linarith)

theorem avoid_out (b : Bool) (c : Rect) (Z : ℝ) : Passes (.out b) c Z := by
  intro ⟨h1, h2⟩ ⟨c1, c2⟩ ⟨X1, X2⟩
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩ <;> cases u <;> cases b <;>
    simp only [Ribbon.ends, sides, poleLevel, stand, hε, Bool.false_eq_true, if_false,
      if_true] at h1 h2 c1 c2 X1 X2 <;>
    first
    | (exfalso; linarith)
    | (left; refine ⟨by simp [below], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)
    | (right; refine ⟨by simp [above], ?_⟩
       simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true]; linarith)
    | (exfalso; simp only [Ribbon.place] at X1 X2
       rw [outPlace_south_of_ge (by linarith)] at X1 X2
       linarith)
    | (exfalso; simp only [Ribbon.place] at X1 X2
       rw [outPlace_north, hε] at X1 X2
       linarith)

/-- **The ribbons meet the rectangles only at their ends.** -/
theorem avoid (r : Ribbon) (c : Rect) {Z : ℝ} : Passes r c Z :=
  match r with
  | .column b a => avoid_column b a c Z
  | .middle b => avoid_middle b c Z
  | .leg b => avoid_leg b c Z
  | .out b => avoid_out b c Z

end Rect

end DefectTQFT.FRS.SphereSketch

end
