/-
A placement of the column of two fields keeps the points of the column apart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Placement
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Target

/-!
# A placement of the column of two fields compared with the column

## Main results

* `DefectTQFT.FRS.FieldsColumn.IsFieldsPlacement.apart_ribbons`,
  `DefectTQFT.FRS.FieldsColumn.IsFieldsPlacement.apart_boxes`,
  `DefectTQFT.FRS.FieldsColumn.IsFieldsPlacement.apart_ribbon_box`: the three kinds of pairs.
* `DefectTQFT.FRS.FieldsColumn.IsFieldsPlacement.steep`: the velocities.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.FieldsColumn

/-- The square of a rectangle of a placement. -/
def placedSquare (Q Z : Option FieldsCoupon → ℝ → ℝ) (c : Option FieldsCoupon) (q : ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (1 / 2, Q c q.1, Z c q.2)

namespace IsFieldsPlacement

variable {P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q Z : Option FieldsCoupon → ℝ → ℝ}
  {Ψ : Bool → ℝ → ℝ}

/-- A lower height is earlier by either clock, if the clocks agree up to it. -/
theorem clock_lt (hP : IsFieldsPlacement P Q Z Ψ) {a b : Bool} {y y' : ℝ} (h : y < y')
    (hab : a = b ∨ y ≤ 21 / 4) : Ψ a y < Ψ b y' := by
  rcases hab with rfl | hy
  · exact hP.mono a h
  · have e : ∀ c, Ψ c y = Ψ false y := fun c => by
      cases c
      exacts [rfl, hP.agree y hy]
    exact ((e a).trans (e b).symm).trans_lt (hP.mono b h)

/-- The clocks agree up to the fan. -/
theorem clock_eq (hP : IsFieldsPlacement P Q Z Ψ) (a : Bool) {y : ℝ} (hy : y ≤ 21 / 4) :
    Ψ a y = Ψ false y := by
  cases a
  exacts [rfl, hP.agree y hy]

/-- Different heights keep two ribbons apart, if the clocks agree up to the lower. -/
theorem apart_heights (hP : IsFieldsPlacement P Q Z Ψ) {r r' : FieldsRibbon} {s s' : ℝ}
    (hr : r ≠ (true, .left)) (hr' : r' ≠ (true, .left)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : height r s ≠ height r' s')
    (hc : clock r.2 = clock r'.2 ∨ min (height r s) (height r' s') ≤ 21 / 4) :
    StageApart (P r s) (point centredFeet r s) (P r' s') (point centredFeet r' s') := by
  refine StageApart.of_level ?_
  rw [hP.height_eq r hr s hs, hP.height_eq r' hr' s' hs']
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨hP.clock_lt h (hc.imp_right fun hm => (min_eq_left h.le) ▸ hm),
      by simp only [point]; linarith⟩
  · exact Or.inr ⟨hP.clock_lt h (hc.imp Eq.symm fun hm => (min_eq_right h.le) ▸ hm),
      by simp only [point]; linarith⟩

/-- The line of `V` and the left leg of the pair. -/
theorem apart_crossing (hP : IsFieldsPlacement P Q Z Ψ) (b : Bool) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : height (b, .right) s = height (b, .pairLeft) s') :
    StageApart (P (b, .pairLeft) s') (point centredFeet (b, .pairLeft) s') (P (b, .right) s)
        (point centredFeet (b, .right) s) := by
  have hy := height_mem_span (r := (b, .pairLeft)) (by simp) hs'
  have hd := hP.planar b .pairLeft (by simp) (by simp) s' hs'
  have h32 : 3 / 2 ≤ height (b, .pairLeft) s' :=
    le_trans (by cases b <;> norm_num [span, FieldsRibbon.levels, CapRibbon.levels]) hy.1
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have h3 : height (b, .pairLeft) s' = 3 := by
      rw [← h, (height_eq_end (r := (b, .right)) (by simp)).2.2 rfl]
      cases b <;> rfl
    obtain rfl : s' = 1 := (height_eq_end (r := (b, .pairLeft)) (by simp)).2.1
      (h3.trans (by cases b <;> rfl))
    refine StageApart.of_side (Or.inl ⟨(hP.top_order b).2.1, ?_⟩)
    show pos centredFeet _ 1 < pos centredFeet _ 1
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), h, h3, place_high _ (by norm_num),
      place_high _ (by norm_num), CapRibbon.place_of_ge _ (by norm_num),
      CapRibbon.place_of_ge _ (by norm_num)]
    exact capHalf_lt.2 (by norm_num [CapRibbon.ends])
  · have hlo := ((hP.right_back b s hs).2 hlt (by linarith))
    refine StageApart.of_depth (by linarith) ?_
    by_cases hx : (point centredFeet (b, .pairLeft) s').2.1 = (point centredFeet (b, .right) s).2.1
    · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
      change pos centredFeet _ _ = pos centredFeet _ _ at hx
      rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), h, place_high _ (by linarith),
        place_high _ (by linarith)] at hx
      show FieldsRibbon.depth (b, .right) (height (b, .right) s) <
        FieldsRibbon.depth (b, .pairLeft) _
      rw [h, (FieldsRibbon.of_ge centredFeet (b, .right) (by linarith)).2,
        (FieldsRibbon.of_ge centredFeet (b, .pairLeft) (by linarith)).2]
      exact CapRibbon.pairLeft_over_right (capPlace_inj.1 (by
        simp only [capHalf] at hx
        linarith))
    · exact Or.inl hx

/-- A line of `V` and the right leg of its pair. -/
theorem apart_right_pair (hP : IsFieldsPlacement P Q Z Ψ) (b : Bool) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : height (b, .right) s = height (b, .pairRight) s') :
    StageApart (P (b, .right) s) (point centredFeet (b, .right) s) (P (b, .pairRight) s')
      (point centredFeet (b, .pairRight) s') := by
  have hy : (3 / 2 : ℝ) ≤ height (b, .pairRight) s' :=
    le_trans (by cases b <;> norm_num [span, FieldsRibbon.levels, CapRibbon.levels])
      (height_mem_span (r := (b, .pairRight)) (by simp) hs').1
  have hT : pos centredFeet (b, .right) s < pos centredFeet (b, .pairRight) s' := by
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), h, place_high _ (by linarith),
      place_high _ (by linarith)]
    refine capHalf_lt.2 ?_
    have := smoothStep_nonneg 2 (5 / 2) (height (b, .pairRight) s')
    have := smoothStep_le_one 2 (5 / 2) (height (b, .pairRight) s')
    simp only [CapRibbon.place, CapRibbon.ends]
    linarith
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · refine StageApart.of_side (Or.inl ⟨(hP.top_order b).2.2 s' hs' ?_, hT⟩)
    rw [← h, (height_eq_end (r := (b, .right)) (by simp)).2.2 rfl]
    cases b <;> rfl
  · exact StageApart.of_depth ((hP.planar b .pairRight (by simp) (by simp) s' hs').symm ▸
      ((hP.right_back b s hs).2 hlt (by linarith)).ne) (Or.inl hT.ne)

/-- The line of `U` and another item of its half. -/
theorem apart_left (hP : IsFieldsPlacement P Q Z Ψ) {c : CapRibbon}
    (hc : c = .pairLeft ∨ c = .pairRight ∨ c = .right) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : height (false, .left) s = height (false, c) s') :
    StageApart (P (false, .left) s) (point centredFeet (false, .left) s) (P (false, c) s')
        (point centredFeet (false, c) s') := by
  have hcl : c ≠ .left := by rcases hc with rfl | rfl | rfl <;> simp
  have hy : height (false, .left) s ∈ Icc (-6 : ℝ) 3 :=
    height_mem_span (r := (false, .left)) (by simp) hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have h3 : height (false, c) s' = 3 := by
      rw [← h, (height_eq_end (r := (false, .left)) (by simp)).2.2 rfl]
      rfl
    refine StageApart.of_side (Or.inl ⟨?_, ?_⟩)
    · obtain ⟨o1, o2, o3⟩ := hP.top_order false
      rcases hc with rfl | rfl | rfl
      · rwa [(height_eq_end (r := (false, .pairLeft)) (by simp)).2.1 h3]
      · exact (o1.trans o2).trans (o3 s' hs' h3)
      · rw [(height_eq_end (r := (false, .right)) (by simp)).2.1 h3]
        exact o1.trans o2
    · show pos centredFeet _ 1 < pos centredFeet _ s'
      rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp [hcl]), h, h3, place_high _ (by norm_num),
        place_high _ (by norm_num), CapRibbon.place_of_ge _ (by norm_num),
        CapRibbon.place_of_ge _ (by norm_num)]
      refine capHalf_lt.2 ?_
      rcases hc with rfl | rfl | rfl <;> norm_num [CapRibbon.ends]
  have hz : -1 < height (false, .left) s → height (false, .left) s ≤ 3 →
      pos centredFeet (false, .left) s < pos centredFeet (false, c) s' := by
    intro h1 _
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp [hcl]), h, place_high _ (by linarith),
      place_high _ (by linarith)]
    refine capHalf_lt.2 ?_
    have := smoothStep_nonneg 2 (5 / 2) (height (false, c) s')
    have := smoothStep_le_one 2 (5 / 2) (height (false, c) s')
    rcases hc with rfl | rfl | rfl <;> simp only [CapRibbon.place, CapRibbon.ends] <;> linarith
  by_cases hp : c = .right
  · subst hp
    have hlo : (P (false, .right) s').1 < 1 / 2 := by
      rcases eq_or_lt_of_le hs'.2 with rfl | hlt'
      · exfalso
        rw [(height_eq_end (r := (false, .right)) (by simp)).2.2 rfl] at h
        exact hlt.ne ((height_eq_end (r := (false, .left)) (by simp)).2.1 h)
      · exact (hP.right_back false s' hs').2 hlt' (by linarith [hy.1])
    have hup := (hP.left_front false s hs).1
    refine StageApart.of_depth (by linarith) ?_
    by_cases hx : (point centredFeet (false, .left) s).2.1 = (point centredFeet
        (false, .right) s').2.1
    · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
      rcases le_or_gt (height (false, .left) s) (-1) with hle | hgt
      · change pos centredFeet _ _ = pos centredFeet _ _ at hx
        rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), ← h] at hx
        show FieldsRibbon.depth (false, .right) (height (false, .right) s') <
          FieldsRibbon.depth (false, .left) _
        rw [← h]
        exact FieldsRibbon.left_over_right centredFeet hle hx
      · exact absurd hx (hz hgt hy.2).ne
    · exact Or.inl hx
  · have h32 : 3 / 2 ≤ height (false, .left) s := by
      have := (height_mem_span (r := (false, c)) (by simp) hs').1
      rcases hc with rfl | rfl | rfl
      · exact h ▸ this
      · exact h ▸ this
      · exact absurd rfl hp
    have hd := hP.planar false c hcl hp s' hs'
    have hup := (hP.left_front false s hs).2 hlt (by
      rw [hP.height_eq _ (by simp) s hs]
      exact (hP.mono false).monotone (by linarith))
    exact StageApart.of_depth (by linarith) (Or.inl (hz (by linarith) hy.2).ne)

/-- The column of an item in its cap: left of the middle, there, or right of it. -/
def side : CapRibbon → Option (Fin 3)
  | .pairLeft => some 0
  | .out => some 0
  | .fanLeft => some 0
  | .exit => some 1
  | .fanRight => some 2
  | .pairRight => some 2
  | _ => none

/-- Items in different columns of a cap stay apart. -/
theorem apart_sides (hP : IsFieldsPlacement P Q Z Ψ) (b : Bool) {c c' : CapRibbon} {i j : Fin 3}
    (hc : side c = some i) (hc' : side c' = some j) (hij : i < j) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    StageApart (P (b, c) s) (point centredFeet (b, c) s) (P (b, c') s') (point centredFeet
        (b, c') s') := by
  have key : ∀ {c : CapRibbon} {i : Fin 3}, side c = some i → ∀ t ∈ Icc (0 : ℝ) 1,
      (i = 0 → (P (b, c) t).2.1 < middle b ∧ pos centredFeet (b, c) t < middle b) ∧
      (i = 1 → (P (b, c) t).2.1 = middle b ∧ pos centredFeet (b, c) t = middle b) ∧
      (i = 2 → middle b < (P (b, c) t).2.1 ∧ middle b < pos centredFeet (b, c) t) := by
    intro c i hi t ht
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.of_middle b t ht
    have hne : (b, c) ≠ ((true, .left) : FieldsRibbon) := by
      rintro e
      obtain rfl : c = .left := congrArg Prod.snd e
      simp [side] at hi
    have hy : -1 ≤ height (b, c) t := by
      refine le_trans ?_ (height_mem_span hne ht).1
      cases c <;> simp [side] at hi <;> cases b <;>
        norm_num [span, FieldsRibbon.levels, CapRibbon.levels]
    rw [pos_of_ne _ hne, place_high _ hy, ← capHalf_zero]
    have := smoothStep_nonneg 2 (5 / 2) (height (b, c) t)
    have := smoothStep_le_one 2 (5 / 2) (height (b, c) t)
    rw [← capHalf_zero] at a1 a2 a3 a4 a5 a6
    cases c <;> simp [side] at hi <;> subst hi <;> refine ⟨?_, ?_, ?_⟩ <;> intro e <;>
      first
        | (exfalso; revert e; decide)
        | (simp only [capHalf, capPlace, CapRibbon.place, CapRibbon.ends] at *
           constructor <;> linarith)
  obtain ⟨k0, k1, k2⟩ := key hc s hs
  obtain ⟨l0, l1, l2⟩ := key hc' s' hs'
  refine StageApart.of_side (Or.inl ?_)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact ⟨(k0 rfl).1.trans_le (l1 rfl).1.ge, (k0 rfl).2.trans_le (l1 rfl).2.ge⟩
    | exact ⟨(k0 rfl).1.trans (l2 rfl).1, (k0 rfl).2.trans (l2 rfl).2⟩
    | exact ⟨(k1 rfl).1.trans_lt (l2 rfl).1, (k1 rfl).2.trans_lt (l2 rfl).2⟩

/-- Two neighbours at one height in a column of a cap. -/
theorem apart_neighbours (hP : IsFieldsPlacement P Q Z Ψ) (b : Bool) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    (height (b, .out) s = height (b, .fanLeft) s' →
      StageApart (P (b, .out) s) (point centredFeet (b, .out) s) (P (b, .fanLeft) s')
          (point centredFeet (b, .fanLeft) s')) ∧
    (height (b, .fanRight) s = height (b, .pairRight) s' →
      StageApart (P (b, .fanRight) s) (point centredFeet (b, .fanRight) s) (P (b, .pairRight) s')
        (point centredFeet (b, .pairRight) s')) := by
  have hy : ∀ (c : CapRibbon), c = .fanLeft ∨ c = .fanRight → ∀ t ∈ Icc (0 : ℝ) 1,
      21 / 4 ≤ height (b, c) t := fun c hc t ht => by
    refine le_trans ?_ (height_mem_span (r := (b, c)) (by rcases hc with rfl | rfl <;> simp) ht).1
    rcases hc with rfl | rfl <;> cases b <;>
      norm_num [span, FieldsRibbon.levels, CapRibbon.levels]
  constructor <;> intro h
  · refine StageApart.of_side (Or.inl ⟨hP.out_fan b s hs s' hs' h, ?_⟩)
    have := hy .fanLeft (Or.inl rfl) s' hs'
    show pos centredFeet _ s < pos centredFeet _ s'
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), h, place_high _ (by linarith),
      place_high _ (by linarith), CapRibbon.place_of_ge _ (by linarith),
      CapRibbon.place_of_ge _ (by linarith)]
    exact capHalf_lt.2 (by norm_num [CapRibbon.ends])
  · refine StageApart.of_side (Or.inl ⟨hP.fan_pair b s' hs' s hs h, ?_⟩)
    have := hy .fanRight (Or.inr rfl) s hs
    show pos centredFeet _ s < pos centredFeet _ s'
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp), ← h, place_high _ (by linarith),
      place_high _ (by linarith), CapRibbon.place_of_ge _ (by linarith),
      CapRibbon.place_of_ge _ (by linarith)]
    exact capHalf_lt.2 (by norm_num [CapRibbon.ends])

/-- Two ribbons of one half, neither the turning line. -/
theorem apart_same_half (hP : IsFieldsPlacement P Q Z Ψ) (b : Bool) (c c' : CapRibbon)
    (hc : (b, c) ≠ ((true, .left) : FieldsRibbon)) (hc' : (b, c') ≠ ((true, .left) : FieldsRibbon))
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : (c, s) ≠ (c', s')) :
    StageApart (P (b, c) s) (point centredFeet (b, c) s) (P (b, c') s') (point centredFeet
        (b, c') s') := by
  rcases eq_or_ne c c' with rfl | hcc
  · have hss : s ≠ s' := fun e => hne (by rw [e])
    refine hP.apart_heights hc hc hs hs' ?_ (Or.inl rfl)
    rcases lt_or_gt_of_ne hss with h | h
    exacts [(height_strictMono hc h).ne, (height_strictMono hc h).ne']
  have hh := height_mem_span hc hs
  have hh' := height_mem_span hc' hs'
  by_cases heq : height (b, c) s = height (b, c') s'
  swap
  · by_cases hlow : clock c = clock c' ∨ min (height (b, c) s) (height (b, c') s') ≤ 21 / 4
    · exact hP.apart_heights hc hc' hs hs' heq hlow
    obtain ⟨hk, hlow⟩ := not_or.1 hlow
    rw [not_le, lt_min_iff] at hlow
    cases c <;> cases c' <;> first
      | exact absurd rfl hk
      | exact hP.apart_sides b (i := 0) (j := 2) rfl rfl (by decide) hs hs'
      | exact hP.apart_sides b (i := 1) (j := 2) rfl rfl (by decide) hs hs'
      | exact (hP.apart_sides b (i := 0) (j := 2) rfl rfl (by decide) hs' hs).symm
      | exact (hP.apart_sides b (i := 1) (j := 2) rfl rfl (by decide) hs' hs).symm
      | (exfalso; cases b <;>
          simp only [span, FieldsRibbon.levels, CapRibbon.levels, mem_Icc] at hh hh' <;> linarith)
  cases c <;> cases c' <;> first
    | exact absurd rfl hcc
    | (exfalso; cases b <;>
        simp only [span, FieldsRibbon.levels, CapRibbon.levels, mem_Icc] at hh hh' <;> linarith)
    | (cases b <;> first
        | exact absurd rfl hc
        | exact absurd rfl hc'
        | exact hP.apart_left (by simp) hs hs' heq
        | exact (hP.apart_left (by simp) hs' hs heq.symm).symm)
    | exact (hP.apart_crossing b hs hs' heq).symm
    | exact hP.apart_crossing b hs' hs heq.symm
    | exact hP.apart_right_pair b hs hs' heq
    | exact (hP.apart_right_pair b hs' hs heq.symm).symm
    | exact (hP.apart_neighbours b hs hs').1 heq
    | exact ((hP.apart_neighbours b hs' hs).1 heq.symm).symm
    | exact (hP.apart_neighbours b hs hs').2 heq
    | exact ((hP.apart_neighbours b hs' hs).2 heq.symm).symm
    | exact hP.apart_sides b (i := 0) (j := 1) rfl rfl (by decide) hs hs'
    | exact hP.apart_sides b (i := 0) (j := 2) rfl rfl (by decide) hs hs'
    | exact hP.apart_sides b (i := 1) (j := 2) rfl rfl (by decide) hs hs'
    | exact (hP.apart_sides b (i := 0) (j := 1) rfl rfl (by decide) hs' hs).symm
    | exact (hP.apart_sides b (i := 0) (j := 2) rfl rfl (by decide) hs' hs).symm
    | exact (hP.apart_sides b (i := 1) (j := 2) rfl rfl (by decide) hs' hs).symm

/-- A line of the left half and one of the right half, neither the turning line. -/
theorem apart_halves (hP : IsFieldsPlacement P Q Z Ψ) (c : CapRibbon) {c' : CapRibbon}
    (hc' : c' ≠ .left) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    StageApart (P (false, c) s) (point centredFeet (false, c) s) (P (true, c') s')
        (point centredFeet (true, c') s') := by
  refine StageApart.of_side (Or.inl ⟨?_, ?_⟩)
  · refine lt_of_le_of_lt ?_ (hP.second_half c' hc' s' hs')
    by_cases hc : c = .left
    · exact hc ▸ (hP.middle_lines s hs).1
    · exact (hP.first_half c hc s hs).le
  · show pos centredFeet _ s < pos centredFeet _ s'
    rw [pos_of_ne _ (by simp), pos_of_ne _ (by simp [hc'])]
    refine lt_of_le_of_lt ?_ (lt_trans (by norm_num : (1 / 2 : ℝ) < 7 / 12)
      ((place_centred _).2.1 c' hc'))
    by_cases hc : c = .left
    · exact hc ▸ (place_centred _).2.2.1
    · exact ((place_centred _).1 c hc).le

/-- The turning line and a line of the first half. -/
theorem apart_turn_first (hP : IsFieldsPlacement P Q Z Ψ) (c : CapRibbon) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    StageApart (P (false, c) s') (point centredFeet (false, c) s') (P (true, .left) s)
        (point centredFeet (true, .left) s) := by
  have hT : 1 / 2 ≤ pos centredFeet (true, .left) s ∧
      (1 / 15 < s → 1 / 2 < pos centredFeet (true, .left) s) := by
    rw [pos_turning]
    refine ⟨?_, fun h => ?_⟩
    · linarith [smoothStep_nonneg (1 / 12) (7 / 12) (5 / 4 * s)]
    · have h12 : (1 / 12 : ℝ) < 5 / 4 * s := by linarith
      have := smoothStep_lt (a := 1 / 12) (b := 7 / 12) (c := min (5 / 4 * s) (1 / 3))
        (s := 1 / 12) (t := 5 / 4 * s) (by norm_num)
        ⟨lt_min h12 (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        (lt_min h12 (by norm_num)) (min_le_left _ _)
      rw [smoothStep_of_le (by norm_num) le_rfl] at this
      linarith
  have hD := (hP.middle_lines s hs).2
  by_cases hc : c = .left
  swap
  · exact StageApart.of_side (Or.inl ⟨(hP.first_half c hc s' hs').trans_le hD, by
      show pos centredFeet _ s' < pos centredFeet _ s
      rw [pos_of_ne _ (by simp)]
      exact ((place_centred _).1 c hc).trans_le hT.1⟩)
  subst hc
  have hy : (-6 : ℝ) ≤ height (false, .left) s' :=
    (height_mem_span (r := (false, .left)) (by simp) hs').1
  have hU : Ψ false (-7) < (P (false, .left) s').2.2 := by
    rw [hP.height_eq _ (by simp) s' hs']
    exact hP.mono false (by linarith)
  have hD' := (hP.middle_lines s' hs').1
  have hT' : pos centredFeet (false, .left) s' ≤ 1 / 2 := by
    rw [pos_of_ne _ (by simp)]
    exact (place_centred _).2.2.1
  rcases le_or_gt s (1 / 15) with hle | hgt
  · refine StageApart.of_level (Or.inr ⟨((hP.turn_start s hs).1 hle).trans_lt hU, ?_⟩)
    show (height (true, .left) s + 11) / 18 < (height (false, .left) s' + 11) / 18
    linarith [((height_turning hs).2.2 (by linarith)).1]
  · refine ⟨?_, Or.inl (hT'.trans_lt (hT.2 hgt)).ne, Or.inl (hT'.trans_lt (hT.2 hgt)).ne⟩
    rcases hD.eq_or_lt with e | hlt
    · exact Or.inr (Or.inr (((hP.turn_start s hs).2 e.symm).trans_lt hU).ne')
    · exact Or.inl (Or.inl ⟨hD'.trans_lt hlt, hT'.trans_lt (hT.2 hgt)⟩)

/-- The turning line and a line of its half. -/
theorem apart_turn_second (hP : IsFieldsPlacement P Q Z Ψ) {c : CapRibbon} (hc : c ≠ .left)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    StageApart (P (true, .left) s) (point centredFeet (true, .left) s) (P (true, c) s')
        (point centredFeet (true, c) s') := by
  have hT : pos centredFeet (true, .left) s < pos centredFeet (true, c) s' := by
    rw [pos_turning, pos_of_ne _ (by simp [hc])]
    refine lt_of_le_of_lt ?_ ((place_centred _).2.1 c hc)
    linarith [smoothStep_le_one (1 / 12) (7 / 12) (5 / 4 * s)]
  refine ⟨?_, Or.inl hT.ne, Or.inl hT.ne⟩
  rcases ne_or_eq (P (true, .left) s).2.2 (P (true, c) s').2.2 with hz | hz
  · exact Or.inr (Or.inr hz)
  obtain ⟨t1, t2, t3⟩ := hP.turn_above s hs
  rw [hP.height_eq _ (by simp [hc]) s' hs'] at hz
  have hy := height_mem_span (r := (true, c)) (by simp [hc]) hs'
  have hle : height (true, c) s' ≤ 3 := by
    by_contra hgt
    exact (hP.clock_lt (a := false) (b := clock c) (not_le.1 hgt) (Or.inr (by norm_num))).not_ge
      (hz ▸ t2)
  have hz' : (P (true, .left) s).2.2 = Ψ false (height (true, c) s') :=
    hz.trans (hP.clock_eq _ (by linarith))
  rcases hle.eq_or_lt with h3 | hlt3
  · obtain rfl : s = 1 := t3.1 (hz'.trans (congrArg _ h3))
    refine Or.inl (Or.inl ⟨?_, hT⟩)
    obtain ⟨o1, o2, o3⟩ := hP.top_order true
    cases c <;> first
      | exact absurd rfl hc
      | (exfalso; simp only [span, FieldsRibbon.levels, CapRibbon.levels, mem_Icc] at hy; linarith)
      | exact (o1.trans o2).trans (o3 s' hs' h3)
      | (rw [(height_eq_end (r := (true, .pairLeft)) (by simp)).2.1 h3]; exact o1)
      | (rw [(height_eq_end (r := (true, .right)) (by simp)).2.1 h3]; exact o1.trans o2)
  · refine Or.inr (Or.inl ?_)
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e =>
      (hP.mono false hlt3).ne (hz'.symm.trans (t3.2 e))
    have hup := hP.left_front true s hs
    have hs1' : s' < 1 ∨ c ≠ .right := by
      by_cases hcr : c = .right
      · subst hcr
        exact Or.inl (lt_of_le_of_ne hs'.2 fun e => hlt3.ne
          ((height_eq_end (r := (true, .right)) (by simp)).2.2 e))
      · exact Or.inr hcr
    by_cases hcr : c = .right
    · subst hcr
      have h8 : -8 < height (true, .right) s' := by
        by_contra hn
        exact ((hP.mono false).monotone (not_lt.1 hn)).not_gt (hz' ▸ t1)
      linarith [hup.1, (hP.right_back true s' hs').2 (hs1'.resolve_right (by simp)) h8]
    · have h32 : 3 / 2 ≤ height (true, c) s' := by
        refine le_trans ?_ hy.1
        cases c <;> first
          | exact absurd rfl hc
          | exact absurd rfl hcr
          | norm_num [span, FieldsRibbon.levels, CapRibbon.levels]
      have := hup.2 hs1 (hz' ▸ (hP.mono false).monotone (by linarith))
      linarith [hP.planar true c hc hcr s' hs']

/-- Two points of the turning line. -/
theorem apart_turn (hP : IsFieldsPlacement P Q Z Ψ) (hsm : ContDiff ℝ ∞ (P (true, .left)))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    StageApart (P (true, .left) s) (point centredFeet (true, .left) s) (P (true, .left) t)
      (point centredFeet (true, .left) t) := by
  have hd : ∀ x, HasDerivAt (fun u => (P (true, .left) u).2.2)
      (deriv (P (true, .left)) x).2.2 x := fun x =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt x (hsm.differentiable (by simp) x).hasDerivAt
  have hc : Continuous fun u => (P (true, .left) u).2.2 :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → Icc a b ⊆ Icc (0 : ℝ) 1 := fun ha hb _ hx =>
    ⟨ha.trans hx.1, hx.2.trans hb⟩
  by_cases hout : t ≤ 1 / 15 ∨ 7 / 15 ≤ s
  · refine StageApart.of_level ?_
    rcases hout with h | h
    · refine Or.inr ⟨strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) (1 / 15)) hc.continuousOn
        (fun x hx => ?_) ⟨hs.1, hst.le.trans h⟩ ⟨ht.1, h⟩ hst, ?_⟩
      · rw [(hd x).deriv]
        exact (hP.turn_velocity x (hsub le_rfl (by norm_num) (interior_subset hx))).2.1
          (interior_subset hx).2
      · simp only [point, height, quadHeight]
        nlinarith [mul_pos (sub_pos.2 hst) (show 0 < 15 - 25 * (s + t) by linarith)]
    · refine Or.inl ⟨strictMonoOn_of_deriv_pos (convex_Icc (7 / 15 : ℝ) 1) hc.continuousOn
        (fun x hx => ?_) ⟨h, hs.2⟩ ⟨h.trans hst.le, ht.2⟩ hst, ?_⟩
      · rw [(hd x).deriv]
        exact (hP.turn_velocity x (hsub (by norm_num) le_rfl (interior_subset hx))).2.2
          (interior_subset hx).1
      · simp only [point, height, quadHeight]
        nlinarith [mul_pos (sub_pos.2 hst) (show 0 < 25 * (s + t) - 15 by linarith)]
  obtain ⟨h1, h2⟩ := not_or.1 hout
  rw [not_le] at h1 h2
  have hT : pos centredFeet (true, .left) s < pos centredFeet (true, .left) t := by
    have := smoothStep_lt (a := 1 / 12) (b := 7 / 12)
      (c := (max (5 / 4 * s) (1 / 12) + min (5 / 4 * t) (7 / 12)) / 2)
      (s := 5 / 4 * s) (t := 5 / 4 * t) (by norm_num) ?_ ?_ ?_
    · rw [pos_turning, pos_turning]
      linarith
    all_goals
      have a1 : max (5 / 4 * s) (1 / 12) < min (5 / 4 * t) (7 / 12) :=
        max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
      have := le_max_left (5 / 4 * s) (1 / 12)
      have := le_max_right (5 / 4 * s) (1 / 12)
      have := min_le_left (5 / 4 * t) (7 / 12)
      have := min_le_right (5 / 4 * t) (7 / 12)
    · exact ⟨by linarith, by linarith⟩
    · linarith
    · linarith
  refine ⟨?_, Or.inl hT.ne, Or.inl hT.ne⟩
  rcases ne_or_eq (P (true, .left) s).2.2 (P (true, .left) t).2.2 with hz | hz
  · exact Or.inr (Or.inr hz)
  · exact Or.inl (Or.inl ⟨hP.turn_order s hs t ht hst hz, hT⟩)

/-- **Two points of a placement stay apart with those of the column.** -/
theorem apart_ribbons (hP : IsFieldsPlacement P Q Z Ψ) (hsm : ContDiff ℝ ∞ (P (true, .left)))
    (r r' : FieldsRibbon) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hne : (r, s) ≠ (r', s')) : StageApart (P r s) (point centredFeet r s) (P r' s')
        (point centredFeet r' s') := by
  obtain ⟨b, c⟩ := r
  obtain ⟨b', c'⟩ := r'
  by_cases hu : (b, c) = ((true, .left) : FieldsRibbon) <;>
    by_cases hu' : (b', c') = ((true, .left) : FieldsRibbon)
  · cases hu
    cases hu'
    rcases lt_trichotomy s s' with h | h | h
    · exact hP.apart_turn hsm hs hs' h
    · exact absurd (by rw [h]) hne
    · exact (hP.apart_turn hsm hs' hs h).symm
  · cases hu
    cases b'
    · exact (hP.apart_turn_first c' hs hs').symm
    · exact hP.apart_turn_second (fun e => hu' (by rw [e])) hs hs'
  · cases hu'
    cases b
    · exact hP.apart_turn_first c hs' hs
    · exact (hP.apart_turn_second (fun e => hu (by rw [e])) hs' hs).symm
  · by_cases hb : b = b'
    · subst hb
      exact hP.apart_same_half b c c' hu hu' hs hs' fun e => hne (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rfl)
    · cases b <;> cases b' <;> first
        | exact absurd rfl hb
        | exact hP.apart_halves c (fun e => hu' (by rw [e])) hs hs'
        | exact (hP.apart_halves c' (fun e => hu (by rw [e])) hs' hs).symm

/-- The rectangle `c` of the placement as an upright box. -/
theorem isUprightBox (hP : IsFieldsPlacement P Q Z Ψ) (c : Option FieldsCoupon) :
    IsUprightBox (fun q => ((1 : ℝ) / 2, Q c q.1, Z c q.2)) (Q c) (Z c) :=
  ⟨fun _ => rfl, hP.box_smooth c, fun x hx => (hP.box_rising c x hx).1,
    fun x hx => (hP.box_rising c x hx).2⟩

/-- The level of a time in a rectangle of the column. -/
def boxHeight (c : Option FieldsCoupon) (t : ℝ) : ℝ :=
  (rect centredFeet c).2.1 + ((rect centredFeet c).2.2 - (rect centredFeet c).2.1) * t

theorem boxHeight_mem (c : Option FieldsCoupon) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxHeight c t ∈ Icc (rect centredFeet c).2.1 (rect centredFeet c).2.2 := by
  obtain ⟨-, -, -, -, h, -⟩ := rect_bounds centredFeet c
  obtain ⟨h0, h1⟩ := ht
  simp only [boxHeight]
  constructor <;> nlinarith

/-- Different heights keep two rectangles apart, if the clocks agree up to the lower. -/
theorem apart_box_heights (hP : IsFieldsPlacement P Q Z Ψ) {c c' : Option FieldsCoupon}
    {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : boxHeight c q.2 < boxHeight c' q'.2)
    (hc : boxClock c = boxClock c' ∨ boxHeight c q.2 ≤ 21 / 4) :
    StageApart (placedSquare Q Z c q) (square centredFeet c q) (placedSquare Q Z c' q')
        (square centredFeet c' q') := by
  refine StageApart.of_level (Or.inl ⟨?_, ?_⟩)
  · show Z c q.2 < Z c' q'.2
    rw [hP.box_eq c _ hq.2, hP.box_eq c' _ hq'.2]
    exact hP.clock_lt h hc
  · simp only [boxHeight] at h
    simp only [square]
    linarith

/-- The sides of two rectangles in the same order keep them apart. -/
theorem apart_box_places (hP : IsFieldsPlacement P Q Z Ψ) {c c' : Option FieldsCoupon}
    {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare) (h : Q c 1 < Q c' 0)
    (hT : (rect centredFeet c).1.2 < (rect centredFeet c').1.1) :
    StageApart (placedSquare Q Z c q) (square centredFeet c q) (placedSquare Q Z c' q')
        (square centredFeet c' q') := by
  refine StageApart.of_side (Or.inl ⟨?_, ?_⟩)
  · exact ((hP.isUprightBox c).strictMonoOn.1.monotoneOn hq.1 (right_mem_Icc.2 zero_le_one)
      hq.1.2).trans_lt (h.trans_le ((hP.isUprightBox c').strictMonoOn.1.monotoneOn
        (left_mem_Icc.2 zero_le_one) hq'.1 hq'.1.1))
  · exact ((square_bounds centredFeet c hq).1.2.trans_lt hT).trans_le
      (square_bounds centredFeet c' hq').1.1

/-- **Two rectangles of a placement stay apart with those of the column.** -/
theorem apart_boxes (hP : IsFieldsPlacement P Q Z Ψ) {c c' : Option FieldsCoupon} (hcc : c ≠ c')
    {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare) :
    StageApart (placedSquare Q Z c q) (square centredFeet c q) (placedSquare Q Z c' q')
        (square centredFeet c' q') := by
  have hy := boxHeight_mem c hq.2
  have hy' := boxHeight_mem c' hq'.2
  rcases c with _ | ⟨b, k⟩ <;> rcases c' with _ | ⟨b', k'⟩
  · exact absurd rfl hcc
  · refine hP.apart_box_heights hq hq' ?_ (Or.inr (hy.2.trans (by norm_num [rect])))
    refine lt_of_le_of_lt hy.2 (lt_of_lt_of_le ?_ hy'.1)
    cases k' <;> norm_num [rect, CapCoupon.rect]
  · refine (hP.apart_box_heights hq' hq ?_ (Or.inr (hy'.2.trans (by norm_num [rect])))).symm
    refine lt_of_le_of_lt hy'.2 (lt_of_lt_of_le ?_ hy.1)
    cases k <;> norm_num [rect, CapCoupon.rect]
  obtain ⟨m1, m2⟩ := hP.box_middle b
  by_cases hb : b = b'
  · subst hb
    cases k <;> cases k' <;> first
      | exact absurd rfl hcc
      | (refine hP.apart_box_heights hq hq' ?_ (Or.inr ?_) <;>
          simp only [rect, CapCoupon.rect, mem_Icc] at hy hy' <;> linarith)
      | (refine (hP.apart_box_heights hq' hq ?_ (Or.inr ?_)).symm <;>
          simp only [rect, CapCoupon.rect, mem_Icc] at hy hy' <;> linarith)
      | exact hP.apart_box_places hq hq' (m2.1.trans m2.2)
          (capHalf_lt.2 (by norm_num [CapCoupon.rect]))
      | exact (hP.apart_box_places hq' hq (m2.1.trans m2.2)
          (capHalf_lt.2 (by norm_num [CapCoupon.rect]))).symm
  · have key : ∀ k k' : CapCoupon, (rect centredFeet (some (false, k))).1.2 <
        (rect centredFeet (some (true, k'))).1.1 := fun k k' => by
      cases k <;> cases k' <;> norm_num [rect, CapCoupon.rect, capHalf, capHalfStart, capPlace]
    cases b <;> cases b' <;> first
      | exact absurd rfl hb
      | exact hP.apart_box_places hq hq' ((hP.box_halves k).1.trans (hP.box_halves k').2) (key k k')
      | exact (hP.apart_box_places hq' hq ((hP.box_halves k').1.trans (hP.box_halves k).2)
          (key k' k)).symm

/-- A ribbon left of a rectangle. -/
theorem apart_before_box (hP : IsFieldsPlacement P Q Z Ψ) {r : FieldsRibbon} {s : ℝ}
    {c : Option FieldsCoupon} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : (P r s).2.1 < Q c 0)
    (hT : pos centredFeet r s < (rect centredFeet c).1.1) :
    StageApart (P r s) (point centredFeet r s) (placedSquare Q Z c q) (square centredFeet c q) :=
  StageApart.of_side (Or.inl ⟨h.trans_le ((hP.isUprightBox c).strictMonoOn.1.monotoneOn
    (left_mem_Icc.2 zero_le_one) hq.1 hq.1.1), hT.trans_le (square_bounds centredFeet c hq).1.1⟩)

/-- A ribbon right of a rectangle. -/
theorem apart_after_box (hP : IsFieldsPlacement P Q Z Ψ) {r : FieldsRibbon} {s : ℝ}
    {c : Option FieldsCoupon} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : Q c 1 < (P r s).2.1)
    (hT : (rect centredFeet c).1.2 < pos centredFeet r s) :
    StageApart (P r s) (point centredFeet r s) (placedSquare Q Z c q) (square centredFeet c q) :=
  StageApart.of_side (Or.inr ⟨((hP.isUprightBox c).strictMonoOn.1.monotoneOn hq.1
    (right_mem_Icc.2 zero_le_one) hq.1.2).trans_lt h,
      (square_bounds centredFeet c hq).1.2.trans_lt hT⟩)

/-- The turning line and the coupon of the handle. -/
theorem apart_turn_handle (hP : IsFieldsPlacement P Q Z Ψ) {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) :
    (s = 0 ∧ q.2 = 0) ∨ StageApart (P (true, .left) s) (point centredFeet (true, .left) s)
        (placedSquare Q Z none q)
      (square centredFeet none q) := by
  obtain ⟨hy, hy'⟩ := boxHeight_mem none hq.2
  have hZ : Ψ false (-7) ≤ Z none q.2 := by
    rw [hP.box_eq _ _ hq.2]
    exact (hP.mono false).monotone hy
  rcases hs.1.eq_or_lt with rfl | h0
  · by_cases hq0 : q.2 = 0
    · exact Or.inl ⟨rfl, hq0⟩
    refine Or.inr (StageApart.of_level (Or.inl ⟨?_, ?_⟩))
    · refine ((hP.turn_start 0 hs).1 (by norm_num)).trans_lt ?_
      show Ψ false (-7) < Z none q.2
      rw [hP.box_eq _ _ hq.2]
      refine hP.mono false ?_
      simp only [rect]
      linarith [lt_of_le_of_ne hq.2.1 (Ne.symm hq0)]
    · simp only [point, height, quadHeight, square, rect]
      linarith [lt_of_le_of_ne hq.2.1 (Ne.symm hq0)]
  refine Or.inr ?_
  obtain ⟨b1, b2⟩ := hP.turn_box s hs h0
  rcases le_or_gt s (4 / 15) with h4 | h4
  · refine StageApart.of_level (Or.inl ⟨(b1 h4).trans_le hZ, ?_⟩)
    simp only [boxHeight] at hy
    simp only [point, square, rect] at hy ⊢
    linarith [((height_turning hs).2.2 h4).2 h0]
  have hT : (square centredFeet none q).2.1 < pos centredFeet (true, .left) s := by
    refine (square_bounds centredFeet none hq).1.2.trans_lt ?_
    have h := smoothStep_lt (a := 1 / 12) (b := 7 / 12) (c := 1 / 3) (s := (5 : ℝ) / 4 * (4 / 15))
      (t := 5 / 4 * s) (by norm_num) (by norm_num)
    have hmid := smoothStep_midpoint (show (1 / 12 : ℝ) < 7 / 12 by norm_num)
    have hlt : 1 / 2 < smoothStep (1 / 12) (7 / 12) (5 / 4 * s) := by
      have := smoothStep_lt (a := 1 / 12) (b := 7 / 12) (c := min (5 / 4 * s) (1 / 2))
        (s := (1 / 12 + 7 / 12) / 2) (t := 5 / 4 * s) (by norm_num)
        ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        (lt_min (by linarith) (by norm_num)) (min_le_left _ _)
      linarith
    rw [pos_turning]
    simp only [rect, centredFeet, valleyWidth]
    norm_num
    linarith
  refine ⟨?_, Or.inl hT.ne', Or.inl hT.ne'⟩
  rcases b2 with hlow | hx
  · exact Or.inr (Or.inr (hlow.trans_le hZ).ne)
  · exact Or.inl (Or.inr ⟨((hP.isUprightBox none).strictMonoOn.1.monotoneOn hq.1
      (right_mem_Icc.2 zero_le_one) hq.1.2).trans_lt hx, hT⟩)

/-- The turning line and a rectangle of its half. -/
theorem apart_turn_box (hP : IsFieldsPlacement P Q Z Ψ) (k : CapCoupon) {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) :
    (k = .field ∧ s = 1 ∧ q.2 = 0) ∨ StageApart (P (true, .left) s) (point centredFeet
        (true, .left) s)
      (placedSquare Q Z (some (true, k)) q) (square centredFeet (some (true, k)) q) := by
  obtain ⟨hy, hy'⟩ := boxHeight_mem (some (true, k)) hq.2
  obtain ⟨t1, t2, t3⟩ := hP.turn_above s hs
  by_cases hk : k = .pair
  · subst hk
    refine Or.inr ?_
    have hT : pos centredFeet (true, .left) s <
        (square centredFeet (some (true, .pair)) q).2.1 := by
      refine lt_of_lt_of_le ?_ (square_bounds centredFeet _ hq).1.1
      rw [pos_turning]
      norm_num [rect, CapCoupon.rect, capHalf, capHalfStart, capPlace]
      linarith [smoothStep_le_one (1 / 12) (7 / 12) (5 / 4 * s)]
    refine ⟨?_, Or.inl hT.ne, Or.inl hT.ne⟩
    rcases ne_or_eq (P (true, .left) s).2.2 (Z (some (true, .pair)) q.2) with hz | hz
    · exact Or.inr (Or.inr hz)
    have hb : boxHeight (some (true, .pair)) q.2 ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨hy, hy'⟩
    rw [hP.box_eq _ _ hq.2] at hz
    change (P (true, .left) s).2.2 = Ψ false (boxHeight (some (true, .pair)) q.2) at hz
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e =>
      (hP.mono false (show boxHeight (some (true, .pair)) q.2 < 3 by linarith [hb.2])).ne
        (hz.symm.trans (t3.2 e))
    refine Or.inr (Or.inl ((hP.left_front true s hs).2 hs1 ?_).ne')
    rw [hz]
    exact (hP.mono false).monotone (by linarith [hb.1])
  by_cases hend : k = .field ∧ s = 1 ∧ q.2 = 0
  · exact Or.inl hend
  refine Or.inr (StageApart.of_level (Or.inl ⟨?_, ?_⟩))
  · show (P (true, .left) s).2.2 < Z _ q.2
    rw [hP.box_eq _ _ hq.2]
    have h3 : 3 ≤ boxHeight (some (true, k)) q.2 := by
      refine le_trans ?_ hy
      cases k <;> first
        | exact absurd rfl hk
        | norm_num [rect, CapCoupon.rect]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [t3.2 rfl]
      refine hP.clock_lt ?_ (Or.inr (by norm_num))
      refine lt_of_le_of_ne h3 fun e => hend ⟨?_, rfl, ?_⟩
      · cases k <;> first
          | rfl
          | exact absurd rfl hk
          | (exfalso; simp only [boxHeight, rect, CapCoupon.rect] at hy e; linarith)
      · cases k <;> first
          | exact absurd rfl hk
          | (simp only [boxHeight, rect, CapCoupon.rect] at hy e; linarith [hq.2.1])
    · refine lt_of_lt_of_le (lt_of_le_of_ne t2 fun e => hlt.ne (t3.1 e)) ?_
      rcases h3.eq_or_lt with e | e
      · exact ((hP.clock_eq _ (by linarith)).symm.trans (congrArg _ e)).le
      · exact (hP.clock_lt e (Or.inr (by norm_num))).le
  · simp only [point, square]
    obtain ⟨⟨-, h3⟩, hlt, -⟩ := height_turning hs
    have : 3 ≤ boxHeight (some (true, k)) q.2 := by
      refine le_trans ?_ hy
      cases k <;> first
        | exact absurd rfl hk
        | norm_num [rect, CapCoupon.rect]
    simp only [boxHeight] at this
    rcases eq_or_lt_of_le hs.2 with rfl | hlt'
    · by_contra hn
      refine hend ⟨?_, rfl, ?_⟩
      · cases k <;> first
          | rfl
          | exact absurd rfl hk
          | (exfalso; simp only [boxHeight, rect, CapCoupon.rect] at hy hn; linarith)
      · cases k <;> first
          | exact absurd rfl hk
          | (simp only [boxHeight, rect, CapCoupon.rect] at hy hn; linarith [hq.2.1])
    · linarith [hlt hlt']

/-- A ribbon and a rectangle of the other half. -/
theorem apart_other_box (hP : IsFieldsPlacement P Q Z Ψ) {b b' : Bool} {l : CapRibbon}
    (k : CapCoupon) (hu : (b, l) ≠ ((true, .left) : FieldsRibbon)) (hb : b ≠ b') {s : ℝ}
    {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) :
    StageApart (P (b, l) s) (point centredFeet (b, l) s) (placedSquare Q Z (some (b', k)) q)
      (square centredFeet (some (b', k)) q) := by
  cases b <;> cases b' <;> first
    | exact absurd rfl hb
    | skip
  · refine hP.apart_before_box hq (lt_of_le_of_lt ?_ (hP.box_halves k).2) ?_
    · by_cases hl : l = .left
      · exact hl ▸ (hP.middle_lines s hs).1
      · exact (hP.first_half l hl s hs).le
    · rw [pos_of_ne _ hu]
      refine lt_of_le_of_lt (show _ ≤ (1 / 2 : ℝ) from ?_) ?_
      · by_cases hl : l = .left
        · exact hl ▸ (place_centred _).2.2.1
        · exact ((place_centred _).1 l hl).le
      · cases k <;> norm_num [rect, CapCoupon.rect, capHalf, capHalfStart, capPlace]
  · have hl : l ≠ .left := fun e => hu (by rw [e])
    refine hP.apart_after_box hq ((hP.box_halves k).1.trans (hP.second_half l hl s hs)) ?_
    rw [pos_of_ne _ hu]
    refine lt_trans ?_ ((place_centred _).2.1 l hl)
    cases k <;> norm_num [rect, CapCoupon.rect, capHalf, capHalfStart, capPlace]

/-- A ribbon and an edge of the other column of a cap. -/
theorem apart_edge_box (hP : IsFieldsPlacement P Q Z Ψ) {b : Bool} (l : CapRibbon) (k : CapCoupon)
    (hu : (b, l) ≠ ((true, .left) : FieldsRibbon)) {s : ℝ} {q : ℝ × ℝ}
    (hk : clock l ≠ boxClock (some (b, k)))
    (hlow : 21 / 4 < height (b, l) s ∧ 21 / 4 < boxHeight (some (b, k)) q.2)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) :
    StageApart (P (b, l) s) (point centredFeet (b, l) s) (placedSquare Q Z (some (b, k)) q)
      (square centredFeet (some (b, k)) q) := by
  have hy := (boxHeight_mem (some (b, k)) hq.2).2
  have hh := (height_mem_span hu hs).2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.of_middle b s hs
  obtain ⟨m1, m2, m3⟩ := hP.box_middle b
  cases k <;> simp only [rect, CapCoupon.rect] at hy <;> first
    | (exfalso; linarith [hlow.2])
    | skip
  all_goals
    cases l <;> first
      | exact absurd rfl hk
      | (exfalso; cases b <;>
          simp only [span, FieldsRibbon.levels, CapRibbon.levels] at hh <;> linarith [hlow.1])
      | (refine hP.apart_before_box hq (by first
          | exact a2.trans m3
          | exact a3.trans m3
          | exact a4.trans_lt m3) ?_
         rw [pos_of_ne _ hu, place_high _ (by linarith [hlow.1]),
           CapRibbon.place_of_ge _ (by linarith [hlow.1])]
         exact capHalf_lt.2 (by norm_num [CapRibbon.ends, CapCoupon.rect]))
      | (refine hP.apart_after_box hq (by first
          | exact m2.trans a5
          | exact m2.trans a6) ?_
         rw [pos_of_ne _ hu, place_high _ (by linarith [hlow.1]),
           CapRibbon.place_of_ge _ (by linarith [hlow.1])]
         exact capHalf_lt.2 (by norm_num [CapRibbon.ends, CapCoupon.rect]))

/-- A line and the pair of its cap. -/
theorem apart_line_pair (hP : IsFieldsPlacement P Q Z Ψ) {b : Bool} {l : CapRibbon} {s : ℝ}
    {q : ℝ × ℝ} (hl : l = .left ∨ l = .right) (hu : (b, l) ≠ ((true, .left) : FieldsRibbon))
    (heq : height (b, l) s = boxHeight (some (b, .pair)) q.2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) :
    StageApart (P (b, l) s) (point centredFeet (b, l) s) (placedSquare Q Z (some (b, .pair)) q)
      (square centredFeet (some (b, .pair)) q) := by
  obtain ⟨hy, hy'⟩ := boxHeight_mem (some (b, .pair)) hq.2
  simp only [rect, CapCoupon.rect, ← heq] at hy hy'
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => by
    have := (height_eq_end hu (s := s)).2.2 e
    rcases hl with rfl | rfl <;> cases b <;> first
      | exact absurd rfl hu
      | (simp only [span] at this; linarith)
  refine StageApart.of_depth ?_ (Or.inl ?_)
  · show (P (b, l) s).1 ≠ 1 / 2
    rcases hl with rfl | rfl
    · refine ((hP.left_front b s hs).2 hs1 ?_).ne'
      rw [hP.height_eq _ hu s hs]
      exact (hP.mono false).monotone (by linarith)
    · exact ((hP.right_back b s hs).2 hs1 (by linarith)).ne
  · refine (lt_of_lt_of_le ?_ (square_bounds centredFeet _ hq).1.1).ne
    show pos centredFeet (b, l) s < _
    rw [pos_of_ne _ hu, place_high _ (by linarith)]
    refine capHalf_lt.2 ?_
    rw [CapRibbon.place_of_le _ (by linarith)]
    rcases hl with rfl | rfl <;> norm_num [CapRibbon.ends, CapCoupon.rect]

/-- **A ribbon and a rectangle of a placement stay apart but where they are attached.** -/
theorem apart_ribbon_box (hP : IsFieldsPlacement P Q Z Ψ) (r : FieldsRibbon)
    (c : Option FieldsCoupon) {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) :
    (∃ e top, (r, e) ∈ legs c top ∧ s = level e ∧ q.2 = level top) ∨
      StageApart (P r s) (point centredFeet r s) (placedSquare Q Z c q)
          (square centredFeet c q) := by
  obtain ⟨b, l⟩ := r
  by_cases hu : (b, l) = ((true, .left) : FieldsRibbon)
  · cases hu
    rcases c with _ | ⟨b', k⟩
    · refine (hP.apart_turn_handle hs hq).imp_left fun h => ?_
      exact ⟨false, false, List.mem_singleton.2 rfl, h.1, h.2⟩
    · cases b'
      · refine Or.inr (hP.apart_after_box hq
          ((hP.box_halves k).1.trans_le (hP.middle_lines s hs).2) ?_)
        rw [pos_turning]
        refine lt_of_lt_of_le ?_ (show (1 / 2 : ℝ) ≤ _ by
          linarith [smoothStep_nonneg (1 / 12) (7 / 12) (5 / 4 * s)])
        cases k <;> norm_num [rect, CapCoupon.rect, capHalf, capHalfStart, capPlace]
      · refine (hP.apart_turn_box k hs hq).imp_left ?_
        rintro ⟨rfl, h1, h2⟩
        exact ⟨true, false, List.mem_map.2 ⟨.left, by simp [CapCoupon.below], rfl⟩, h1, h2⟩
  have hh := height_mem_span hu hs
  obtain ⟨hy, hy'⟩ := boxHeight_mem c hq.2
  obtain ⟨hstart, hfinish⟩ := height_eq_end hu (s := s)
  have hattach : ∀ e top, ((b, l), e) ∈ legs c top → height (b, l) s = boxHeight c q.2 →
      height (b, l) s = cond e (span (b, l)).2 (span (b, l)).1 →
      cond e (span (b, l)).2 (span (b, l)).1 = base centredFeet c top →
      ∃ e top, ((b, l), e) ∈ legs c top ∧ s = level e ∧ q.2 = level top := by
    intro e top hm h1 h2 h3
    refine ⟨e, top, hm, ?_, ?_⟩
    · cases e
      exacts [hstart.1 h2, hfinish.1 h2]
    · obtain ⟨-, -, -, -, hh', -⟩ := rect_bounds centredFeet c
      have e' : boxHeight c q.2 = base centredFeet c top := h1.symm.trans (h2.trans h3)
      refine mul_left_cancel₀ (sub_pos.2 hh').ne' ?_
      cases top <;> simp only [boxHeight, base, cond] at e' <;>
        simp only [level, Bool.false_eq_true, if_true, if_false] <;> linarith
  by_cases heq : height (b, l) s = boxHeight c q.2
  swap
  · by_cases hlow : clock l = boxClock c ∨ min (height (b, l) s) (boxHeight c q.2) ≤ 21 / 4
    · refine Or.inr (StageApart.of_level ?_)
      show SameOrder (P (b, l) s).2.2 (Z c q.2) _ _
      rw [hP.height_eq _ hu s hs, hP.box_eq c _ hq.2]
      rcases lt_or_gt_of_ne heq with h | h
      · refine Or.inl ⟨hP.clock_lt h (hlow.imp_right fun hm => (min_eq_left h.le) ▸ hm), ?_⟩
        simp only [boxHeight] at h
        simp only [point, square]
        linarith
      · refine Or.inr ⟨hP.clock_lt h (hlow.imp Eq.symm fun hm => (min_eq_right h.le).ge.trans hm),
          ?_⟩
        simp only [boxHeight] at h
        simp only [point, square]
        linarith
    obtain ⟨hk, hlow⟩ := not_or.1 hlow
    rw [not_le, lt_min_iff] at hlow
    rcases c with _ | ⟨b', k⟩
    · simp only [rect] at hy'
      linarith
    by_cases hb : b = b'
    swap
    · exact Or.inr (hP.apart_other_box k hu hb hs hq)
    subst hb
    exact Or.inr (hP.apart_edge_box l k hu hk hlow hs hq)
  rcases c with _ | ⟨b', k⟩
  · simp only [rect] at hy hy'
    cases l <;> first
      | (exfalso; cases b <;>
          simp only [span, FieldsRibbon.levels, CapRibbon.levels, mem_Icc] at hh <;> linarith)
      | (cases b
         · refine Or.inl (hattach false true (List.mem_singleton.2 rfl) heq ?_ rfl)
           simp only [span, mem_Icc] at hh
           show height (false, .left) s = -6
           linarith
         · exact absurd rfl hu)
      | skip
    have hmem : height (b, .right) s ∈ Icc (-7 : ℝ) (-6) := by
      constructor <;> linarith
    have hsm := smoothStep_of_le (show (-2 : ℝ) < -1 by norm_num)
      (show height (b, .right) s ≤ -2 by linarith)
    refine Or.inr ?_
    cases b
    · refine hP.apart_before_box hq ((hP.outer_box s hs).1 hmem) ?_
      rw [pos_of_ne _ (by simp)]
      simp only [FieldsRibbon.place, hsm, CapRibbon.place_of_le _
        (show height (false, .right) s ≤ 2 by linarith)]
      norm_num [rect, valleyWidth, centredFeet, FieldsRibbon.shift, capHalf, capHalfStart,
        capPlace, CapRibbon.ends]
    · refine hP.apart_after_box hq ((hP.outer_box s hs).2 hmem) ?_
      rw [pos_of_ne _ (by simp)]
      simp only [FieldsRibbon.place, hsm, CapRibbon.place_of_le _
        (show height (true, .right) s ≤ 2 by linarith)]
      norm_num [rect, valleyWidth, centredFeet, FieldsRibbon.shift, capHalf, capHalfStart,
        capPlace, CapRibbon.ends]
  by_cases hb : b = b'
  swap
  · exact Or.inr (hP.apart_other_box k hu hb hs hq)
  subst hb
  have hl1 : -1 ≤ height (b, l) s := by
    rw [heq]
    exact le_trans (rect_bot_gt k).1.le hy
  rw [← heq] at hy hy'
  simp only [rect] at hy hy'
  by_cases hl : l = .left ∨ l = .right
  · cases k <;> simp only [CapCoupon.rect] at hy hy' <;> first
      | (exfalso; rcases hl with rfl | rfl <;> cases b <;> first
          | exact absurd rfl hu
          | (simp only [span, mem_Icc] at hh; linarith))
      | exact Or.inr (hP.apart_line_pair hl hu heq hs hq)
      | skip
    refine Or.inl (hattach true false ?_ heq ?_ ?_)
    · rcases hl with rfl | rfl <;> simp [legs, CapCoupon.below]
    · rcases hl with rfl | rfl <;> cases b <;> first
        | exact absurd rfl hu
        | (simp only [span, mem_Icc, cond] at hh ⊢; linarith)
    · rcases hl with rfl | rfl <;> cases b <;> first
        | exact absurd rfl hu
        | norm_num [base, rect, CapCoupon.rect, span, FieldsRibbon.levels, CapRibbon.levels]
  obtain ⟨hl, hl'⟩ := not_or.1 hl
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.of_middle b s hs
  obtain ⟨m1, m2, m3⟩ := hP.box_middle b
  cases l <;> cases k <;> first
    | exact absurd rfl hl
    | exact absurd rfl hl'
    | (exfalso; cases b <;>
        simp only [span, FieldsRibbon.levels, CapRibbon.levels, CapCoupon.rect, mem_Icc]
          at hh hy hy' <;> linarith)
    | (refine Or.inl (hattach true false (by simp [legs, CapCoupon.below]) heq ?_ ?_) <;>
        cases b <;> simp only [span, FieldsRibbon.levels, CapRibbon.levels, CapCoupon.rect, mem_Icc,
          base, rect, cond] at hh hy hy' ⊢ <;> linarith)
    | (refine Or.inl (hattach false true (by simp [legs, CapCoupon.above]) heq ?_ ?_) <;>
        cases b <;> simp only [span, FieldsRibbon.levels, CapRibbon.levels, CapCoupon.rect, mem_Icc,
          base, rect, cond] at hh hy hy' ⊢ <;> linarith)
    | (refine Or.inr (hP.apart_before_box hq ?_ ?_)
       · first
          | exact a2.trans m3
          | exact a3.trans m3
          | exact a4.trans_lt m3
          | exact hP.out_box b s hs ⟨hy, hy'⟩
       · rw [pos_of_ne _ hu, place_high _ hl1]
         refine capHalf_lt.2 ?_
         simp only [CapCoupon.rect] at hy hy' ⊢
         rw [CapRibbon.place_of_ge _ (by linarith)]
         norm_num [CapRibbon.ends])
    | (refine Or.inr (hP.apart_after_box hq ?_ ?_)
       · first
          | exact m1.trans a6
          | exact m2.trans a6
          | exact m2.trans a5
          | exact m2.trans_le a4.ge
          | exact hP.pair_box b s hs ⟨hy, hy'⟩
       · rw [pos_of_ne _ hu, place_high _ hl1]
         refine capHalf_lt.2 ?_
         simp only [CapCoupon.rect] at hy hy' ⊢
         rw [CapRibbon.place_of_ge _ (by linarith)]
         norm_num [CapRibbon.ends])

/-- The velocities stay off the depth. -/
theorem steep (hP : IsFieldsPlacement P Q Z Ψ) (r : FieldsRibbon) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : StageSteep (deriv (P r) s) (deriv (point centredFeet r) s) := by
  have hd : deriv (point centredFeet r) s = (deriv (r.depth ∘ height r) s,
      deriv (pos centredFeet r) s, deriv (height r) s / 18) :=
    ((((r.contDiff_depth.comp (contDiff_height _)).differentiable (by simp) s
      ).hasDerivAt).prodMk ((((contDiff_pos centredFeet r).differentiable (by simp) s).hasDerivAt
        ).prodMk ((((contDiff_height r).differentiable (by simp) s).hasDerivAt.add_const 11
          ).div_const 18))).deriv
  rw [hd]
  by_cases hu : r = (true, .left)
  swap
  · have h1 := hP.rising r hu s hs
    refine ⟨Or.inl h1.ne', Or.inr (mul_pos h1 ?_)⟩
    rw [deriv_height, if_neg hu]
    linarith [span_lt r]
  subst hu
  obtain ⟨v0, v1, v2⟩ := hP.turn_velocity s hs
  have hx : deriv (pos centredFeet (true, .left)) s =
      1 / 12 * (deriv (smoothStep (1 / 12) (7 / 12)) (5 / 4 * s) * (5 / 4)) := by
    have h1 := ((contDiff_smoothStep (1 / 12) (7 / 12)).differentiable (by simp)
      (5 / 4 * s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul (5 / 4 : ℝ))
    rw [show pos centredFeet (true, .left) = fun s => 7 / 12 - 1 / 12 *
      (1 - smoothStep (1 / 12) (7 / 12) (5 / 4 * s)) from funext pos_turning]
    refine (((h1.const_sub 1).const_mul (1 / 12 : ℝ)).const_sub (7 / 12)).deriv.trans ?_
    ring
  rcases le_or_gt s (1 / 15) with h | h
  · have hz := v1 h
    refine ⟨Or.inl hz.ne, Or.inr (mul_pos_of_neg_of_neg hz ?_)⟩
    rw [deriv_height, if_pos rfl]
    linarith
  rcases le_or_gt (7 / 15) s with h' | h'
  · have hz := v2 h'
    refine ⟨Or.inl hz.ne', Or.inr (mul_pos hz ?_)⟩
    rw [deriv_height, if_pos rfl]
    linarith
  have hpos : 0 < deriv (pos centredFeet (true, .left)) s := by
    rw [hx]
    have := deriv_smoothStep_pos (a := 1 / 12) (b := 7 / 12) (t := 5 / 4 * s) (by norm_num)
      ⟨by linarith, by linarith⟩
    positivity
  refine ⟨?_, Or.inl hpos.ne'⟩
  by_cases hz : (deriv (P (true, .left)) s).2.2 = 0
  · exact Or.inr (mul_pos (v0 hz) hpos)
  · exact Or.inl hz

end IsFieldsPlacement

end DefectTQFT.FRS.FieldsColumn

end
