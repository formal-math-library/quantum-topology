/-
The line with the field and the bent line collapse onto one line.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Collapse
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.Analysis.SmoothReparametrisation

/-!
# Bent lines in the plane of a frame

In a frame the line through the middle of the field with the field, and the line bent round a
rectangle, through the insertion and up again, both collapse onto the straight line: the rectangle
becomes a segment, its overhangs shrink onto the ends of the bent line, and what remains is
unfolded along the verticals into a graph over the second axis.

## Main definitions

* `DefectTQFT.FRS.bentLine a`: the bent line.

## Main results

* `DefectTQFT.FRS.exists_collapse_fieldRect`, `DefectTQFT.FRS.exists_collapse_bentLine`: the two
  collapses.
-/

open Set

noncomputable section

namespace DefectTQFT.FRS

/-- In a frame: the graph of `a` up to the height `49 / 10`, a rectangle there, back down a ray to
the insertion and up another ray, which becomes the middle line. -/
def bentLine (a : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ≤ 49 / 10 ∧ q.1 = a q.2} ∪ Icc (21 / 5) (15 / 2) ×ˢ Icc (49 / 10) (51 / 10) ∪
    {q | q.2 ∈ Icc 0 (49 / 10) ∧ q.1 = 2 * Real.smoothStep 0 (1 / 2) q.2 + q.2 / 2} ∪
    {q | 0 ≤ q.2 ∧ q.1 = 2 * Real.smoothStep 0 (1 / 2) q.2}

/-- The shapes between: two rays, a graph and what joins them. -/
private def bentShape (a α β : ℝ → ℝ) (R : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | q.2 ≤ 49 / 10 ∧ q.1 = a q.2} ∪ R ∪ {q | q.2 ∈ Icc 0 (49 / 10) ∧ q.1 = α q.2} ∪
    {q | 0 ≤ q.2 ∧ q.1 = β q.2}

private theorem mem_bentShape {a α β : ℝ → ℝ} {R : Set (ℝ × ℝ)} {x y : ℝ} :
    (x, y) ∈ bentShape a α β R ↔ (y ≤ 49 / 10 ∧ x = a y) ∨ (x, y) ∈ R ∨
      (y ∈ Icc 0 (49 / 10) ∧ x = α y) ∨ (0 ≤ y ∧ x = β y) := by
  simp only [bentShape, mem_union, mem_ofPred_eq, or_assoc]

/-- The part of a number in `[0, 1]`. -/
private def unitPart (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_unitPart : Continuous unitPart := by
  unfold unitPart
  fun_prop

private theorem unitPart_nonneg (t : ℝ) : 0 ≤ unitPart t := le_max_left _ _

private theorem unitPart_le_one (t : ℝ) : unitPart t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem unitPart_of_le {t : ℝ} (h : t ≤ 0) : unitPart t = 0 := by
  rw [unitPart, max_eq_left ((min_le_right _ _).trans h)]

private theorem unitPart_of_ge {t : ℝ} (h : 1 ≤ t) : unitPart t = 1 := by
  rw [unitPart, min_eq_left h, max_eq_right zero_le_one]

private theorem unitPart_pos {t : ℝ} (h : 0 < t) : 0 < unitPart t :=
  lt_max_of_lt_right (lt_min one_pos h)

private theorem unitPart_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : unitPart t = t := by
  rw [unitPart, min_eq_right h.2, max_eq_right h.1]

/-- **The line with the field collapses onto the line.** -/
theorem exists_collapse_fieldRect :
    ∃ k, IsCollapse k (fieldRect ∪ {q | q.1 = 2}) {q | q.1 = 2} := by
  set t : ℝ → ℝ := fun y => unitPart (max (1 - y) (y - 2)) with ht
  have hfit : ∀ y, IsSlide (-1) 5 0 4 (2 - 2 * t y) (t y) := fun y => by
    have h1 := unitPart_nonneg (max (1 - y) (y - 2))
    have h2 := unitPart_le_one (max (1 - y) (y - 2))
    refine ⟨by norm_num, ?_, by norm_num, h1, by norm_num, ?_⟩ <;> simp only [ht] <;> linarith
  have htc : Continuous t := continuous_unitPart.comp (by fun_prop)
  have hzero : ∀ {y}, t y = 0 → y ∈ Icc (1 : ℝ) 2 := fun {y} h => by
    by_contra hy
    refine (unitPart_pos ?_).ne' h
    rw [lt_max_iff]
    rcases not_and_or.1 hy with hy | hy
    · exact .inl (by linarith [not_le.1 hy])
    · exact .inr (by linarith [not_le.1 hy])
  refine ⟨_, isCollapse_slide (lo := fun _ => -1) (hi := fun _ => 5) (m := fun _ => 0)
    (w := fun _ => 4) (n := fun y => 2 - 2 * t y) (s := t) continuous_const continuous_const
    continuous_const continuous_const (by fun_prop) htc hfit (fun y => ?_) (fun x y => ?_)
    fun y h x hx => .inl ⟨by simpa using hx, hzero h⟩⟩
  · by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hy, by norm_num, by norm_num⟩
    · have : t y = 1 := unitPart_of_ge (le_max_iff.2 (by
        rcases not_and_or.1 hy with hy | hy
        · exact .inl (by linarith [not_le.1 hy])
        · exact .inr (by linarith [not_le.1 hy])))
      exact .inr ⟨by simp [this], this⟩
  have hs := hfit y
  simp only [slideMap, mem_ofPred_eq, mem_union, fieldRect, mem_prod]
  rcases (unitPart_nonneg (max (1 - y) (y - 2))).lt_or_eq with h | h
  · rw [hs.apply_eq_iff (c := 2) (by rw [hs.apply_mid (by norm_num) (by norm_num)]; ring)
      (.inr (.inl h))]
    refine ⟨.inr, Or.rec (fun ⟨_, hy⟩ => absurd h.le (not_le.2 ?_)) id⟩
    simp only [unitPart, mem_Icc] at h hy
    rw [max_eq_left ((min_le_right _ _).trans (max_le (by linarith) (by linarith)))] at h
    exact absurd h (lt_irrefl 0)
  · have h0 : t y = 0 := h.symm
    constructor
    · intro e
      refine .inl ⟨⟨?_, ?_⟩, hzero h0⟩
      · by_contra hx
        linarith [hs.apply_lt (not_le.1 hx)]
      · by_contra hx
        have := hs.lt_apply (x := x) (by linarith [not_le.1 hx])
        rw [h0] at this e
        linarith
    · rintro (⟨hx, -⟩ | rfl)
      · rw [hs.apply_mid hx.1 (by linarith [hx.2]), h0]
        ring
      · rw [hs.apply_mid (by norm_num) (by norm_num), h0]
        ring

/-- The first step: the rectangle shrinks to a segment. -/
private theorem exists_collapse_rect {a α β : ℝ → ℝ} (hβ : ∀ y, β y ≤ 2) :
    ∃ k, IsCollapse k (bentShape a α β (Icc (21 / 5) (15 / 2) ×ˢ Icc (49 / 10) (51 / 10)))
      (bentShape a α β (Icc (21 / 5) (15 / 2) ×ˢ {49 / 10})) := by
  set t : ℝ → ℝ := fun x => unitPart (max (21 / 5 - x) (x - 15 / 2)) with ht
  have hfit : ∀ x, IsSlide 4 6 (49 / 10) (1 / 5) (49 / 10) (t x) := fun x => by
    have h1 := unitPart_nonneg (max (21 / 5 - x) (x - 15 / 2))
    have h2 := unitPart_le_one (max (21 / 5 - x) (x - 15 / 2))
    refine ⟨by norm_num, by norm_num, by norm_num, h1, by norm_num, ?_⟩
    simp only [ht]
    linarith
  have hzero : ∀ {x}, t x = 0 ↔ x ∈ Icc (21 / 5 : ℝ) (15 / 2) := fun {x} => by
    refine ⟨fun h => ?_, fun h => unitPart_of_le (max_le (by linarith [h.1]) (by linarith [h.2]))⟩
    by_contra hx
    refine (unitPart_pos ?_).ne' h
    rw [lt_max_iff]
    rcases not_and_or.1 hx with hx | hx
    · exact .inl (by linarith [not_le.1 hx])
    · exact .inr (by linarith [not_le.1 hx])
  have hone : ∀ {x}, x ≤ 16 / 5 ∨ 17 / 2 ≤ x → t x = 1 := fun h => unitPart_of_ge (le_max_iff.2
    (h.imp (fun _ => by linarith) fun _ => by linarith))
  refine ⟨_, (isCollapse_slide (lo := fun _ => 4) (hi := fun _ => 6) (m := fun _ => 49 / 10)
    (w := fun _ => 1 / 5) (n := fun _ => 49 / 10) (s := t)
    (L := Prod.swap ⁻¹' bentShape a α β (Icc (21 / 5) (15 / 2) ×ˢ Icc (49 / 10) (51 / 10)))
    (L' := Prod.swap ⁻¹' bentShape a α β (Icc (21 / 5) (15 / 2) ×ˢ {49 / 10})) continuous_const
    continuous_const continuous_const continuous_const continuous_const
    (continuous_unitPart.comp (by fun_prop)) hfit (fun x => ?_) (fun y x => ?_)
    fun x h y hy => ?_).swap⟩
  · by_cases hx : x ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hx, by norm_num, by norm_num⟩
    · exact .inr ⟨rfl, hone ((not_and_or.1 hx).imp (fun h => by linarith [not_le.1 h])
        fun h => by linarith [not_le.1 h])⟩
  · have hs := hfit x
    simp only [slideMap, mem_preimage, Prod.swap_prod_mk, mem_bentShape, mem_prod,
      mem_singleton_iff]
    rcases le_or_gt y (49 / 10) with hy | hy
    · rw [hs.apply_eq_self hy]
      refine or_congr_right (or_congr_left (and_congr_right fun _ =>
        ⟨fun e => ⟨e.ge, by linarith⟩, fun e => le_antisymm hy e.1⟩))
    rcases le_or_gt x (16 / 5) with hx | hx
    · rw [hone (.inl hx), slide_self ((hone (.inl hx) : t x = 1) ▸ hs)]
      refine or_congr_right (or_congr_left ?_)
      constructor <;> rintro ⟨⟨h, -⟩, -⟩ <;> exfalso <;> linarith
    have hge : 49 / 10 ≤ slide 4 6 (49 / 10) (1 / 5) (49 / 10) (t x) y :=
      hs.apply_start.symm.trans_le (hs.monotone hy.le)
    constructor
    · rintro (⟨h, e⟩ | ⟨h, e⟩ | ⟨⟨-, h⟩, e⟩ | ⟨-, e⟩)
      rotate_left 3
      · linarith [hβ (slide 4 6 (49 / 10) (1 / 5) (49 / 10) (t x) y)]
      all_goals
        have he : slide 4 6 (49 / 10) (1 / 5) (49 / 10) (t x) y = 49 / 10 := by linarith
        have := hs.mem_of_eq (hs.apply_start.trans he.symm) hy
        exact .inr (.inl ⟨hzero.1 this.1, this.2.2.1, this.2.2.2.trans (by norm_num)⟩)
    · rintro (⟨h, -⟩ | ⟨h, h'⟩ | ⟨⟨-, h⟩, -⟩ | ⟨-, e⟩)
      · linarith
      · refine .inr (.inl ⟨h, ?_⟩)
        rw [hs.apply_mid hy.le (by linarith [h'.2]), hzero.2 h]
        ring
      · linarith
      · linarith [hβ y]
  · simp only [mem_preimage, Prod.swap_prod_mk, mem_bentShape, mem_prod]
    exact .inr (.inl ⟨hzero.1 h, hy.1, hy.2.trans (by norm_num)⟩)

/-- The second step: the left overhang shrinks. -/
private theorem exists_collapse_left {a α β : ℝ → ℝ}
    (ha : ∀ y ∈ Icc (39 / 10 : ℝ) (49 / 10), 7 ≤ a y)
    (hα : ∀ y ∈ Icc (39 / 10 : ℝ) (49 / 10), α y = 2 + y / 2) (hβ : ∀ y, β y ≤ 2) :
    ∃ k, IsCollapse k (bentShape a α β (Icc (21 / 5) (15 / 2) ×ˢ {49 / 10}))
      (bentShape a α β (Icc (89 / 20) (15 / 2) ×ˢ {49 / 10})) := by
  set e : ℝ → ℝ := fun y => 2 + max (39 / 10) (min y (49 / 10)) / 2 with he
  set t : ℝ → ℝ := fun y => unitPart |y - 49 / 10| with ht
  have hel : ∀ y, 79 / 20 ≤ e y ∧ e y ≤ 89 / 20 := fun y => by
    simp only [he]
    constructor <;> linarith [le_max_left (39 / 10 : ℝ) (min y (49 / 10)),
      max_le (by norm_num : (39 / 10 : ℝ) ≤ 49 / 10) (min_le_right y (49 / 10))]
  have hfit : ∀ y, IsSlide (e y - 1 / 2) (e y + 1 / 2) (e y - 1 / 4) (1 / 4)
      (e y - t y / 4) (t y) := fun y => by
    have h1 := unitPart_nonneg |y - 49 / 10|
    have h2 := unitPart_le_one |y - 49 / 10|
    refine ⟨by linarith, ?_, by norm_num, h1, by linarith, ?_⟩ <;> simp only [ht] <;> linarith
  have hzero : ∀ {y}, t y = 0 → y = 49 / 10 := fun {y} h => by
    by_contra hy
    exact (unitPart_pos (abs_pos.2 (sub_ne_zero.2 hy))).ne' h
  have hone : ∀ {y}, y ≤ 39 / 10 ∨ 59 / 10 ≤ y → t y = 1 := fun {y} h => unitPart_of_ge (le_abs.2
    (h.symm.imp (fun _ => by linarith) fun _ => by linarith))
  have he49 : e (49 / 10) = 89 / 20 := by norm_num [he]
  have ht49 : t (49 / 10) = 0 := by simp [ht, unitPart_of_le]
  have hec : Continuous e := by fun_prop
  have htc : Continuous t := continuous_unitPart.comp (by fun_prop)
  refine ⟨_, isCollapse_slide (lo := fun y => e y - 1 / 2) (hi := fun y => e y + 1 / 2)
    (m := fun y => e y - 1 / 4) (w := fun _ => 1 / 4) (n := fun y => e y - t y / 4) (s := t)
    (by fun_prop) (by fun_prop) (by fun_prop) continuous_const (by fun_prop) htc hfit
    (fun y => ?_) (fun x y => ?_) fun y h x hx => ?_⟩
  · by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hy, by linarith [(hel y).1], by linarith [(hel y).2]⟩
    · have := hone (y := y) ((not_and_or.1 hy).imp (fun h => by linarith [not_le.1 h])
        fun h => by linarith [not_le.1 h])
      exact .inr ⟨by simp only [this], this⟩
  · have hs := hfit y
    simp only [slideMap, mem_bentShape, mem_prod, mem_singleton_iff]
    have hid : y ≤ 39 / 10 → slide (e y - 1 / 2) (e y + 1 / 2) (e y - 1 / 4) (1 / 4)
        (e y - t y / 4) (t y) x = x := fun hy => by
      rw [hone (.inl hy)] at hs ⊢
      exact slide_self hs
    have hg : y ≤ 49 / 10 → (slide (e y - 1 / 2) (e y + 1 / 2) (e y - 1 / 4) (1 / 4)
        (e y - t y / 4) (t y) x = a y ↔ x = a y) := fun hy => by
      rcases le_or_gt y (39 / 10) with h | h
      · rw [hid h]
      · have := ha y ⟨h.le, hy⟩
        exact hs.apply_eq_iff (hs.apply_of_ge (by linarith [(hel y).2]))
          (.inl fun hc => by linarith [hc.2, (hel y).2])
    have hb : slide (e y - 1 / 2) (e y + 1 / 2) (e y - 1 / 4) (1 / 4) (e y - t y / 4) (t y) x
        = β y ↔ x = β y :=
      hs.apply_eq_iff (hs.apply_of_le (by linarith [hβ y, (hel y).1]))
        (.inl fun hc => by linarith [hc.1, hβ y, (hel y).1])
    refine or_congr (and_congr_right hg) ?_
    simp only [← or_assoc]
    refine or_congr ?_ (and_congr_right fun _ => hb)
    have hend : slide (e y - 1 / 2) (e y + 1 / 2) (e y - 1 / 4) (1 / 4) (e y - t y / 4) (t y) (e y)
        = e y := by
      rw [hs.apply_mid (by linarith) (by linarith)]
      ring
    by_cases hy : y = 49 / 10
    · subst hy
      rw [he49, ht49] at hend hs ⊢
      norm_num at hend hs ⊢
      have hα' := hα (49 / 10) (by norm_num)
      norm_num at hα'
      rw [hα']
      have hsame : ∀ z, 21 / 5 ≤ z → z ≤ 89 / 20 →
          slide (79 / 20) (99 / 20) (21 / 5) (1 / 4) (89 / 20) 0 z = 89 / 20 := fun z h h' => by
        rw [hs.apply_mid h (by linarith)]
        ring
      have htop := hs.apply_of_ge (x := 15 / 2) (by norm_num)
      constructor
      · intro h
        refine .inl ⟨?_, ?_⟩
        · by_contra hx
          linarith [hs.apply_lt (not_le.1 hx), h.elim And.left Eq.ge]
        · by_contra hx
          linarith [hs.apply_of_ge (x := x) (by linarith [not_le.1 hx]),
            h.elim And.right (fun e => e.le.trans (by norm_num))]
      · intro h
        have hx : 21 / 5 ≤ x ∧ x ≤ 15 / 2 := h.elim id fun e => e ▸ by norm_num
        exact .inl ⟨(hsame _ le_rfl (by norm_num)).symm.trans_le (hs.monotone hx.1),
          (hs.monotone hx.2).trans_eq htop⟩
    · simp only [hy, and_false, false_or]
      refine and_congr_right fun h => ?_
      rcases le_or_gt y (39 / 10) with h' | h'
      · rw [hid h']
      · have hee : e y = α y := by
          rw [hα y ⟨h'.le, h.2⟩]
          simp only [he, min_eq_left h.2, max_eq_right h'.le]
        rw [← hee]
        exact hs.apply_eq_iff hend (.inr (.inl (unitPart_pos (abs_pos.2 (sub_ne_zero.2 hy)))))
  · obtain rfl := hzero h
    rw [he49] at hx
    simp only [mem_bentShape, mem_prod, mem_singleton_iff]
    exact .inr (.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, trivial⟩)

/-- The third step: the right overhang shrinks. -/
private theorem exists_collapse_right {a α β : ℝ → ℝ} (hac : Continuous a)
    (ha : ∀ y ∈ Icc (39 / 10 : ℝ) (49 / 10), a y ∈ Icc 7 8) (hatop : a (49 / 10) ≤ 15 / 2)
    (hα : ∀ y ∈ Icc (0 : ℝ) (49 / 10), α y ≤ 6) (hβ : ∀ y, β y ≤ 2) :
    ∃ k, IsCollapse k (bentShape a α β (Icc (89 / 20) (15 / 2) ×ˢ {49 / 10}))
      (bentShape a α β (Icc (89 / 20) (a (49 / 10)) ×ˢ {49 / 10})) := by
  set e : ℝ → ℝ := fun y => a (max (39 / 10) (min y (49 / 10))) with he
  set t : ℝ → ℝ := fun y => unitPart |y - 49 / 10| with ht
  set w : ℝ := 15 / 2 - a (49 / 10) with hw
  have h49 : 7 ≤ a (49 / 10) := (ha _ (by norm_num)).1
  have hel : ∀ y, 7 ≤ e y ∧ e y ≤ 8 := fun y =>
    ha _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hfit : ∀ y, IsSlide 6 9 (e y) w (e y) (t y) := fun y => by
    have h1 := unitPart_nonneg |y - 49 / 10|
    have h2 : t y * w ≤ w := mul_le_of_le_one_left (by simp only [hw]; linarith)
      (unitPart_le_one _)
    refine ⟨?_, ?_, ?_, h1, ?_, ?_⟩ <;>
      linarith [(hel y).1, (hel y).2, hw]
  have hzero : ∀ {y}, t y = 0 → y = 49 / 10 := fun {y} h => by
    by_contra hy
    exact (unitPart_pos (abs_pos.2 (sub_ne_zero.2 hy))).ne' h
  have hone : ∀ {y}, y ≤ 39 / 10 ∨ 59 / 10 ≤ y → t y = 1 := fun {y} h => unitPart_of_ge (le_abs.2
    (h.symm.imp (fun _ => by linarith) fun _ => by linarith))
  have he49 : e (49 / 10) = a (49 / 10) := by norm_num [he]
  have ht49 : t (49 / 10) = 0 := by simp [ht, unitPart_of_le]
  have hec : Continuous e := hac.comp (by fun_prop)
  refine ⟨_, isCollapse_slide (lo := fun _ => 6) (hi := fun _ => 9)
    (m := e) (w := fun _ => w) (n := e) (s := t)
    continuous_const continuous_const hec continuous_const hec
    (continuous_unitPart.comp (by fun_prop)) hfit
    (fun y => ?_) (fun x y => ?_) fun y h x hx => ?_⟩
  · by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hy, by norm_num, by norm_num⟩
    · exact .inr ⟨rfl, hone ((not_and_or.1 hy).imp (fun h => by linarith [not_le.1 h])
        fun h => by linarith [not_le.1 h])⟩
  · have hs := hfit y
    simp only [slideMap, mem_bentShape, mem_prod, mem_singleton_iff]
    have hb : slide 6 9 (e y) w (e y) (t y) x = β y ↔ x = β y :=
      hs.apply_eq_iff (hs.apply_of_le (by linarith [hβ y]))
        (.inl fun hc => by linarith [hc.1, hβ y, (hel y).1])
    have hA : y ∈ Icc 0 (49 / 10) → (slide 6 9 (e y) w (e y) (t y) x = α y ↔ x = α y) := fun h =>
      hs.apply_eq_iff (hs.apply_of_le (hα y h))
        (.inl fun hc => by linarith [hc.1, hα y h, (hel y).1])
    simp only [← or_assoc]
    refine or_congr (or_congr ?_ (and_congr_right hA)) (and_congr_right fun _ => hb)
    by_cases hy : y = 49 / 10
    · subst hy
      rw [he49, ht49] at hs ⊢
      simp only [and_true, le_refl, true_and, mem_Icc]
      have hlow := hs.apply_of_le (x := 89 / 20) (by norm_num)
      have hend := hs.apply_end
      simp only [zero_mul, add_zero] at hend
      constructor
      · intro h
        refine .inr ⟨?_, ?_⟩
        · by_contra hx
          linarith [hs.apply_of_le (x := x) (by linarith [not_le.1 hx]),
            h.elim (fun e => e.ge.trans' (by linarith : 89 / 20 ≤ a (49 / 10))) And.left]
        · by_contra hx
          have := hs.lt_apply (x := x) (by linarith [not_le.1 hx])
          linarith [h.elim Eq.le And.right]
      · intro h
        have hx : 89 / 20 ≤ x ∧ x ≤ 15 / 2 :=
          h.elim (fun e => e ▸ ⟨by linarith, hatop⟩) id
        exact .inr ⟨hlow.symm.trans_le (hs.monotone hx.1),
          (hs.monotone (hx.2.trans_eq (by ring : (15 / 2 : ℝ) = a (49 / 10) + w))).trans_eq hend⟩
    · simp only [hy, and_false, or_false]
      refine and_congr_right fun h => ?_
      rcases le_or_gt y (39 / 10) with h' | h'
      · rw [hone (.inl h'), slide_self ((hone (.inl h') : t y = 1) ▸ hs)]
      · have hee : e y = a y := by simp only [he, min_eq_left h, max_eq_right h'.le]
        rw [← hee]
        exact hs.apply_eq_iff hs.apply_start
          (.inr (.inl (unitPart_pos (abs_pos.2 (sub_ne_zero.2 hy)))))
  · obtain rfl := hzero h
    rw [he49] at hx
    simp only [mem_bentShape, mem_prod, mem_singleton_iff]
    exact .inr (.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, trivial⟩)

/-- The fourth step: the rays move apart. -/
private theorem exists_collapse_shift {a : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (ha : ∀ y ∈ Icc (-1 : ℝ) (1 / 2), 7 ≤ a y) (hR : ∀ q ∈ R, 1 / 2 ≤ q.2) :
    ∃ k, IsCollapse k (bentShape a (fun y => 2 * Real.smoothStep 0 (1 / 2) y + y / 2)
        (fun y => 2 * Real.smoothStep 0 (1 / 2) y) R)
      (bentShape a (fun y => 2 + y / 2) (fun _ => 2) R) := by
  have hS : ∀ y, Real.smoothStep 0 (1 / 2) y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set δ : ℝ → ℝ := fun y => 2 * unitPart (y + 1) - 2 * Real.smoothStep 0 (1 / 2) y with hδ
  have hδI : ∀ y, δ y ∈ Icc 0 2 := fun y => by
    simp only [hδ]
    rcases le_total y 0 with h | h
    · rw [Real.smoothStep_of_le (by norm_num) h]
      exact ⟨by linarith [unitPart_nonneg (y + 1)], by linarith [unitPart_le_one (y + 1)]⟩
    · rw [unitPart_of_ge (by linarith : 1 ≤ y + 1)]
      exact ⟨by linarith [(hS y).2], by linarith [(hS y).1]⟩
  have hδ0 : ∀ {y}, y ≤ -1 ∨ 1 / 2 ≤ y → δ y = 0 := fun {y} h => by
    simp only [hδ]
    rcases h with h | h
    · rw [Real.smoothStep_of_le (by norm_num) (by linarith), unitPart_of_le (by linarith)]
      ring
    · rw [Real.smoothStep_of_ge (by norm_num) h, unitPart_of_ge (by linarith)]
      ring
  have hfit : ∀ y, IsSlide (-4) 6 (-1) 4 (-1 + δ y) 1 := fun y => by
    obtain ⟨h1, h2⟩ := hδI y
    refine ⟨by norm_num, by linarith, by norm_num, zero_le_one, by norm_num, by linarith⟩
  have hδc : Continuous δ := by
    have := continuous_unitPart.comp (by fun_prop : Continuous fun y : ℝ => y + 1)
    have := (Real.contDiff_smoothStep 0 (1 / 2)).continuous
    fun_prop
  refine ⟨_, isCollapse_slide (lo := fun _ => -4) (hi := fun _ => 6)
    (m := fun _ => -1) (w := fun _ => 4) (n := fun y => -1 + δ y) (s := fun _ => 1)
    continuous_const continuous_const continuous_const continuous_const (by fun_prop)
    continuous_const hfit (fun y => ?_) (fun x y => ?_) fun y h => absurd h one_ne_zero⟩
  · by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hy, by norm_num, by norm_num⟩
    · exact .inr ⟨by rw [hδ0 ((not_and_or.1 hy).imp (fun h => by linarith [not_le.1 h])
        fun h => by linarith [not_le.1 h]), add_zero], rfl⟩
  · have hs := hfit y
    simp only [slideMap, mem_bentShape]
    have hid : δ y = 0 → slide (-4) 6 (-1) 4 (-1 + δ y) 1 x = x := fun h => by
      rw [h, add_zero] at hs ⊢
      exact slide_self hs
    have htr : 0 ≤ y → ∀ c, c ≤ y / 2 →
        (slide (-4) 6 (-1) 4 (-1 + δ y) 1 x = 2 + c ↔
          x = 2 * Real.smoothStep 0 (1 / 2) y + c) ∨ c < 0 := fun hy c hc => by
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact .inr hc0
      left
      rcases le_or_gt (1 / 2) y with h | h
      · rw [hid (hδ0 (.inr h)), Real.smoothStep_of_ge (by norm_num) h, mul_one]
      · refine hs.apply_eq_iff ?_ (.inr (.inl one_pos))
        rw [hs.apply_mid (by linarith [(hS y).1]) (by linarith [(hS y).2])]
        simp only [hδ, unitPart_of_ge (by linarith : 1 ≤ y + 1)]
        ring
    refine or_congr (and_congr_right fun h => ?_) (or_congr ?_ (or_congr
      (and_congr_right fun h => (htr h.1 _ le_rfl).resolve_right (by linarith [h.1]))
      (and_congr_right fun h => ?_)))
    · rcases le_or_gt y (-1) with h1 | h1
      · rw [hid (hδ0 (.inl h1))]
      rcases le_or_gt (1 / 2) y with h2 | h2
      · rw [hid (hδ0 (.inr h2))]
      have := ha y ⟨h1.le, h2.le⟩
      exact hs.apply_eq_iff (hs.apply_of_ge (by linarith)) (.inl fun hc => by linarith [hc.2])
    · constructor <;> intro h
      · rwa [hid (hδ0 (.inr (hR _ h)))] at h
      · rwa [hid (hδ0 (.inr (hR _ h)))]
    · have := (htr h 0 (by linarith)).resolve_right (lt_irrefl _)
      rwa [add_zero, add_zero] at this

/-- The standard graph below the rectangle. -/
private def standardFoot (y : ℝ) : ℝ := 2 + 5 * unitPart ((y + 8) / 2)

private theorem continuous_standardFoot : Continuous standardFoot := by
  have := continuous_unitPart.comp (by fun_prop : Continuous fun y : ℝ => (y + 8) / 2)
  unfold standardFoot
  fun_prop

private theorem standardFoot_mem (y : ℝ) : standardFoot y ∈ Icc 2 7 :=
  ⟨by linarith [standardFoot.eq_1 y, unitPart_nonneg ((y + 8) / 2)],
    by linarith [standardFoot.eq_1 y, unitPart_le_one ((y + 8) / 2)]⟩

private theorem standardFoot_of_le {y : ℝ} (h : y ≤ -8) : standardFoot y = 2 := by
  rw [standardFoot, unitPart_of_le (by linarith)]
  norm_num

private theorem standardFoot_of_ge {y : ℝ} (h : -6 ≤ y) : standardFoot y = 7 := by
  rw [standardFoot, unitPart_of_ge (by linarith)]
  norm_num

/-- The fifth step: the graph becomes the standard one. -/
private theorem exists_collapse_foot {a : ℝ → ℝ} (hac : Continuous a)
    (hamem : ∀ y, a y ∈ Icc (2 : ℝ) 8) (halow : ∀ y ≤ -8, a y = 2)
    (hahigh : ∀ y ∈ Icc (-6 : ℝ) (49 / 10), 7 ≤ a y) :
    ∃ k, IsCollapse k
      (bentShape a (fun y => 2 + y / 2) (fun _ => 2)
        (Icc (89 / 20) (a (49 / 10)) ×ˢ {49 / 10}))
      (bentShape standardFoot (fun y => 2 + y / 2) (fun _ => 2)
        (Icc (89 / 20) 7 ×ˢ {49 / 10})) := by
  set lo : ℝ → ℝ := fun y => max 1 (min 5 (5 + 4 * (y + 1) / 5)) with hlo
  set m : ℝ → ℝ := fun y => a (min y (49 / 10)) with hm
  set n : ℝ → ℝ := fun y =>
    standardFoot y + (m y - standardFoot y) * unitPart (y - 49 / 10) with hn
  have hlo1 : ∀ y, lo y ≤ 5 ∧ 1 ≤ lo y ∧ (y ≤ -6 → lo y = 1) ∧ (-1 ≤ y → lo y = 5) := fun y => by
    simp only [hlo]
    refine ⟨max_le (by norm_num) (min_le_left _ _), le_max_left _ _, fun h => ?_, fun h => ?_⟩
    · exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hm7 : ∀ y, -6 ≤ y → 7 ≤ m y := fun y h =>
    hahigh _ ⟨le_min h (by norm_num), min_le_right _ _⟩
  have hfit : ∀ y, IsSlide (lo y) (19 / 2) (m y) 0 (n y) 1 := fun y => by
    have h1 := standardFoot_mem y
    have h2 := hamem (min y (49 / 10))
    have hu := unitPart_nonneg (y - 49 / 10)
    have hu' := unitPart_le_one (y - 49 / 10)
    have hup : n y ≤ 8 := by simp only [hn]; nlinarith [h1.2, h2.2]
    refine ⟨?_, ?_, le_rfl, zero_le_one, by linarith [h2.2], by linarith⟩ <;>
      rcases lt_or_ge y (-6) with h | h
    · linarith [(hlo1 y).2.2.1 h.le, h2.1]
    · linarith [(hlo1 y).1, hm7 y h]
    · rw [(hlo1 y).2.2.1 h.le]
      simp only [hn, unitPart_of_le (by linarith : y - 49 / 10 ≤ 0)]
      linarith [h1.1]
    · have := hm7 y h
      simp only [hn, standardFoot_of_ge h] at *
      nlinarith [(hlo1 y).1]
  have hnm : ∀ {y}, y ≤ -8 ∨ 59 / 10 ≤ y → n y = m y := fun {y} h => by
    simp only [hn]
    rcases h with h | h
    · rw [standardFoot_of_le h]
      simp only [hm, halow _ ((min_le_left _ _).trans h), sub_self, zero_mul, add_zero]
    · rw [unitPart_of_ge (by linarith)]
      ring
  have hloc : Continuous lo := by fun_prop
  have hmc : Continuous m := hac.comp (by fun_prop)
  have hnc : Continuous n := continuous_standardFoot.add ((hmc.sub continuous_standardFoot).mul
    (continuous_unitPart.comp (by fun_prop)))
  refine ⟨_, isCollapse_slide (lo := lo) (hi := fun _ => 19 / 2) (m := m) (w := fun _ => 0)
    (n := n) (s := fun _ => 1) hloc continuous_const hmc continuous_const hnc continuous_const
    hfit (fun y => ?_) (fun x y => ?_) fun y h => absurd h one_ne_zero⟩
  · by_cases hy : y ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hy, by linarith [(hlo1 y).2.1], by norm_num⟩
    · exact .inr ⟨hnm ((not_and_or.1 hy).imp (fun h => by linarith [not_le.1 h])
        fun h => by linarith [not_le.1 h]), rfl⟩
  · have hs := hfit y
    simp only [slideMap, mem_bentShape, mem_prod, mem_singleton_iff]
    have hlow : ∀ c, -1 ≤ y → c ≤ 5 →
        (slide (lo y) (19 / 2) (m y) 0 (n y) 1 x = c ↔ x = c) := fun c hy hc =>
      hs.apply_eq_iff (hs.apply_of_le (hc.trans_eq ((hlo1 y).2.2.2 hy).symm))
        (.inr (.inl one_pos))
    refine or_congr (and_congr_right fun h => ?_) (or_congr ?_ (or_congr
      (and_congr_right fun h => hlow _ (by linarith [h.1]) (by linarith [h.2]))
      (and_congr_right fun h => hlow _ (by linarith) (by norm_num))))
    · have e1 : m y = a y := by simp only [hm, min_eq_left h]
      have e2 : n y = standardFoot y := by
        simp only [hn, unitPart_of_le (by linarith : y - 49 / 10 ≤ 0), mul_zero, add_zero]
      rw [← e1, ← e2]
      exact hs.apply_eq_iff hs.apply_start (.inr (.inr rfl))
    · refine and_congr_left fun h => ?_
      subst h
      have e1 : m (49 / 10) = a (49 / 10) := by simp [hm]
      have e2 : n (49 / 10) = 7 := by
        simp only [hn, sub_self, unitPart_of_le le_rfl, mul_zero, add_zero,
          standardFoot_of_ge (by norm_num : (-6 : ℝ) ≤ 49 / 10)]
      have h5 := hs.apply_of_le (x := 89 / 20)
        (by rw [(hlo1 _).2.2.2 (by norm_num)]; norm_num)
      have hst := hs.apply_start
      rw [e1, e2] at hst
      simp only [e1, e2, mem_Icc] at *
      have hmono := hs.strictMono (.inr rfl)
      refine and_congr ?_ ?_
      · conv_lhs => rw [← h5, hmono.le_iff_le]
      · conv_lhs => enter [2]; rw [← hst]
        exact hmono.le_iff_le

/-- The graph to which the bent line unfolds. -/
private def unfoldedGraph (y : ℝ) : ℝ := 2 + 5 * min (unitPart ((y + 8) / 2)) (unitPart (-y))

private theorem unfoldedGraph_eq {y : ℝ} :
    (y ≤ -1 → unfoldedGraph y = standardFoot y) ∧
      (-6 ≤ y → y ≤ 0 → -1 ≤ y → unfoldedGraph y = 2 - 5 * y) ∧
      (0 ≤ y → unfoldedGraph y = 2) := by
  refine ⟨fun h => ?_, fun h h' h'' => ?_, fun h => ?_⟩
  · rw [unfoldedGraph, unitPart_of_ge (by linarith : (1 : ℝ) ≤ -y),
      min_eq_left (unitPart_le_one _)]
    rfl
  · rw [unfoldedGraph, unitPart_of_ge (by linarith : (1 : ℝ) ≤ (y + 8) / 2),
      unitPart_eq ⟨by linarith, by linarith⟩, min_eq_right (by linarith)]
    ring
  · rw [unfoldedGraph, unitPart_of_le (by linarith : -y ≤ 0), min_eq_right (unitPart_nonneg _)]
    norm_num

private theorem continuous_unfoldedGraph : Continuous unfoldedGraph := by
  have := continuous_unitPart.comp (by fun_prop : Continuous fun y : ℝ => (y + 8) / 2)
  have := continuous_unitPart.comp (by fun_prop : Continuous fun y : ℝ => -y)
  unfold unfoldedGraph
  fun_prop

/-- The sixth step: the verticals unfold the shape into a graph. -/
private theorem exists_collapse_fold :
    ∃ k, IsCollapse k
      (bentShape standardFoot (fun y => 2 + y / 2) (fun _ => 2)
        (Icc (89 / 20) 7 ×ˢ {49 / 10}))
      {q | q.1 = unfoldedGraph q.2} := by
  set U : ℝ → ℝ := fun x => max 0 (min (49 / 10) (2 * (x - 2))) with hU
  set T : ℝ → ℝ := fun x => -(max 0 (min 5 (x - 2))) / 5 with hT
  set n : ℝ → ℝ := fun x => U x + (T x - U x) * unitPart ((9 - x) / 2) with hn
  have hUI : ∀ x, U x ∈ Icc 0 (49 / 10) := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hTI : ∀ x, T x ∈ Icc (-1) 0 := fun x => by
    have h1 : (0 : ℝ) ≤ max 0 (min 5 (x - 2)) := le_max_left _ _
    have h2 : max 0 (min 5 (x - 2)) ≤ 5 := max_le (by norm_num) (min_le_left _ _)
    simp only [hT]
    constructor <;> linarith
  have hfit : ∀ x, IsSlide (-5) 6 (U x) 0 (n x) 1 := fun x => by
    obtain ⟨h1, h2⟩ := hUI x
    obtain ⟨h3, h4⟩ := hTI x
    have hu := unitPart_nonneg ((9 - x) / 2)
    have hu' := unitPart_le_one ((9 - x) / 2)
    refine ⟨by linarith, ?_, le_rfl, zero_le_one, by linarith, ?_⟩ <;> simp only [hn] <;> nlinarith
  have hleft : ∀ {x}, x ≤ 2 → n x = U x := fun {x} h => by
    simp only [hn, hU, hT]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  have hright : ∀ {x}, 9 ≤ x → n x = U x := fun {x} h => by
    simp only [hn, unitPart_of_le (by linarith : (9 - x) / 2 ≤ 0), mul_zero, add_zero]
  have hUc : Continuous U := by fun_prop
  have hTc : Continuous T := by fun_prop
  have hnc : Continuous n := hUc.add ((hTc.sub hUc).mul
    (continuous_unitPart.comp (by fun_prop)))
  refine ⟨_, (isCollapse_slide (lo := fun _ => -5) (hi := fun _ => 6) (m := U) (w := fun _ => 0)
    (n := n) (s := fun _ => 1)
    (L := Prod.swap ⁻¹' bentShape standardFoot (fun y => 2 + y / 2) (fun _ => 2)
      (Icc (89 / 20) 7 ×ˢ {49 / 10}))
    (L' := Prod.swap ⁻¹' {q | q.1 = unfoldedGraph q.2})
    continuous_const continuous_const hUc continuous_const hnc continuous_const
    hfit (fun x => ?_) (fun y x => ?_) fun y h => absurd h one_ne_zero).swap⟩
  · by_cases hx : x ∈ Icc (-10 : ℝ) 10
    · exact .inl ⟨hx, by norm_num, by norm_num⟩
    · exact .inr ⟨(not_and_or.1 hx).elim (fun h => hleft (by linarith [not_le.1 h]))
        fun h => hright (by linarith [not_le.1 h]), rfl⟩
  have hs := hfit x
  simp only [slideMap, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, mem_bentShape, mem_prod,
    mem_singleton_iff]
  obtain ⟨hZ1, hZ2, hZ3⟩ := unfoldedGraph_eq (y := y)
  rcases le_or_gt x 2 with hx | hx
  · rw [hleft hx] at hs ⊢
    rw [slide_self hs]
    constructor
    · intro e
      rcases le_or_gt 0 y with hy | hy
      · exact .inr (.inr (.inr ⟨hy, e.trans (hZ3 hy)⟩))
      rcases le_or_gt y (-1) with hy' | hy'
      · exact .inl ⟨by linarith, e.trans (hZ1 hy')⟩
      · linarith [hZ2 (by linarith) hy.le hy'.le]
    · rintro (⟨-, e⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, e⟩ | ⟨h, e⟩)
      · have hy : y ≤ -1 := by
          by_contra hy
          linarith [standardFoot_of_ge (y := y) (by linarith [not_le.1 hy])]
        rw [e, hZ1 hy]
      · linarith
      · rw [hZ3 h.1]
        linarith [h.1]
      · rw [hZ3 h, e]
  have hc : x ≤ 7 → n x = T x := fun h => by
    simp only [hn, unitPart_of_ge (by linarith : (1 : ℝ) ≤ (9 - x) / 2)]
    ring
  have hTx : x ≤ 7 → T x = -(x - 2) / 5 := fun h => by
    simp only [hT, min_eq_right (by linarith : x - 2 ≤ 5), max_eq_right (by linarith : 0 ≤ x - 2)]
  have hU1 : ∀ y, y ≤ 49 / 10 → x = 2 + y / 2 → U x = y := fun y hy e => by
    have h1 : min (49 / 10 : ℝ) (2 * (x - 2)) = y :=
      (min_eq_right (by linarith)).trans (by linarith)
    simp only [hU]
    rw [h1, max_eq_right (by linarith)]
  have hU2 : 89 / 20 ≤ x → U x = 49 / 10 := fun h => by
    simp only [hU]
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hm := hs.strictMono (.inr rfl)
  have hf := hs.apply_start
  constructor
  · intro e
    generalize hv : slide (-5) 6 (U x) 0 (n x) 1 y = v at e
    obtain ⟨hV1, hV2, hV3⟩ := unfoldedGraph_eq (y := v)
    rcases le_or_gt v (-5) with h | h
    · obtain rfl := (hs.apply_eq_iff (hs.apply_of_le h) (.inr (.inr rfl))).1 hv
      exact .inl ⟨by linarith, e.trans (hV1 (by linarith))⟩
    have hv0 : v ≤ 0 := by
      by_contra h0
      linarith [hV3 (not_le.1 h0).le]
    rcases le_or_gt v (-1) with h1 | h1
    · rw [hV1 h1, standardFoot_of_ge (by linarith)] at e
      subst e
      rw [hc le_rfl, hTx le_rfl] at hf hs hm hv
      have hy : y ≤ U 7 := hm.le_iff_le.1 (by rw [hf, hv]; linarith)
      have hy' : -5 < y := hm.lt_iff_lt.1 (by rw [hs.apply_of_le le_rfl, hv]; exact h)
      rw [hU2 (by norm_num)] at hy
      exact .inl ⟨hy, (standardFoot_of_ge (by linarith)).symm⟩
    · rw [hV2 (by linarith) hv0 h1.le] at e
      have hy : y = U x := (hs.apply_eq_iff hf (.inr (.inr rfl))).1
        (by rw [hv, hc (by linarith), hTx (by linarith)]; linarith)
      rcases le_or_gt x (89 / 20) with h2 | h2
      · have : U x = 2 * (x - 2) := by
          simp only [hU]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        exact .inr (.inr (.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩))
      · exact .inr (.inl ⟨⟨h2.le, by linarith⟩, hy.trans (hU2 h2.le)⟩)
  · have hkey : x ≤ 7 → x = unfoldedGraph (n x) := fun h => by
      rw [hc h, hTx h, unfoldedGraph_eq.2.1 (by linarith) (by linarith) (by linarith)]
      ring
    rintro (⟨hy, e⟩ | ⟨h, rfl⟩ | ⟨h, e⟩ | ⟨-, e⟩)
    · rcases le_or_gt y (-5) with h | h
      · rw [hs.apply_of_le h, hZ1 (by linarith)]
        exact e
      · rw [standardFoot_of_ge (by linarith)] at e
        subst e
        rw [hc le_rfl, hTx le_rfl] at hf hs hm ⊢
        have h1 := hm.monotone (hy.trans_eq (hU2 (by norm_num)).symm)
        have h2 := hm h
        rw [hf] at h1
        rw [hs.apply_of_le le_rfl] at h2
        rw [unfoldedGraph_eq.1 (h1.trans_eq (by norm_num)), standardFoot_of_ge (by linarith)]
    · rw [← hU2 h.1, hf]
      exact hkey h.2
    · rw [← hU1 y h.2 e, hf]
      exact hkey (by linarith [h.2])
    · linarith

/-- The last step: a graph becomes the line. -/
private theorem exists_collapse_graph :
    ∃ k, IsCollapse k {q | q.1 = unfoldedGraph q.2} {q | q.1 = 2} := by
  have hI : ∀ y, unfoldedGraph y ∈ Icc 2 7 := fun y => by
    have h1 := unitPart_nonneg ((y + 8) / 2)
    have h2 := unitPart_nonneg (-y)
    have h3 := (min_le_left (unitPart ((y + 8) / 2)) (unitPart (-y))).trans (unitPart_le_one _)
    constructor <;> simp only [unfoldedGraph] <;> linarith [le_min h1 h2]
  have hfit : ∀ y, IsSlide 0 9 (unfoldedGraph y) 0 2 1 := fun y => by
    refine ⟨?_, by norm_num, le_rfl, zero_le_one, ?_, by norm_num⟩ <;>
      linarith [(hI y).1, (hI y).2]
  refine ⟨_, isCollapse_slide (lo := fun _ => 0) (hi := fun _ => 9) (m := unfoldedGraph)
    (w := fun _ => 0) (n := fun _ => 2) (s := fun _ => 1) continuous_const continuous_const
    continuous_unfoldedGraph continuous_const continuous_const continuous_const hfit
    (fun y => ?_) (fun x y => (hfit y).apply_eq_iff (hfit y).apply_start (.inr (.inr rfl)))
    fun y h => absurd h one_ne_zero⟩
  by_cases hy : y ∈ Icc (-10 : ℝ) 10
  · exact .inl ⟨hy, by norm_num, by norm_num⟩
  · refine .inr ⟨(?_ : unfoldedGraph y = 2).symm, rfl⟩
    rcases not_and_or.1 hy with h | h
    · rw [unfoldedGraph_eq.1 (by linarith [not_le.1 h]),
        standardFoot_of_le (by linarith [not_le.1 h])]
    · exact unfoldedGraph_eq.2.2 (by linarith [not_le.1 h])

/-- **The bent line collapses onto the line.** -/
theorem exists_collapse_bentLine {a : ℝ → ℝ} (ha : Continuous a)
    (hamem : ∀ y, a y ∈ Icc (2 : ℝ) 8) (halow : ∀ y ≤ -8, a y = 2)
    (hahigh : ∀ y ∈ Icc (-6 : ℝ) (49 / 10), 7 ≤ a y) (hatop : a (49 / 10) ≤ 15 / 2) :
    ∃ k, IsCollapse k (bentLine a) {q | q.1 = 2} := by
  have hS : ∀ y, 2 * Real.smoothStep 0 (1 / 2) y ≤ 2 := fun y => by
    have h : Real.smoothStep 0 (1 / 2) y ≤ 1 := Real.smoothTransition.le_one _
    linarith
  have hS1 : ∀ y ∈ Icc (39 / 10 : ℝ) (49 / 10),
      2 * Real.smoothStep 0 (1 / 2) y + y / 2 = 2 + y / 2 := fun y hy => by
    rw [Real.smoothStep_of_ge (by norm_num) (by linarith [hy.1]), mul_one]
  obtain ⟨k₁, h₁⟩ := exists_collapse_rect (a := a)
    (α := fun y => 2 * Real.smoothStep 0 (1 / 2) y + y / 2) hS
  obtain ⟨k₂, h₂⟩ := exists_collapse_left (a := a)
    (fun y hy => hahigh y ⟨by linarith [hy.1], hy.2⟩) hS1 hS
  obtain ⟨k₃, h₃⟩ := exists_collapse_right (β := fun y => 2 * Real.smoothStep 0 (1 / 2) y) ha
    (fun y hy => ⟨hahigh y ⟨by linarith [hy.1], hy.2⟩, (hamem y).2⟩) hatop
    (α := fun y => 2 * Real.smoothStep 0 (1 / 2) y + y / 2)
    (fun y hy => by linarith [hS y, hy.2]) hS
  obtain ⟨k₄, h₄⟩ := exists_collapse_shift (a := a)
    (R := Icc (89 / 20) (a (49 / 10)) ×ˢ {49 / 10})
    (fun y hy => hahigh y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun q hq => by rw [show q.2 = 49 / 10 from hq.2]; norm_num)
  obtain ⟨k₅, h₅⟩ := exists_collapse_foot ha hamem halow hahigh
  obtain ⟨k₆, h₆⟩ := exists_collapse_fold
  obtain ⟨k₇, h₇⟩ := exists_collapse_graph
  exact ⟨_, h₇.comp (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))))⟩

end DefectTQFT.FRS

end
