/-
The model fragment with the pushed bend against the disc of the insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.BentPlane
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Bends

/-!
# The disc of an insertion in the plane of a frame

In the plane of a frame the disc of an insertion is round of radius `24 / 5` in the coordinates
`(x - 2 ω y, y)`, `ω` the step from `0` to `1` over `[0, 1 / 2]`, in which the middle line above
the insertion is a radius.  With the bend pushed down, the model fragment leaves the disc of
radius `29 / 10` once, leaves that of radius `9 / 2` along two radii and is outside the disc the
bent line.

## Main definitions

* `DefectTQFT.FRS.unbend`, `DefectTQFT.FRS.rebend`: the coordinates.
* `DefectTQFT.FRS.framePicture`: the points of the fragment in a frame.

## Main results

* `DefectTQFT.FRS.framePicture_iff_onRays`, `DefectTQFT.FRS.framePicture_iff_bentLine`: the
  fragment near the circle and outside.
* `DefectTQFT.FRS.framePicture_sphere`, `DefectTQFT.FRS.framePicture_near_exit`: its only point
  on the circle of radius `29 / 10`, and the fragment near it.
* `DefectTQFT.FRS.isPreconnected_framePicture_annulus`: the part between the two circles is
  connected.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- The offset of the middle line over a level. -/
def lineShift (y : ℝ) : ℝ :=
  2 * smoothStep 0 (1 / 2) y

/-- The coordinates of the disc of an insertion in a frame. -/
def unbend (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - lineShift q.2, q.2)

/-- The point of a frame with given disc coordinates. -/
def rebend (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + lineShift w.2, w.2)

/-- The square of the distance from the insertion in the coordinates of the disc. -/
def discSq (q : ℝ × ℝ) : ℝ :=
  (q.1 - lineShift q.2) ^ 2 + q.2 ^ 2

theorem rebend_unbend (q : ℝ × ℝ) : rebend (unbend q) = q := by
  simp [rebend, unbend]

theorem unbend_rebend (w : ℝ × ℝ) : unbend (rebend w) = w := by
  simp [rebend, unbend]

theorem contDiff_lineShift : ContDiff ℝ ∞ lineShift :=
  contDiff_const.mul (contDiff_smoothStep _ _)

theorem contDiff_rebend : ContDiff ℝ ∞ rebend :=
  (contDiff_fst.add (contDiff_lineShift.comp contDiff_snd)).prodMk contDiff_snd

theorem lineShift_mem (y : ℝ) : lineShift y ∈ Icc (0 : ℝ) 2 := by
  have h0 : 0 ≤ smoothStep 0 (1 / 2) y := smoothTransition.nonneg _
  have h1 : smoothStep 0 (1 / 2) y ≤ 1 := smoothTransition.le_one _
  constructor <;> unfold lineShift <;> linarith

theorem lineShift_of_ge {y : ℝ} (h : 1 / 2 ≤ y) : lineShift y = 2 := by
  rw [lineShift, smoothStep_of_ge (by norm_num) h, mul_one]

theorem lineShift_of_le {y : ℝ} (h : y ≤ 0) : lineShift y = 0 := by
  rw [lineShift, smoothStep_of_le (by norm_num) h, mul_zero]

/-- The disc lies well inside the region of the fragment. -/
theorem mem_of_discSq_le {q : ℝ × ℝ} (h : discSq q ≤ 25) :
    q ∈ Icc (-5 : ℝ) 7 ×ˢ Icc (-5 : ℝ) 5 := by
  obtain ⟨l0, l2⟩ := lineShift_mem q.2
  unfold discSq at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (q.1 - lineShift q.2), sq_nonneg q.2]

/-- The levels over which the projection of a ribbon of the model is drawn. -/
def ExitRibbon.drawnSpan : ExitRibbon → ℝ × ℝ
  | .left => (0, 1)
  | .right => (0, 1)
  | r => r.modelSpan

/-- The graph of a ribbon of the model along the pushed bend. -/
def ExitRibbon.graphPoint (r : ExitRibbon) (y : ℝ) : ℝ × ℝ :=
  (r.modelPlace slitBend y, y)

/-- A point of a rectangle of the fragment. -/
def ExitCoupon.rectSet (c : ExitCoupon) : Set (ℝ × ℝ) :=
  Icc c.rect.1.1 c.rect.1.2 ×ˢ Icc c.rect.2.1 c.rect.2.2

/-- The fragment in a frame and the middle line where it runs outside the region. -/
def framePicture : Set (ℝ × ℝ) :=
  (⋃ c : ExitCoupon, c.rectSet) ∪
    (⋃ r : ExitRibbon, r.graphPoint '' Icc r.drawnSpan.1 r.drawnSpan.2) ∪
    {q | q.1 = 2 ∧ (q.2 ≤ -9 ∨ 7 ≤ q.2)}

/-- The two radii along which the fragment leaves the disc. -/
def exitRays : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ (q.1 - lineShift q.2 = 0 ∨ q.1 - lineShift q.2 = q.2 / 2)}

/-- Where a rectangle of the fragment lies. -/
theorem ExitCoupon.discSq_rectSet (c : ExitCoupon) {q : ℝ × ℝ} (hq : q ∈ c.rectSet) :
    match c with
    | .fan => discSq q ∈ Ioo (841 / 100 : ℝ) (81 / 4)
    | .leftEdge => discSq q ∈ Ioo (841 / 100 : ℝ) (81 / 4)
    | .rightEdge => 576 / 25 < discSq q
    | _ => discSq q < 841 / 100 := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hq
  cases c <;> simp only [ExitCoupon.rect] at hx1 hx2 hy1 hy2 <;>
    simp only [discSq, mem_Ioo, lineShift_of_ge (show 1 / 2 ≤ q.2 by linarith)] <;>
    first
      | nlinarith
      | (constructor <;> nlinarith)

theorem ExitRibbon.discSq_graphPoint_inner (r : ExitRibbon) {y : ℝ}
    (hy : y ∈ Icc r.drawnSpan.1 r.drawnSpan.2)
    (hr : r = .left ∨ r = .right ∨ r = .pairField ∨ r = .pairEdge ∨ r = .stub) :
    discSq (r.graphPoint y) < 841 / 100 := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨l0, l2⟩ := lineShift_mem y
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [drawnSpan, modelSpan, levels, mem_Icc] at hy <;>
    simp only [discSq, graphPoint, modelPlace, place, columnSlot, Bool.false_eq_true, if_false,
      if_true]
  · nlinarith
  · rcases le_or_gt (1 / 2) y with h | h
    · rw [lineShift_of_ge h]
      nlinarith
    · nlinarith
  all_goals
    rw [lineShift_of_ge (by linarith)]
    nlinarith

theorem ExitRibbon.discSq_into (y : ℝ) :
    576 / 25 < discSq (ExitRibbon.into.graphPoint y) := by
  simp only [discSq, graphPoint, modelPlace]
  obtain ⟨l0, l2⟩ := lineShift_mem y
  rcases le_or_gt (-6) y with h | h
  · rw [slitBend_of_ge h]
    nlinarith
  · nlinarith [sq_nonneg (slitBend y - lineShift y)]

theorem exitPath_sub_mem {y : ℝ} (hy : 1 / 2 ≤ y) :
    exitPath y - lineShift y ∈ Icc (-1 : ℝ) 0 := by
  obtain ⟨h1, h2⟩ := exitPath_mem y
  rw [lineShift_of_ge hy]
  constructor <;> linarith

/-- The leg bent to the second radius, in the disc coordinates. -/
theorem fanPath_sub_mem {y : ℝ} (hy : y ∈ Icc (63 / 20 : ℝ) (49 / 10)) :
    fanPath y - lineShift y ∈ Icc (3 / 4 : ℝ) (49 / 20) ∧
      (y ≤ 39 / 10 → fanPath y - lineShift y ≤ 39 / 20) ∧
      (39 / 10 ≤ y → fanPath y - lineShift y = y / 2) := by
  rw [lineShift_of_ge (by linarith [hy.1])]
  have h0 : 0 ≤ smoothStep (18 / 5) (39 / 10) y := smoothTransition.nonneg _
  have h1 : smoothStep (18 / 5) (39 / 10) y ≤ 1 := smoothTransition.le_one _
  have hd : 0 ≤ 2 + y / 2 - 11 / 4 := by linarith [hy.1]
  have ha := mul_nonneg hd h0
  have hb := mul_le_of_le_one_right hd h1
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [fanPath]
    linarith
  · rw [fanPath]
    linarith [hy.2]
  · rw [fanPath]
    linarith
  · rw [fanPath_of_ge h]
    ring

theorem ExitRibbon.discSq_exit {y : ℝ} (hy : y ∈ Icc (2 : ℝ) (33 / 10)) :
    discSq (ExitRibbon.exit.graphPoint y) < 81 / 4 ∧
      y ^ 2 ≤ discSq (ExitRibbon.exit.graphPoint y) ∧
      (y ≤ 59 / 20 → exitPath y = 2 ∧ discSq (ExitRibbon.exit.graphPoint y) = y ^ 2) := by
  obtain ⟨h1, h2⟩ := exitPath_sub_mem (show 1 / 2 ≤ y by linarith [hy.1])
  simp only [discSq, graphPoint, modelPlace, place]
  refine ⟨by nlinarith [hy.1, hy.2], le_add_of_nonneg_left (sq_nonneg _),
    fun h => ⟨exitPath_of_le h, ?_⟩⟩
  rw [exitPath_of_le h, lineShift_of_ge (by linarith [hy.1])]
  ring

theorem ExitRibbon.discSq_fanLeft {y : ℝ} (hy : y ∈ Icc (63 / 20 : ℝ) (33 / 10)) :
    discSq (ExitRibbon.fanLeft.graphPoint y) ∈ Ioo (841 / 100 : ℝ) (81 / 4) := by
  simp only [discSq, graphPoint, modelPlace, place, lineShift_of_ge (show 1 / 2 ≤ y by
    linarith [hy.1]), mem_Ioo]
  constructor <;> nlinarith [hy.1, hy.2]

theorem ExitRibbon.discSq_out {y : ℝ} (hy : 1 / 2 ≤ y) :
    discSq (ExitRibbon.out.graphPoint y) = y ^ 2 := by
  simp [discSq, graphPoint, modelPlace, place, lineShift_of_ge hy]

theorem ExitRibbon.discSq_fanRight {y : ℝ} (hy : y ∈ Icc (63 / 20 : ℝ) (49 / 10)) :
    841 / 100 < discSq (ExitRibbon.fanRight.graphPoint y) ∧
      (y ≤ 39 / 10 → discSq (ExitRibbon.fanRight.graphPoint y) < 81 / 4) ∧
      (39 / 10 ≤ y → discSq (ExitRibbon.fanRight.graphPoint y) = 5 / 4 * y ^ 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := fanPath_sub_mem hy
  simp only [discSq, graphPoint, modelPlace, place]
  refine ⟨by nlinarith [hy.1], fun h => by nlinarith [h3 h, hy.1], fun h => ?_⟩
  rw [h4 h]
  ring

/-- **Between the circle of radius `9 / 2` and the disc's circle the fragment is two radii.** -/
theorem framePicture_iff_onRays {q : ℝ × ℝ} (h₁ : 81 / 4 ≤ discSq q)
    (h₂ : discSq q ≤ 576 / 25) : q ∈ framePicture ↔ q ∈ exitRays := by
  constructor
  · rintro ((hq | hq) | ⟨hx, hy⟩)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
      have := c.discSq_rectSet hc
      cases c <;> simp only [mem_Ioo] at this <;> linarith
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hq
      cases r
      case into => linarith [ExitRibbon.discSq_into y]
      case exit => linarith [(ExitRibbon.discSq_exit hy).1]
      case fanLeft => linarith [(ExitRibbon.discSq_fanLeft hy).2]
      case out =>
        have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
        refine ⟨show 0 ≤ y by linarith, Or.inl ?_⟩
        simp [ExitRibbon.graphPoint, ExitRibbon.modelPlace, ExitRibbon.place,
          lineShift_of_ge (show 1 / 2 ≤ y by linarith)]
      case fanRight =>
        have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
        obtain ⟨-, hlo, -⟩ := ExitRibbon.discSq_fanRight hy
        have h' : 39 / 10 ≤ y := by
          by_contra h'
          linarith [hlo (le_of_not_ge h')]
        exact ⟨show 0 ≤ y by linarith, Or.inr ((fanPath_sub_mem hy).2.2 h')⟩
      all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy (by simp)]
    · have := mem_of_discSq_le (show discSq q ≤ 25 by linarith)
      rcases hy with hy | hy <;> linarith [this.2.1, this.2.2]
  · rintro ⟨hy, hu | hu⟩ <;> refine Or.inl (Or.inr (mem_iUnion.2 ?_))
    · have hd : discSq q = q.2 ^ 2 := by rw [discSq, hu]; ring
      have hy1 : 63 / 20 ≤ q.2 := by nlinarith
      refine ⟨.out, q.2, ⟨hy1, show q.2 ≤ 8 by nlinarith⟩, Prod.ext ?_ rfl⟩
      show (2 : ℝ) = q.1
      rw [lineShift_of_ge (by linarith)] at hu
      linarith
    · have hd : discSq q = 5 / 4 * q.2 ^ 2 := by rw [discSq, hu]; ring
      have hy1 : 39 / 10 ≤ q.2 := by nlinarith
      refine ⟨.fanRight, q.2, ⟨show 63 / 20 ≤ q.2 by linarith,
        show q.2 ≤ 49 / 10 by nlinarith⟩, Prod.ext ?_ rfl⟩
      show fanPath q.2 = q.1
      rw [fanPath_of_ge hy1]
      rw [lineShift_of_ge (by linarith)] at hu
      linarith

/-- **In the disc the bent line is the two radii.** -/
theorem bentLine_iff_onRays {q : ℝ × ℝ} (h : discSq q ≤ 576 / 25) :
    q ∈ bentLine slitBend ↔ q ∈ exitRays := by
  obtain ⟨⟨-, -⟩, hy1, hy2⟩ := mem_of_discSq_le (show discSq q ≤ 25 by linarith)
  have hy3 : q.2 ≤ 24 / 5 := by unfold discSq at h; nlinarith
  constructor
  · rintro (((⟨hy, hx⟩ | ⟨hx, hy⟩) | ⟨hy, hx⟩) | ⟨hy, hx⟩)
    · have := ExitRibbon.discSq_into q.2
      rw [show ExitRibbon.into.graphPoint q.2 = q from Prod.ext hx.symm rfl] at this
      linarith
    · linarith [hy.1]
    · exact ⟨hy.1, Or.inr (show q.1 - lineShift q.2 = q.2 / 2 by rw [hx, lineShift]; ring)⟩
    · exact ⟨hy, Or.inl (show q.1 - lineShift q.2 = 0 by rw [hx, lineShift]; ring)⟩
  · rintro ⟨hy, hu | hu⟩
    · exact Or.inr ⟨hy, by rw [lineShift] at hu; linarith⟩
    · exact Or.inl (Or.inr ⟨⟨hy, by linarith⟩, by rw [lineShift] at hu; linarith⟩)

/-- **Outside the disc the fragment is the bent line.** -/
theorem framePicture_iff_bentLine {q : ℝ × ℝ} (hq : q ∈ frameRect) (h : 576 / 25 ≤ discSq q) :
    q ∈ framePicture ↔ q ∈ bentLine slitBend := by
  rcases eq_or_lt_of_le h with e | hlt
  · rw [framePicture_iff_onRays (by linarith) e.ge, bentLine_iff_onRays e.ge]
  obtain ⟨-, hy1, hy2⟩ := hq
  constructor
  · rintro ((hc | hr) | ⟨hx, hy⟩)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
      have := c.discSq_rectSet hc
      cases c <;> simp only [mem_Ioo] at this <;>
        first | linarith | linarith [this.1, this.2] | exact Or.inl (Or.inl (Or.inr hc))
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hr
      cases r
      case into => exact Or.inl (Or.inl (Or.inl ⟨hy.2, rfl⟩))
      case exit => linarith [(ExitRibbon.discSq_exit hy).1]
      case fanLeft => linarith [(ExitRibbon.discSq_fanLeft hy).2]
      case out =>
        have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
        refine Or.inr ⟨show 0 ≤ y by linarith, show (2 : ℝ) = 2 * smoothStep 0 (1 / 2) y from ?_⟩
        rw [smoothStep_of_ge (by norm_num) (by linarith), mul_one]
      case fanRight =>
        have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
        have hy2 : y ≤ (49 / 10 : ℝ) := hy.2
        obtain ⟨-, hlo, -⟩ := ExitRibbon.discSq_fanRight hy
        have h' : 39 / 10 ≤ y := by
          by_contra h'
          linarith [hlo (le_of_not_ge h')]
        refine Or.inl (Or.inr ⟨⟨show 0 ≤ y by linarith, hy2⟩, ?_⟩)
        show fanPath y = 2 * smoothStep 0 (1 / 2) y + y / 2
        rw [smoothStep_of_ge (by norm_num) (by linarith), fanPath_of_ge h']
        ring
      all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy (by simp)]
    · rcases hy with hy | hy
      · refine Or.inl (Or.inl (Or.inl ⟨by linarith, ?_⟩))
        rw [slitBend_of_le (by linarith)]
        exact hx
      · refine Or.inr ⟨by linarith, ?_⟩
        rw [smoothStep_of_ge (by norm_num) (by linarith), mul_one]
        exact hx
  · rintro (((⟨hy, hx⟩ | hr) | ⟨hy, hx⟩) | ⟨hy, hx⟩)
    · rcases lt_or_ge q.2 (-10) with h10 | h10
      · exact Or.inr ⟨by rw [hx, slitBend_of_le (by linarith)], Or.inl (by linarith)⟩
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨.into, q.2, ⟨h10, hy⟩, Prod.ext hx.symm rfl⟩))
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨.rightEdge, hr⟩))
    · have hd : discSq q = 5 / 4 * q.2 ^ 2 := by rw [discSq, lineShift, hx]; ring
      have h39 : 39 / 10 ≤ q.2 := by nlinarith [hy.1]
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨.fanRight, q.2,
        ⟨show 63 / 20 ≤ q.2 by linarith, hy.2⟩, Prod.ext ?_ rfl⟩))
      show fanPath q.2 = q.1
      rw [fanPath_of_ge h39, hx, smoothStep_of_ge (by norm_num) (by linarith)]
      ring
    · have hd : discSq q = q.2 ^ 2 := by rw [discSq, lineShift, hx]; ring
      have h48 : 24 / 5 ≤ q.2 := by nlinarith
      rw [smoothStep_of_ge (by norm_num) (by linarith), mul_one] at hx
      rcases le_or_gt q.2 8 with h8 | h8
      · exact Or.inl (Or.inr (mem_iUnion.2
          ⟨.out, q.2, ⟨show 63 / 20 ≤ q.2 by linarith, h8⟩, Prod.ext hx.symm rfl⟩))
      · exact Or.inr ⟨hx, Or.inr (by linarith)⟩

/-- The point at which the fragment leaves the inner disc. -/
def exitPoint : ℝ × ℝ :=
  (2, 29 / 10)

theorem exitPoint_mem : exitPoint ∈ framePicture ∧ discSq exitPoint = 841 / 100 := by
  refine ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨.exit, 29 / 10,
    ⟨show (2 : ℝ) ≤ 29 / 10 by norm_num, show (29 / 10 : ℝ) ≤ 33 / 10 by norm_num⟩,
    Prod.ext ?_ rfl⟩)), ?_⟩
  · exact exitPath_of_le (by norm_num)
  · rw [discSq, exitPoint, lineShift_of_ge (by norm_num)]
    norm_num

/-- **One point of the fragment is on the inner circle.** -/
theorem framePicture_sphere {q : ℝ × ℝ} (hq : q ∈ framePicture) (h : discSq q = 841 / 100) :
    q = exitPoint := by
  rcases hq with (hc | hr) | ⟨hx, hy⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
    have := c.discSq_rectSet hc
    cases c <;> simp only [mem_Ioo] at this <;> linarith
  · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hr
    cases r
    case into => linarith [ExitRibbon.discSq_into y]
    case exit =>
      obtain ⟨-, hle, heq⟩ := ExitRibbon.discSq_exit hy
      have hy1 : (2 : ℝ) ≤ y := hy.1
      obtain ⟨e1, e2⟩ := heq (by nlinarith)
      refine Prod.ext e1 ?_
      show y = 29 / 10
      nlinarith
    case fanLeft => linarith [(ExitRibbon.discSq_fanLeft hy).1]
    case out =>
      have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
      rw [ExitRibbon.discSq_out (by linarith)] at h
      nlinarith
    case fanRight => linarith [(ExitRibbon.discSq_fanRight hy).1]
    all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy (by simp)]
  · have := mem_of_discSq_le (show discSq q ≤ 25 by linarith)
    rcases hy with hy | hy <;> linarith [this.2.1, this.2.2]

/-- **Near that point the fragment is a vertical segment.** -/
theorem framePicture_near_exit {q : ℝ × ℝ} (hu : |q.1 - lineShift q.2| ≤ 1 / 25)
    (hv : |q.2 - 29 / 10| ≤ 1 / 25) :
    q ∈ framePicture ↔ q.1 - lineShift q.2 = 0 := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hs : lineShift q.2 = 2 := lineShift_of_ge (by linarith)
  constructor
  · rintro ((hc | hr) | ⟨hx, hy⟩)
    · obtain ⟨c, ⟨hx1, hx2⟩, hy1, hy2⟩ := mem_iUnion.1 hc
      have := chartEps_pos
      have := chartEps_le
      cases c <;> simp only [ExitCoupon.rect] at hx1 hx2 hy1 hy2 <;> linarith
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hr
      have := chartEps_pos
      have := chartEps_le
      cases r <;> simp only [ExitRibbon.drawnSpan, ExitRibbon.modelSpan, ExitRibbon.levels,
          mem_Icc] at hy <;>
        simp only [ExitRibbon.graphPoint, ExitRibbon.modelPlace, ExitRibbon.place] at * <;>
        first
          | (exfalso; linarith [hy.1, hy.2])
          | (exfalso; linarith [(slitBend_of_ge (show -6 ≤ y by linarith))])
          | (rw [exitPath_of_le (by linarith), hs]; norm_num)
    · exfalso
      rcases hy with hy | hy <;> linarith
  · intro h
    refine Or.inl (Or.inr (mem_iUnion.2 ⟨.exit, q.2,
      ⟨show 2 ≤ q.2 by linarith, show q.2 ≤ 33 / 10 by linarith⟩, Prod.ext ?_ rfl⟩))
    show exitPath q.2 = q.1
    rw [exitPath_of_le (by linarith)]
    linarith

/-- Below the insertion the middle axis misses the fragment. -/
theorem framePicture_gap {y : ℝ} (hy : y ∈ Icc (-24 / 5 : ℝ) (-29 / 10)) :
    ((0 : ℝ), y) ∉ framePicture := by
  obtain ⟨hy1, hy2⟩ := hy
  have := chartEps_pos
  have := chartEps_le
  rintro ((hc | hr) | ⟨hx, -⟩)
  · obtain ⟨c, ⟨hx1, hx2⟩, hy3, hy4⟩ := mem_iUnion.1 hc
    cases c <;> simp only [ExitCoupon.rect] at hx1 hx2 hy3 hy4 <;> linarith
  · obtain ⟨r, z, hz, e⟩ := mem_iUnion.1 hr
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    cases r <;> simp only [ExitRibbon.drawnSpan, ExitRibbon.modelSpan, ExitRibbon.levels,
        mem_Icc] at hz <;>
      first
        | linarith [hz.1, hz.2]
        | (simp only [ExitRibbon.modelPlace] at e1; linarith [(isBend_slitBend.mem z).1])
  · norm_num at hx

/-- **Between the inner circle and the disc's circle the fragment is connected.** -/
theorem isPreconnected_framePicture_annulus :
    IsPreconnected (framePicture ∩ {q | discSq q ∈ Icc (841 / 100 : ℝ) (576 / 25)}) := by
  set k : ℝ := √(2304 / 125)
  have hk : k ^ 2 = 2304 / 125 := sq_sqrt (by norm_num)
  have hk1 : 39 / 10 ≤ k := (le_sqrt' (by norm_num)).2 (by norm_num)
  have hk2 : k ≤ 49 / 10 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hgraph : ∀ r : ExitRibbon, ∀ a b : ℝ, IsPreconnected (r.graphPoint '' Icc a b) :=
    fun r a b => isPreconnected_Icc.image _
      (((r.contDiff_modelPlace isBend_slitBend).continuous).prodMk continuous_id).continuousOn
  have hrect : ∀ c : ExitCoupon, IsPreconnected c.rectSet := fun c =>
    isPreconnected_Icc.prod isPreconnected_Icc
  -- the chain of the pieces
  set A := ExitRibbon.exit.graphPoint '' Icc (29 / 10 : ℝ) (33 / 10)
  set B := ExitRibbon.fanLeft.graphPoint '' Icc (63 / 20 : ℝ) (33 / 10)
  set E := ExitRibbon.out.graphPoint '' Icc (63 / 20 : ℝ) (24 / 5)
  set G := ExitRibbon.fanRight.graphPoint '' Icc (63 / 20 : ℝ) k
  suffices h : framePicture ∩ {q | discSq q ∈ Icc (841 / 100 : ℝ) (576 / 25)} =
      A ∪ ExitCoupon.leftEdge.rectSet ∪ B ∪ ExitCoupon.fan.rectSet ∪ E ∪ G by
    rw [h]
    have h3 : (3 : ℝ) ≤ 33 / 10 := by norm_num
    refine IsPreconnected.union (11 / 4, 63 / 20) ?_ ?_ (IsPreconnected.union (2, 63 / 20) ?_ ?_
      (IsPreconnected.union (5 / 4, 63 / 20) ?_ ?_ (IsPreconnected.union (5 / 4, 33 / 10) ?_ ?_
        (IsPreconnected.union (1, 33 / 10) ?_ ?_ (hgraph _ _ _) (hrect _)) (hgraph _ _ _))
      (hrect _)) (hgraph _ _ _)) (hgraph _ _ _)
    · refine Or.inl (Or.inr ?_)
      norm_num [ExitCoupon.rectSet, ExitCoupon.rect]
    · exact ⟨_, ⟨le_rfl, by linarith⟩, Prod.ext (fanPath_of_le (by norm_num)) rfl⟩
    · refine Or.inr ?_
      norm_num [ExitCoupon.rectSet, ExitCoupon.rect]
    · exact ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
    · norm_num [ExitCoupon.rectSet, ExitCoupon.rect]
    · refine Or.inr ?_
      norm_num [ExitCoupon.rectSet, ExitCoupon.rect]
    · exact ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩
    · exact ⟨_, ⟨by linarith, le_rfl⟩, Prod.ext (exitPath_of_ge h3) rfl⟩
    · norm_num [ExitCoupon.rectSet, ExitCoupon.rect]
  have mem_graph : ∀ (r : ExitRibbon) {y : ℝ}, y ∈ Icc r.drawnSpan.1 r.drawnSpan.2 →
      r.graphPoint y ∈ framePicture := fun r y hy =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨r, y, hy, rfl⟩))
  ext q
  constructor
  · rintro ⟨(hc | hr) | ⟨hx, hy⟩, h1, h2⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
      have := c.discSq_rectSet hc
      cases c <;> simp only [mem_Ioo] at this <;> first
        | linarith
        | exact Or.inl (Or.inl (Or.inr hc))
        | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
    · obtain ⟨r, y, hy, rfl⟩ := mem_iUnion.1 hr
      cases r
      case into => linarith [ExitRibbon.discSq_into y]
      case exit =>
        refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, ⟨?_, hy.2⟩, rfl⟩))))
        by_contra h'
        obtain ⟨-, e⟩ := (ExitRibbon.discSq_exit hy).2.2 (by linarith)
        nlinarith [show (2 : ℝ) ≤ y from hy.1]
      case fanLeft => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))
      case out =>
        have hy1 : (63 / 20 : ℝ) ≤ y := hy.1
        rw [ExitRibbon.discSq_out (by linarith)] at h2
        exact Or.inl (Or.inr ⟨y, ⟨hy1, by nlinarith⟩, rfl⟩)
      case fanRight =>
        refine Or.inr ⟨y, ⟨hy.1, ?_⟩, rfl⟩
        by_contra hk'
        have e := (ExitRibbon.discSq_fanRight hy).2.2 (by linarith)
        nlinarith
      all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy (by simp)]
    · have := mem_of_discSq_le (show discSq q ≤ 25 by linarith)
      rcases hy with hy | hy <;> linarith [this.2.1, this.2.2]
  · rintro (((((⟨y, hy, rfl⟩ | h) | ⟨y, hy, rfl⟩) | h) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · have hy' : y ∈ Icc (2 : ℝ) (33 / 10) := ⟨by linarith [hy.1], hy.2⟩
      obtain ⟨e1, e2, -⟩ := ExitRibbon.discSq_exit hy'
      exact ⟨mem_graph _ hy', by nlinarith [hy.1], by linarith⟩
    · have := ExitCoupon.leftEdge.discSq_rectSet h
      exact ⟨Or.inl (Or.inl (mem_iUnion.2 ⟨_, h⟩)), this.1.le, by linarith [this.2]⟩
    · have := ExitRibbon.discSq_fanLeft hy
      exact ⟨mem_graph _ hy, this.1.le, by linarith [this.2]⟩
    · have := ExitCoupon.fan.discSq_rectSet h
      exact ⟨Or.inl (Or.inl (mem_iUnion.2 ⟨_, h⟩)), this.1.le, by linarith [this.2]⟩
    · refine ⟨mem_graph _ ⟨hy.1, show y ≤ 8 by linarith [hy.2]⟩, ?_, ?_⟩ <;>
        rw [ExitRibbon.discSq_out (by linarith [hy.1])] <;> nlinarith [hy.1, hy.2]
    · have hy' : y ∈ Icc (63 / 20 : ℝ) (49 / 10) := ⟨hy.1, hy.2.trans hk2⟩
      obtain ⟨e1, e2, e3⟩ := ExitRibbon.discSq_fanRight hy'
      refine ⟨mem_graph _ hy', e1.le, ?_⟩
      rcases le_total y (39 / 10) with h | h
      · linarith [e2 h]
      · rw [e3 h]
        nlinarith [pow_le_pow_left₀ (show 0 ≤ y by linarith) hy.2 2]

/-- **Outwards only.**  Beyond radius `9 / 2` a ribbon which is drawn in the disc moves away from
the insertion. -/
theorem ExitRibbon.discSq_graphPoint_le {r : ExitRibbon} (hr : r ≠ .into) {y y' ρ : ℝ}
    (hy : y ∈ Icc r.drawnSpan.1 r.drawnSpan.2) (hy' : y' ∈ Icc r.drawnSpan.1 r.drawnSpan.2)
    (hle : y' ≤ y) (hρ : 81 / 4 ≤ ρ) (h : discSq (r.graphPoint y) ≤ ρ) :
    discSq (r.graphPoint y') ≤ ρ := by
  cases r
  case into => exact absurd rfl hr
  case exit => linarith [(ExitRibbon.discSq_exit hy').1]
  case fanLeft => linarith [(ExitRibbon.discSq_fanLeft hy').2]
  case out =>
    have h1 : (63 / 20 : ℝ) ≤ y' := hy'.1
    rw [ExitRibbon.discSq_out (by linarith)] at h ⊢
    nlinarith
  case fanRight =>
    obtain ⟨-, e2, e3⟩ := ExitRibbon.discSq_fanRight hy'
    rcases le_total y' (39 / 10) with h' | h'
    · linarith [e2 h']
    · rw [e3 h']
      rw [(ExitRibbon.discSq_fanRight hy).2.2 (h'.trans hle)] at h
      nlinarith
  all_goals linarith [ExitRibbon.discSq_graphPoint_inner _ hy' (by simp)]

end DefectTQFT.FRS

end
