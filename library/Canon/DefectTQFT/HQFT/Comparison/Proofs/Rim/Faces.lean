/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RowLabels

/-!
# The corners of the triangles on the boxes of a coupon

The two copies of the rectangle of a coupon are cut into four triangles for every slot: left of
its slit, above it, below it and right of it.  Their corners are the bottom and the top of the
rectangle and the two ends of the slit, which go to the middles of the front and of the back of the
box of the coupon and to the middles of the two sides of the square of an arc.

## Main definitions

* `FieldTheoryResults.CutExterior.cellTriangle`: the triangles of a slot.
* `FieldTheoryResults.CutExterior.RimVertex`, `rimVertex`: the corners and their places.

## Main results

* `FieldTheoryResults.CutExterior.coe_cellTriangle_vertex`: the corners in the turned stage.
* `FieldTheoryResults.CutExterior.rimPoint_edge`: a long side of a rectangle on the box of its coupon.
* `FieldTheoryResults.CutExterior.rimSheet_stdFace_vertex`: the corners on the boxes.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position mid peak slitDir)
open FieldTheoryResults.PinchCollar (Segment)

noncomputable section

namespace FieldTheoryResults.CutExterior

/-! ### The triangles of a slot -/

/-- The index of the triangle of a slot left of, above, below or right of its slit. -/
def cellIndex {r : ℕ} (k : Fin r) : Fin 4 → Index r :=
  ![.inr (.inl (k.castSucc, true)), .inl (k, true), .inl (k, false),
    .inr (.inl (k.succ, false))]

theorem number_cellIndex_mem {r : ℕ} (k : Fin r) (m : Fin 4) :
    number r (cellIndex k m) ∈ segmentTriangles r 0 r := by
  have hk : 0 ≤ (k : ℕ) ∧ (k : ℕ) < 0 + r := ⟨Nat.zero_le _, by omega⟩
  fin_cases m
  · exact gap_mem_segmentTriangles.2 ⟨k, hk, rfl⟩
  · exact slot_mem_segmentTriangles.2 hk
  · exact slot_mem_segmentTriangles.2 hk
  · exact gap_mem_segmentTriangles.2 ⟨k, hk, rfl⟩

/-- The triangle of a slot left of, above, below or right of its slit. -/
def cellTriangle {r : ℕ} (k : Fin r) (m : Fin 4) : segmentTriangles r 0 r :=
  ⟨number r (cellIndex k m), number_cellIndex_mem k m⟩

/-- Every triangle of the standard segment is one of a slot. -/
theorem exists_cellTriangle_eq {r : ℕ} (i : segmentTriangles r 0 r) :
    ∃ k m, cellTriangle (r := r) k m = i := by
  obtain ⟨x, hx⟩ := (number r).surjective (i : Fin (4 * (r + 1)))
  have hi : number r x ∈ segmentTriangles r 0 r := hx ▸ i.2
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · cases b
    · exact ⟨k, 2, Subtype.ext hx⟩
    · exact ⟨k, 1, Subtype.ext hx⟩
  · obtain ⟨k, -, rfl⟩ := gap_mem_segmentTriangles.1 hi
    cases b
    · exact ⟨k, 3, Subtype.ext hx⟩
    · exact ⟨k, 0, Subtype.ext hx⟩
  · exact absurd hi corner_notMem_segmentTriangles

/-- The bottom, the two ends of the slit of a slot and the top. -/
def slotVertex {r : ℕ} (k : Fin r) : Fin 4 → Vertex r :=
  ![.bottom, .leftEnd k, .rightEnd k, .top]

/-- The corners of the triangles of a slot, in increasing order. -/
def cellCorner : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 3], ![1, 2, 3], ![0, 1, 2], ![0, 2, 3]]

theorem turned_gap_vertex {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : Fin (n + 1)) (b : Bool)
    (l : Fin 3) :
    ((turnedLayering w).tri 0 ((gapFlip g).pair b) (stdSimplex.vertex l) : ℂ) =
      rowPoint (gapCorners g ((lowerFace turnOrder b).succAbove l)) := by
  classical
  set m := (lowerFace turnOrder b).succAbove l
  have key : ∀ m : Fin 4, ∃ c l', (upperFace turnOrder c).succAbove l' = m := by decide
  obtain ⟨c, l', hc⟩ := key m
  rw [(turnedLayering_gap w g b).1, stdSimplex.map_vertex]
  have e := (gapQuad_spec w g).2.2.1 c (stdSimplex.vertex l')
  rw [stdSimplex.map_vertex, hc] at e
  rw [← e]
  have hrow : rowCorners n ((gapFlip g).pair c) l' = gapCorners g m := by
    rw [← hc]
    show (rowTable n ((gapFlip g).pair c)).1 l' = _
    rw [rowTable_gapFlip]
    rfl
  obtain ⟨x, hx⟩ := (number n).surjective ((gapFlip g).pair c)
  rw [← hx] at hrow ⊢
  rw [coe_tri_zero_vertex, ← hrow]
  simp [rowCorners, rowTable_number]

/-- **The corners of the triangles of a slot in the turned stage.** -/
theorem coe_cellTriangle_vertex {r : ℕ} (k : Fin r) (m : Fin 4) (l : Fin 3) :
    ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0 (cellTriangle k m : Fin (4 * (r + 1)))
        (stdSimplex.vertex l) : ℂ) = rowPoint (slotVertex k (cellCorner m l)) := by
  classical
  have hL : gapRight k.castSucc = Vertex.leftEnd k := by simp [gapRight]
  have hR : gapLeft k.succ = Vertex.rightEnd k := by simp [gapLeft]
  have slot : ∀ b, ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
      (number r (.inl (k, b))) (stdSimplex.vertex l) : ℂ) =
      rowPoint (rowCorners r (number r (.inl (k, b))) l) := fun b => by
    rw [(turnedLayering_of_notGap _ fun g c e => by
      have := (number r).injective e
      cases c <;> simp at this).1]
    refine (coe_tri_zero_vertex (w := []) (.inl (k, b)) l).trans ?_
    simp [rowCorners, rowTable_number]
  fin_cases m
  · refine (turned_gap_vertex [] k.castSucc false l).trans ?_
    fin_cases l <;>
      simp [gapCorners, slotVertex, cellCorner, lowerFace, turnOrder, Fin.succAbove, hL]
  · refine (slot true).trans (congrArg rowPoint ?_)
    rw [(rowCorners_slot k).2]
    fin_cases l <;> rfl
  · refine (slot false).trans (congrArg rowPoint ?_)
    rw [(rowCorners_slot k).1]
    fin_cases l <;> rfl
  · refine (turned_gap_vertex [] k.succ true l).trans ?_
    fin_cases l <;>
      simp [gapCorners, slotVertex, cellCorner, lowerFace, turnOrder, Fin.succAbove, hR]

/-! ### The corners on the rectangle -/

/-- The places of the corners on the rectangle of a coupon with `r` inputs. -/
def cornerPlace (r : ℕ) (k : Fin r) : Fin 4 → ℂ :=
  ![⟨((r : ℝ) - 1) / 2, -(1 / 8)⟩, (k : ℕ) + endOffset false, (k : ℕ) + endOffset true,
    ⟨((r : ℝ) - 1) / 2, 1 / 8⟩]

/-- The moved bottom and top of the standard segment. -/
theorem straighten_radialPush_pole {r : ℕ} (hr : 0 < r) {y : ℝ} (hy : |y| = peak r)
    (hv : (wholeSegment hr).gauge ⟨0, y⟩ ≤ 1) :
    Model.straighten r (((wholeSegment hr).centre : ℂ) + PinchCollar.radialPush
      (wholeSegment hr).core (wholeSegment hr).rect (wholeSegment hr).gauge 1 ⟨0, y⟩) =
      ⟨((r : ℝ) - 1) / 2, y / |y| / 8⟩ := by
  set s := wholeSegment hr
  set v : ℂ := ⟨0, y⟩ with hvdef
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hp : 0 < peak r := zero_lt_one.trans (Model.one_lt_peak r)
  have hmid : (s.centre : ℂ) - mid r = 0 := by
    rw [sub_eq_zero, Complex.ofReal_inj, wholeSegment_centre, mid]
  -- the pole is on the edge of the unit
  have hge : 1 ≤ s.gauge v := by
    obtain ⟨i, hi⟩ := Model.exists_rimForm_eq r v
    refine le_trans ?_ (le_max_of_le_right
      (Finset.le_sup' (fun i => s.boxForm i v) (Finset.mem_univ i)))
    have hz : Model.rimForm r i (0 : ℂ) = 0 := by fin_cases i <;> simp [Model.rimForm]
    rw [Segment.boxForm, hmid, hz, sub_zero, div_one, hi]
    simp [Model.hexSize, hvdef, hy, hp.ne']
  have hg : s.gauge v = 1 := le_antisymm hv hge
  obtain ⟨-, hone⟩ := PinchCollar.size_radialPush_one s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) h₀ h₁ hg.le
  have hfac := (PinchCollar.radialFactor_mem s.isSize_rect s.isSize_gauge
    (fun _ => s.gauge_lt_rect) h₀ h₁ v (s := 1) ⟨zero_le_one, le_rfl⟩).1
  set t := (1 - (1 : ℝ)) + 1 * PinchCollar.radialScale s.core s.rect s.gauge v with ht
  have hpush : PinchCollar.radialPush s.core s.rect s.gauge 1 v = t • v := rfl
  have hy0 : 0 < |y| := hy ▸ hp
  have hrect : s.rect v = |y| * 8 := by
    simp only [Segment.rect, hvdef, abs_zero, zero_div]
    rw [max_eq_right (by positivity)]
    ring
  have e := hone.2 hg
  rw [hpush, s.isSize_rect.smul t hfac.le, hrect] at e
  have htval : t = 1 / (|y| * 8) := by
    field_simp
    linarith
  rw [hpush, Model.straighten_of_rect]
  · apply Complex.ext
    · simp [wholeSegment_centre hr, s, hvdef]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, smul_eq_mul, hvdef, htval]
      ring
  · have hb : |(t • v).im| = 1 / 8 := by
      rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hfac, htval]
      show 1 / (|y| * 8) * |y| = 1 / 8
      field_simp
    refine s.rectSize_le ?_ (by rw [hb]; norm_num)
    simp [hvdef]
    positivity

/-- **The corners of the moved triangles.** -/
theorem coe_stdFace_vertex {r : ℕ} (hr : 0 < r) (k : Fin r) (m : Fin 4) (l : Fin 3) :
    (stdFace hr (cellTriangle k m) (stdSimplex.vertex l) : ℂ) =
      cornerPlace r k (cellCorner m l) := by
  classical
  set s := wholeSegment hr
  set p : page r := (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
    (cellTriangle k m : Fin (4 * (r + 1))) (stdSimplex.vertex l)
  have hp : (p : ℂ) = rowPoint (slotVertex k (cellCorner m l)) := coe_cellTriangle_vertex k m l
  have hg : s.gauge (s.coord p) ≤ 1 :=
    (s.gauge_le_one_iff_exists [] p).2 ⟨_, (cellTriangle k m).2, _, rfl⟩
  have hcoord : s.coord p =
      position (slotCentres r) (slotVertex k (cellCorner m l)) - s.centre := by
    rw [Segment.coord, hp, rowPoint, Model.flatten_straighten]
  show Model.straighten r ((s.centre : ℂ) +
    PinchCollar.radialPush s.core s.rect s.gauge 1 (s.coord p)) = _
  rw [hcoord] at hg ⊢
  have pole : ∀ {y : ℝ}, |y| = peak r → ∀ {q : Fin 4}, cellCorner m l = q →
      position (slotCentres r) (slotVertex k q) - s.centre = ⟨0, y⟩ →
      cornerPlace r k q = ⟨((r : ℝ) - 1) / 2, y / |y| / 8⟩ →
      Model.straighten r ((s.centre : ℂ) + PinchCollar.radialPush s.core s.rect s.gauge 1
        (position (slotCentres r) (slotVertex k (cellCorner m l)) - s.centre)) =
        cornerPlace r k (cellCorner m l) := by
    rintro y hy q rfl hv hq
    rw [hv] at hg ⊢
    rw [hq]
    exact straighten_radialPush_pole hr hy hg
  have slot : ∀ {b : Bool} {q : Fin 4}, cellCorner m l = q →
      slotVertex k q = (bif b then .rightEnd k else .leftEnd k) →
      cornerPlace r k q = (k : ℕ) + endOffset b →
      Model.straighten r ((s.centre : ℂ) + PinchCollar.radialPush s.core s.rect s.gauge 1
        (position (slotCentres r) (slotVertex k (cellCorner m l)) - s.centre)) =
        cornerPlace r k (cellCorner m l) := by
    rintro b q rfl hv hq
    rw [hq, hv, position_end]
    have hn : ‖((k : ℕ) : ℂ) + endOffset b - (k : ℕ)‖ ≤ 1 / 10 := by
      rw [add_sub_cancel_left, norm_endOffset]
      norm_num
    have hk : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size :=
      ⟨Nat.zero_le _, by simp [s, wholeSegment]⟩
    rw [PinchCollar.radialPush_of_le s.core_mem.1 (s.rect_le_core hk.1 hk.2 hn), add_sub_cancel]
    exact Model.straighten_of_near isCentres_slotCentres (k := k) hn
  have hc : s.centre = mid r := by simp [s, wholeSegment_centre, mid]
  have hpk : 0 < peak r := zero_lt_one.trans (Model.one_lt_peak r)
  rcases (show cellCorner m l = 0 ∨ cellCorner m l = 1 ∨ cellCorner m l = 2 ∨
      cellCorner m l = 3 by omega) with h | h | h | h
  · refine pole (y := -peak r) (by rw [abs_neg, abs_of_pos hpk]) h ?_ ?_
    · apply Complex.ext <;> simp [slotVertex, position, hc]
    · apply Complex.ext
      · simp [cornerPlace]
      · simp [cornerPlace, abs_of_pos hpk]
        field_simp
  · exact slot (b := false) h rfl rfl
  · exact slot (b := true) h rfl rfl
  · refine pole (y := peak r) (abs_of_pos hpk) h ?_ ?_
    · apply Complex.ext <;> simp [slotVertex, position, hc]
    · apply Complex.ext
      · simp [cornerPlace]
      · simp [cornerPlace, abs_of_pos hpk]
        field_simp

/-! ### The corners on the boxes -/

/-- A point of a long side at the time of the coupon is fixed by the push. -/
theorem localPush_edge {r : ℕ} {x y : ℝ} (h₁ : -3 / 8 ≤ x) (h₂ : x ≤ (r : ℝ) - 5 / 8)
    (hy : |y| = 1 / 8) : localPush r ((⟨x, y⟩ : ℂ), 0) = ((⟨x, y⟩ : ℂ), 0) := by
  set z : ℂ × ℝ := (⟨x, y⟩, 0) with hz
  have ht : timeDist z.2 = 0 := by simp [hz, timeDist]
  have hK : spreadKnot r z.1.re z.2 = 1 / 4 := by
    rw [spreadKnot, chamfer_of_le (by rw [ht]; norm_num), ht, fade_of_le (by rw [ht]; norm_num),
      cover_eq_one h₁ h₂]
    norm_num
  have him : |(spreadMove r z).1.im| = 1 / 4 := by
    rw [(spreadMove_zero ht).2, hK, show z.1.im = y from rfl, abs_oddBend (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), hy]
    norm_num [bend]
  have hfar : ∀ j : Fin r, 6 / 25 ≤ ‖(spreadMove r z).1 - (j : ℕ)‖ := fun j => by
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [sub_im, natCast_im, sub_zero, him]
    norm_num
  rw [localPush, squareRow_eq_self hfar, lowerMove_spreadMove ht]

/-- A point of a long side is in a face of the box of its coupon. -/
theorem rimPoint_edge {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)
    (b : Bool) {x y : ℝ} (h₁ : -3 / 8 ≤ x) (h₂ : x ≤ (Γ.size c : ℝ) - 5 / 8) (hy : |y| = 1 / 8) :
    rimPoint Γ c b ⟨x, y⟩ =
      Γ.coupon c ((x + 3 / 8) / ((Γ.size c : ℝ) - 1 / 4), 1 / 2, -8 * y) := by
  rw [rimPoint_of_far Γ c b fun j => ?_, farPush]
  · have hR : couponRamp (Γ.size c) ⟨x, y⟩ = 0 := by
      refine max_eq_left ((min_le_right _ _).trans ?_)
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((min_le_right _ _).trans ?_)
      rcases (abs_eq (by norm_num)).1 hy with e | e <;> simp [e]
    rw [hR, zero_div, mul_zero, localPush_edge h₁ h₂ hy]
    simp [couponBox]
  · refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
    simp only [sub_im, natCast_im, sub_zero, hy]
    norm_num

theorem squared_endOffset (b : Bool) :
    squared (endOffset b) = ⟨cond b (1 / 8) (-(1 / 8)), cond b (25 / 9999) (-(25 / 9999))⟩ := by
  apply Complex.ext <;> cases b <;>
    simp [squared, endOffset, slitDir, abs_of_pos, max_def] <;> norm_num

/-- A corner: the bottom (`false`) or the top of a coupon, or an end of the slit of an arc. -/
abbrev RimVertex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Type :=
  (Fin Γ.coupons × Bool) ⊕ (Γ.Arc × Bool)

/-- The place in its box of a corner at a coupon. -/
def poleBox (b : Bool) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, cond b (-1) 1)

/-- The place in its box of a corner at an arc. -/
def endBox (b : Bool) : ℝ × ℝ × ℝ :=
  (cond b 1 0, 1 / 2, cond b (-(200 / 9999)) (200 / 9999))

/-- The place of a corner. -/
def rimVertex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : RimVertex Γ → W.W :=
  Sum.elim (fun p => Γ.coupon p.1 (poleBox p.2)) fun p => Γ.arc p.1 (endBox p.2)

/-- The corners of the triangle `m` of the slot `k` on the copy `b` of a coupon. -/
def cellVertex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)
    (k : Fin (Γ.size c)) (m : Fin 4) (l : Fin 3) : RimVertex Γ :=
  ![.inl (c, false), .inr (sideArc Γ c b k, false), .inr (sideArc Γ c b k, true), .inl (c, true)]
    (cellCorner m l)

/-- **The corners on the boxes.** -/
theorem rimSheet_stdFace_vertex {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (c : Fin Γ.coupons) (b : Bool) (k : Fin (Γ.size c)) (m : Fin 4) (l : Fin 3) :
    rimSheet Γ c b (stdFace (Γ.size_pos c) (cellTriangle k m) (stdSimplex.vertex l)) =
      rimVertex Γ (cellVertex Γ c b k m l) := by
  show rimPoint Γ c b _ = _
  rw [coe_stdFace_vertex]
  have hr : (1 : ℝ) ≤ Γ.size c := Nat.one_le_cast.2 (Γ.size_pos c)
  have pole : ∀ {y : ℝ}, |y| = 1 / 8 → ∀ {d : Bool}, -8 * y = cond d (-1) 1 →
      rimPoint Γ c b ⟨((Γ.size c : ℝ) - 1) / 2, y⟩ = Γ.coupon c (poleBox d) := by
    intro y hy d hd
    rw [rimPoint_edge Γ c b (by linarith) (by linarith) hy, hd]
    refine congrArg _ (Prod.ext ?_ rfl)
    simp only [poleBox]
    rw [div_eq_iff (by linarith)]
    ring
  have slot : ∀ d : Bool, rimPoint Γ c b ((k : ℕ) + endOffset d) =
      Γ.arc (sideArc Γ c b k) (endBox d) := fun d => by
    have hn : ‖((k : ℕ) : ℂ) + endOffset d - (k : ℕ)‖ = 1 / 20 := by
      rw [add_sub_cancel_left, norm_endOffset]
    rw [rimPoint_of_tube Γ c b (j := k) (by rw [hn]; norm_num [stripWidth]), tubeBox, hn,
      add_sub_cancel_left, squared_endOffset]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      cases d <;> norm_num [endBox]
  unfold cellVertex
  rcases (show cellCorner m l = 0 ∨ cellCorner m l = 1 ∨ cellCorner m l = 2 ∨
      cellCorner m l = 3 by omega) with h | h | h | h <;> rw [h]
  · exact pole (y := -(1 / 8)) (by norm_num) (d := false) (by norm_num)
  · exact slot false
  · exact slot true
  · exact pole (y := 1 / 8) (by norm_num) (d := true) (by norm_num)

end FieldTheoryResults.CutExterior

end
