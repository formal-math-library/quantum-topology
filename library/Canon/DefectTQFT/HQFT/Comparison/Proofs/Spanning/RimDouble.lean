/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern

/-!
# The double of the standard segment on the boxes of a coupon

The upper sheet of the double of the standard segment goes onto the copy of the rectangle of a
coupon towards the inputs, the lower one onto the copy towards the outputs.  Off the slits this
is injective, and for a graph with one coupon it is onto the frontier of the thickened graph.

## Main definitions

* `FieldTheoryResults.CutExterior.rimDouble`: the map of the double.
* `FieldTheoryResults.CutExterior.cellPlace`: the cell of the double at a triangle of a slot.

## Main results

* `FieldTheoryResults.CutExterior.rimDouble_doubleTri`: the triangles go onto the rim.
* `FieldTheoryResults.CutExterior.rimDouble_eq_cases`, `surjective_rimDouble`: its fibres and its image.
-/

open Set FieldTheoryResults.SurgeryHQFT HQFTExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)

noncomputable section

namespace FieldTheoryResults.CutExterior

/-! ### The rectangle as the closed segment -/

variable {r : ℕ} (hr : 0 < r)

/-- The cell of the double of the standard segment left of, above, below or right of a slit. -/
def cellPlace (k : Fin r) (m : Fin 4) : (wholeSegment hr).Cell :=
  (k, cellKind m)

/-- The moved points of the closed segment are in the rectangle less the holes. -/
theorem movedPoint_mem_couponPage
    (x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :
    ((wholeSegment hr).movedPoint (x, ⟨1, zero_le_one, le_rfl⟩) : ℂ) ∈ couponPage r := by
  obtain ⟨i, hi, q, hq⟩ := ((wholeSegment hr).gauge_le_one_iff_exists [] x.1).1 x.2
  obtain rfl : x = ⟨_, ((wholeSegment hr).gauge_le_one_iff_exists [] _).2 ⟨i, hi, q, rfl⟩⟩ :=
    Subtype.ext hq.symm
  exact coe_stdMoved_mem hr ⟨i, hi⟩ q

/-- The closed segment moved onto the rectangle less the holes. -/
def segmentPlace :
    C({x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}, couponPage r) where
  toFun x := ⟨(wholeSegment hr).movedPoint (x, ⟨1, zero_le_one, le_rfl⟩),
    movedPoint_mem_couponPage hr x⟩
  continuous_toFun :=
    (continuous_subtype_val.comp ((wholeSegment hr).continuous_movedPoint.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _

/-- A point of a triangle of the standard segment as a point of the closed segment. -/
def stdClosed (i : segmentTriangles r 0 r) (q : stdSimplex ℝ (Fin 3)) :
    {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1} :=
  ⟨stdTri i q, ((wholeSegment hr).gauge_le_one_iff_exists [] _).2 ⟨i, i.2, q, rfl⟩⟩

/-- Its moved point is that of the triangle. -/
theorem segmentPlace_stdClosed (i : segmentTriangles r 0 r) (q : stdSimplex ℝ (Fin 3)) :
    segmentPlace hr (stdClosed hr i q) = stdFace hr i q :=
  rfl

/-- Every point of the closed segment is one of a triangle. -/
theorem exists_stdClosed_eq
    (x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :
    ∃ i q, stdClosed hr i q = x := by
  obtain ⟨i, hi, q, hq⟩ := ((wholeSegment hr).gauge_le_one_iff_exists [] x.1).1 x.2
  exact ⟨⟨i, hi⟩, q, Subtype.ext hq⟩

/-- The moved points meet only as on the page. -/
theorem segmentPlace_injective
    {x x' : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}}
    (h : (segmentPlace hr x : ℂ) = segmentPlace hr x') : x = x' := by
  obtain ⟨i, q, rfl⟩ := exists_stdClosed_eq hr x
  obtain ⟨i', q', rfl⟩ := exists_stdClosed_eq hr x'
  exact Subtype.ext (stdMoved_injective hr h)

/-- The edge of the segment is the edge of the rectangle. -/
theorem couponRamp_segmentPlace_eq_zero_iff
    (x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :
    couponRamp r (segmentPlace hr x : ℂ) = 0 ↔
      (wholeSegment hr).gauge ((wholeSegment hr).coord x.1) = 1 := by
  obtain ⟨i, q, rfl⟩ := exists_stdClosed_eq hr x
  exact couponRamp_stdMoved_eq_zero_iff hr i q

/-- A point of a sheet over the circle about a slot does not move. -/
theorem moved_sheet_eq_zero {e : Bool}
    {x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}} {j : Fin r}
    (h : ‖(segmentPlace hr x : ℂ) - (j : ℕ)‖ = 1 / 20) :
    ((wholeSegment hr).doublePattern []).moved ((wholeSegment hr).sheet e x) = 0 := by
  obtain ⟨κ, u, hu⟩ := exists_slitOffset_eq h
  set q := stdSimplex.map (slitCorner κ).succAbove u with hq
  obtain rfl : stdClosed hr ⟨number r ((wholeSegment hr).index (j, .inl κ)),
      (wholeSegment hr).index_mem (j, .inl κ)⟩ q = x := by
    refine segmentPlace_injective hr ?_
    rw [segmentPlace_stdClosed, coe_stdFace_slit hr j κ _
      (by simp [Segment.index, Segment.slot, wholeSegment]) u, hu, add_sub_cancel]
  have h0 : q (slitCorner κ) = 0 := stdSimplex.map_succAbove_apply_self (slitCorner κ) u
  refine ((wholeSegment hr).moved_doubleTri [] ((j, .inl κ), e) q).trans ?_
  cases κ <;> simp [Segment.cellCorner, slitCorner] at h0 ⊢ <;> exact h0

/-! ### The map of the double -/

/-- The point of the closed segment under a point of the double. -/
def segmentBase : C((wholeSegment hr).DoublePoint,
    {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :=
  ⟨fun z => ⟨z.1.1, z.2.1⟩, (continuous_subtype_val.fst).subtype_mk _⟩

/-- Maps of two copies of the rectangle less the holes that agree on its edge, as a map of the
double: the upper sheet by the map `false`. -/
def doubleMap {Y : Type*} [TopologicalSpace Y] (f : Bool → C(couponPage r, Y))
    (h : ∀ z : couponPage r, couponRamp r z = 0 → f false z = f true z) :
    C((wholeSegment hr).DoublePoint, Y) where
  toFun z := if 0 ≤ z.1.2 then f false (segmentPlace hr (segmentBase hr z))
    else f true (segmentPlace hr (segmentBase hr z))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_const continuous_subtype_val.snd fun z hz => ?_
    · exact (f false).continuous.comp
        ((segmentPlace hr).continuous.comp (segmentBase hr).continuous)
    · exact (f true).continuous.comp
        ((segmentPlace hr).continuous.comp (segmentBase hr).continuous)
    · refine h _ ((couponRamp_segmentPlace_eq_zero_iff hr _).2 ?_)
      have ht := z.2.2
      rw [← hz, abs_zero] at ht
      exact (sub_eq_zero.1 ht.symm).symm

/-- On a sheet it is the map at the moved point. -/
theorem doubleMap_sheet {Y : Type*} [TopologicalSpace Y] (f : Bool → C(couponPage r, Y))
    (h : ∀ z : couponPage r, couponRamp r z = 0 → f false z = f true z) (e : Bool)
    (x : {x : page r // (wholeSegment hr).gauge ((wholeSegment hr).coord x) ≤ 1}) :
    doubleMap hr f h ((wholeSegment hr).sheet e x) = f (!e) (segmentPlace hr x) := by
  show (if 0 ≤ (bif e then (1 : ℝ) else -1) * _ then f false _ else f true _) = _
  cases e
  · split_ifs with h'
    · refine h _ ((couponRamp_segmentPlace_eq_zero_iff hr _).2 ?_)
      have := x.2
      simp only [cond_false] at h'
      show (wholeSegment hr).gauge ((wholeSegment hr).coord x.1) = 1
      linarith
    · rfl
  · rw [if_pos (by simp only [cond_true, one_mul]; exact sub_nonneg.2 x.2)]
    rfl

/-- Every point of the double is on a sheet. -/
theorem exists_eq_sheet (z : (wholeSegment hr).DoublePoint) :
    ∃ e x, (wholeSegment hr).sheet e x = z := by
  obtain ⟨⟨y, t⟩, hy, ht⟩ := z
  refine ⟨decide (0 ≤ t), ⟨y, hy⟩, Subtype.ext (Prod.ext rfl ?_)⟩
  show (bif decide (0 ≤ t) then (1 : ℝ) else -1) * (1 - _) = t
  rw [← ht]
  rcases le_or_gt 0 t with h | h
  · simp [h, abs_of_nonneg h]
  · simp [not_le.2 h, abs_of_neg h]

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)

/-- The double of the standard segment on the copies of the rectangle of a coupon: the upper
sheet towards the inputs. -/
def rimDouble : C((wholeSegment (Γ.size_pos c)).DoublePoint, frontier (graphBody Γ)) :=
  doubleMap _ (fun b => ⟨fun z => ⟨rimSheet Γ c b z, rimPoint_mem_frontier Γ c b z.2⟩,
    (rimSheet Γ c b).continuous.subtype_mk _⟩)
      fun _ h => Subtype.ext (rimPoint_eq_of_ramp Γ c _ _ h)

/-- On a sheet it is the copy of the rectangle at the moved point. -/
theorem rimDouble_sheet (e : Bool) (x : {x : page (Γ.size c) //
      (wholeSegment (Γ.size_pos c)).gauge ((wholeSegment (Γ.size_pos c)).coord x) ≤ 1}) :
    (rimDouble Γ c ((wholeSegment (Γ.size_pos c)).sheet e x) : W.W) =
      rimPoint Γ c (!e) (segmentPlace (Γ.size_pos c) x) :=
  congrArg Subtype.val (doubleMap_sheet _ _ _ e x)

/-- **The triangles of the double go onto the rim.** -/
theorem rimDouble_doubleTri (k : Fin (Γ.size c)) (m : Fin 4) (e : Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    (rimDouble Γ c ((wholeSegment (Γ.size_pos c)).doubleTri []
        (cellPlace (Γ.size_pos c) k m, e) q) : W.W) =
      rimSheet Γ c (!e) (stdFace (Γ.size_pos c) (cellTriangle k m) q) := by
  refine (rimDouble_sheet Γ c e
    (stdClosed _ (cellStd _ (cellPlace (Γ.size_pos c) k m)) q)).trans ?_
  rw [segmentPlace_stdClosed, cellPlace, cellStd_cellKind]
  rfl

/-- **Off the slits the double is embedded.** -/
theorem rimDouble_eq_cases {z z' : (wholeSegment (Γ.size_pos c)).DoublePoint}
    (h : rimDouble Γ c z = rimDouble Γ c z') : z = z' ∨
      (((wholeSegment (Γ.size_pos c)).doublePattern []).moved z = 0 ∧
        ((wholeSegment (Γ.size_pos c)).doublePattern []).moved z' = 0) := by
  obtain ⟨e, x, rfl⟩ := exists_eq_sheet _ z
  obtain ⟨e', x', rfl⟩ := exists_eq_sheet _ z'
  have h' := congrArg Subtype.val h
  rw [rimDouble_sheet, rimDouble_sheet] at h'
  rcases rimPoint_eq_cases Γ (segmentPlace _ x).2 (segmentPlace _ x').2 h' with
    ⟨-, hz, hb⟩ | ⟨j, j', hn, ho, -⟩
  · obtain rfl := segmentPlace_injective _ hz
    exact Or.inl ((Segment.sheet_eq_iff _).2 ⟨rfl, hb.imp Bool.not_inj_iff.1
      (couponRamp_segmentPlace_eq_zero_iff _ _).1⟩)
  · exact Or.inr ⟨moved_sheet_eq_zero _ hn, moved_sheet_eq_zero _ (ho ▸ hn)⟩

/-- **With one coupon the double is onto the frontier.** -/
theorem surjective_rimDouble [Subsingleton (Fin Γ.coupons)] :
    Function.Surjective (rimDouble Γ c) := by
  intro p
  obtain ⟨c', b, w, hw, hp⟩ := exists_rimPoint_eq Γ p.2
  obtain rfl := Subsingleton.elim c' c
  obtain ⟨i, q, hq⟩ := exists_stdFace_eq (Γ.size_pos c') hw
  refine ⟨(wholeSegment (Γ.size_pos c')).sheet (!b) (stdClosed _ i q), Subtype.ext ?_⟩
  rw [rimDouble_sheet, Bool.not_not, segmentPlace_stdClosed, hq, hp]

end FieldTheoryResults.CutExterior

end
