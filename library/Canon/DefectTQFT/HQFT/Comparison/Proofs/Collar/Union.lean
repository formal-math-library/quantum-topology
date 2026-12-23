/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Family
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.System
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Links
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Image
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join

/-!
# The cut book of a layout with the collars of its segments

The book squeezed off the segments of a layout and the collars of the segments make a system on
the book cut along the rectangles of the coupons.  The inner end of a collar is glued to the free
faces of the squeezed book over its segment, on the sheet at the start to the first stage and on
the sheet at the end to the last; the free faces left are the outer ends.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.cutPart`, `collarPart`: the two parts.
* `FieldTheoryResults.CutExterior.Layout.outerEnds`: the outer ends of the collars.

## Main results

* `FieldTheoryResults.CutExterior.Layout.isMeeting_parts`: they meet along matched faces.
* `FieldTheoryResults.CutExterior.Layout.exists_bookCollarSystem`: their union, with the outer ends as free
  faces.
-/

open Set Function
open Relation (EqvGen)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem

noncomputable section

namespace FieldTheoryResults.PinchCollar.Segment

variable {n : ℕ} (s : Segment n) (w : List (Fin (n - 1) × Bool))

/-- The direction of the strand through a cell in the first turned stage. -/
theorem rising_index (c : s.Cell) :
    (turnedLayering w).rising 0 (number n (s.index c)) = Sum.elim (fun b => !b) id c.2 := by
  obtain ⟨j, b | b⟩ := c
  · refine (turnedLayering_of_notGap w fun g v h => ?_).2.trans ?_
    · cases v <;> simpa [gapFlip, quadFlip, index] using (number n).injective h
    · simp [rowTable, rowClockwise, index]
  · cases b
    · exact (turnedLayering_gap w (s.gapOf j false) false).2.trans (by
        simp [gapFlip, quadFlip, Flip.lower]; decide)
    · exact (turnedLayering_gap w (s.gapOf j true) true).2.trans (by
        simp [gapFlip, quadFlip, Flip.lower]; decide)

/-- An open point of a triangle of the double is inside the segment, and its weight moves. -/
theorem open_doubleTri (i : Fin (s.doublePattern w).card) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : s.gauge (s.coord ((s.doublePattern w).tri i q).1.1) < 1 ∧
      0 < (s.doublePattern w).moved ((s.doublePattern w).tri i q) := by
  obtain ⟨d, rfl⟩ := s.doubleIndex.surjective i
  rw [s.doublePattern_tri]
  have hlt : s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index d.1)) q)) < 1 :=
    (s.mem_segmentOpen_iff w _).1 ((tri_mem_segmentOpen_iff w hq).2 (s.index_mem d.1))
  refine ⟨hlt, lt_of_le_of_ne ((s.doublePattern w).moved_mem _).1 fun h => ?_⟩
  exact ((s.moved_eq_zero_iff w _).1 h.symm).1
    ((turnedLayering w).tri_mem 0 (Nat.zero_le _) _ q hq)

/-- **An open point at an end of the collar is on a free face there**, inside the segment. -/
theorem exists_face_of_mem_ends (after : Bool → Bool)
    {t : Fin ((s.doublePattern w).collarSystem after).card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : ((s.doublePattern w).collarSystem after).cell t y ∈ (s.doublePattern w).ends) :
    ∃ i q, (∀ l, 0 < q l) ∧
      (((t, y) = (((s.doublePattern w).innerFace after i).1,
          stdSimplex.map ((s.doublePattern w).innerFace after i).2.succAbove q) ∧
          ((s.doublePattern w).collarSystem after).cell t y =
            (s.doublePattern w).inner ((s.doublePattern w).tri i q)) ∨
        ((t, y) = (((s.doublePattern w).outerFace after i).1,
          stdSimplex.map ((s.doublePattern w).outerFace after i).2.succAbove q) ∧
          ((s.doublePattern w).collarSystem after).cell t y =
            (s.doublePattern w).outer ((s.doublePattern w).tri i q))) := by
  obtain ⟨l, hl, hm⟩ := (((s.doublePattern w).collarSystem after).mem_boundary t y hy).1 h
  obtain ⟨q, hq, rfl⟩ := Layering.exists_open_face hy hl
  obtain ⟨i, hi | hi⟩ := (s.doublePattern w).eq_innerFace_or_outerFace after hm
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
    refine ⟨i, q, hq, ?_⟩
  · exact Or.inl ⟨rfl, (s.doublePattern w).cell_innerFace after i q⟩
  · exact Or.inr ⟨rfl, (s.doublePattern w).cell_outerFace after i q⟩

/-- **Open points of the collar are no pinches.** -/
theorem cell_notMem_pinched (after : Bool → Bool)
    {t : Fin ((s.doublePattern w).collarSystem after).card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    ((s.doublePattern w).collarSystem after).cell t y ∉ s.pinched w := by
  rintro ⟨h₀, h₁⟩
  obtain ⟨i, q, hq, ⟨-, e⟩ | ⟨-, e⟩⟩ :=
    s.exists_face_of_mem_ends w after hy ((s.doublePattern w).mem_ends_iff.2 (Or.inl h₀))
  all_goals
    obtain ⟨hlt, hpos⟩ := s.open_doubleTri w i hq
    rw [e] at h₁
    rcases h₁ with h₁ | h₁
    · exact hlt.ne h₁
    · exact hpos.ne' h₁

end FieldTheoryResults.PinchCollar.Segment

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- The book that is cut nowhere is Hausdorff. -/
local instance t2Space_openBook : T2Space (CutBook w (∅ : Set (page n))) :=
  t2Space_cutBook w isOpen_empty

/-- The book cut along the rectangles is Hausdorff. -/
local instance t2Space_rectsBook : T2Space (CutBook w L.rects) :=
  t2Space_cutBook w L.isOpen_rects

/-- The book squeezed off the segments. -/
abbrev squeezedSet : Set (CutBook w L.rects) :=
  range ((cutQuot w L.rects).comp ((timeLift w L.segmentDepth).comp
    (isotopyMap (bookSchedule w).isotopy)))

/-- The squeezed book is the book cut along the triangles of the segments. -/
theorem isCutMap_segmentDepth : (turnedLayering w).IsCutMap L.cutTriangles (turnedBook w)
    (cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy) :=
  L.isCutMap L.segmentDepth_mem L.segmentDepth_eq_zero_iff

/-- **The squeezed book as a system.** -/
abbrev cutPart : TetraSystem L.squeezedSet
    (L.isCutMap_segmentDepth.freeSet (isBookMap_turnedBook w)) :=
  Layering.cutSystem (isBookMap_turnedBook w) L.isCutMap_segmentDepth

/-- The squeezed book in the book cut along the rectangles. -/
def cutIncl : C(L.squeezedSet, CutBook w L.rects) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The collar of a segment in the book cut along the rectangles. -/
abbrev collar (c : Fin L.coupons) :
    C(((L.segment c).doublePattern w).Space, CutBook w L.rects) :=
  (L.segment c).collarMap w fun y hy => (L.mem_rects_iff c y hy).1

/-- The collar of a segment as a system, every new vertex before the one it replaces. -/
abbrev collarOf (c : Fin L.coupons) :
    TetraSystem ((L.segment c).doublePattern w).Space ((L.segment c).doublePattern w).ends :=
  ((L.segment c).doublePattern w).collarSystem id

/-- **Open points of the collars are alone.** -/
theorem isAlone_collar : IsAlone L.collarOf L.collar := by
  intro c t y hy c' v h
  rcases eq_or_ne c' c with rfl | hc
  · rcases (L.segment c').eq_or_pinched (fun y hy => L.mem_rects_iff c' y hy) h with e | ⟨-, hp⟩
    · rw [e]
    · exact absurd hp ((L.segment c').cell_notMem_pinched w id hy)
  · exact absurd ((L.segment c').pinched_of_apart (fun y hy => L.mem_rects_iff c' y hy)
      (fun y hy => L.mem_rects_iff c y hy) (L.apart c' c hc) h).2
      ((L.segment c).cell_notMem_pinched w id hy)

/-- The union of the collars in the book. -/
abbrev collarsSet : Set (CutBook w L.rects) :=
  imageSet L.collar

/-- **The collars as a system.** -/
abbrev collarPart : TetraSystem L.collarsSet
    {x | ∃ c, ∃ v ∈ ((L.segment c).doublePattern w).ends, toImage L.collar c v = x} :=
  imageSystem L.collarOf L.collar L.isAlone_collar

/-- The collars in the book. -/
def collarsIncl : C(L.collarsSet, CutBook w L.rects) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- An inner copy as a face of the collars. -/
def innerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) : Fin L.collarPart.card × Fin 4 :=
  let a := ((L.segment c).doublePattern w).innerFace id ((L.segment c).doubleIndex d)
  (imageIndex L.collarOf ⟨c, a.1⟩, a.2)

/-- An outer copy as a face of the collars. -/
def outerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) : Fin L.collarPart.card × Fin 4 :=
  let a := ((L.segment c).doublePattern w).outerFace id ((L.segment c).doubleIndex d)
  (imageIndex L.collarOf ⟨c, a.1⟩, a.2)

/-- The free face of the cut book at an inner copy. -/
def seamFace (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) :
    Fin (turnedLayering w).flips × Fin 4 :=
  let i := (turnedLayering w).closing.symm (number n ((L.segment c).index d.1))
  bif d.2 then CutBook.firstFace _ i else CutBook.lastFace _ i

/-- The triangle of the last stage at a cell is cut. -/
theorem closing_symm_mem (c : Fin L.coupons) (k : (L.segment c).Cell) :
    (turnedLayering w).closing.symm (number n ((L.segment c).index k)) ∈ L.cutTriangles := by
  exact ⟨c, ((turnedLayering w).closing.apply_symm_apply (number n ((L.segment c).index k))).symm ▸
    (L.segment c).index_mem k⟩

/-- The collar at a point of an inner copy. -/
theorem collarsIncl_innerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    L.collarsIncl (Orbifold.faceMapping L.collarPart (L.innerEnd c d) q) =
      L.collar c (((L.segment c).doublePattern w).inner ((L.segment c).doubleTri w d q)) := by
  have h := ((L.segment c).doublePattern w).cell_innerFace id ((L.segment c).doubleIndex d) q
  refine Eq.trans ?_ (congrArg (L.collar c) (h.trans (congrArg
    (fun T : C(stdSimplex ℝ (Fin 3), (L.segment c).DoublePoint) =>
      ((L.segment c).doublePattern w).inner (T q)) ((L.segment c).doublePattern_tri w d))))
  exact congrArg Subtype.val (DFunLike.congr_fun (imageCell_index L.collarOf L.collar c _) _)

/-- The collar at a point of an outer copy. -/
theorem collarsIncl_outerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    L.collarsIncl (Orbifold.faceMapping L.collarPart (L.outerEnd c d) q) =
      L.collar c (((L.segment c).doublePattern w).outer ((L.segment c).doubleTri w d q)) := by
  have h := ((L.segment c).doublePattern w).cell_outerFace id ((L.segment c).doubleIndex d) q
  refine Eq.trans ?_ (congrArg (L.collar c) (h.trans (congrArg
    (fun T : C(stdSimplex ℝ (Fin 3), (L.segment c).DoublePoint) =>
      ((L.segment c).doublePattern w).outer (T q)) ((L.segment c).doublePattern_tri w d))))
  exact congrArg Subtype.val (DFunLike.congr_fun (imageCell_index L.collarOf L.collar c _) _)

/-- **The squeezed book at a point of its free face is the collar at its inner copy.** -/
theorem cutIncl_seamFace (c : Fin L.coupons) (d : (L.segment c).Cell × Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    L.cutIncl (Orbifold.faceMapping L.cutPart (L.seamFace c d) q) =
      L.collar c (((L.segment c).doublePattern w).inner ((L.segment c).doubleTri w d q)) := by
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  let i := (turnedLayering w).closing.symm (number n ((L.segment c).index d.1))
  obtain ⟨e₀, e₁, -, -⟩ := CutBook.IsSeamLink.seam_images (hf := isBookMap_turnedBook w)
    (hg := L.isCutMap_segmentDepth) i (L.closing_symm_mem c d.1) q
  have hx := ((L.segment c).gauge_coord_tri w _ q).1 ((L.segment c).index_mem d.1)
  have hd := L.segmentDepth_eq c _ hx
  have hin := (L.segment c).collarMap_inner w (fun y hy => (L.mem_rects_iff c y hy).1) d.2
    ⟨_, hx⟩
  refine Eq.trans ?_ hin.symm
  have hp : (turnedLayering w).tri 0 ((turnedLayering w).closing i) q =
      (turnedLayering w).tri 0 (number n ((L.segment c).index d.1)) q :=
    congrArg (fun l => (turnedLayering w).tri 0 l q)
      ((turnedLayering w).closing.apply_symm_apply _)
  obtain ⟨k, e⟩ := d
  cases e
  · refine (congrArg Subtype.val e₁).trans (congrArg (cutQuot w L.rects) ?_)
    have hμ : pageMonodromy w ((bookSchedule w).isotopy (1, (turnedLayering w).tri _ i q)) =
        (turnedLayering w).tri 0 (number n ((L.segment c).index k)) q :=
      ((turnedLayering w).tri_closing i q).trans hp
    refine Prod.ext (((pageMonodromyHomeo w).eq_symm_apply).2 hμ) (Subtype.ext ?_)
    refine (timeLift_snd w L.segmentDepth_mem _).trans ?_
    show _ = 1 - ((L.segment c).stepTime _ : ℝ)
    rw [(L.segment c).stepTime_coe]
    simp only [isotopyMap, ContinuousMap.coe_mk, hμ, hd]
    simp only [Icc.coe_one, Icc.coe_zero, mul_one, sub_zero, one_mul]
    ring
  · refine (congrArg Subtype.val e₀).trans (congrArg (cutQuot w L.rects) ?_)
    refine Prod.ext ((hH.apply_zero _).trans hp) (Subtype.ext ?_)
    refine (timeLift_snd w L.segmentDepth_mem _).trans ?_
    show _ = ((L.segment c).stepTime _ : ℝ)
    rw [(L.segment c).stepTime_coe]
    simp only [isotopyMap, ContinuousMap.coe_mk, hH.apply_zero, hp, hd]
    simp

/-- The inner copies and their free faces are matched. -/
theorem isMatched_innerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) :
    IsMatched L.cutPart L.collarPart L.cutIncl L.collarsIncl (L.seamFace c d)
      (L.innerEnd c d) := by
  refine ⟨Layering.cutMate_eq_none.2 ((CutBook.isCut_iff _ _ _).2
    ⟨_, L.closing_symm_mem c d.1, ?_⟩), ?_, fun q =>
      (L.cutIncl_seamFace c d q).trans (L.collarsIncl_innerEnd c d q).symm⟩
  · obtain ⟨k, e⟩ := d
    cases e
    exacts [Or.inl rfl, Or.inr rfl]
  · exact (imageMate_index L.collarOf _).trans (congrArg (Option.map _)
      (((L.segment c).doublePattern w).mate_innerFace id _))

/-- The squeezed book is the image of the book squeezed alone. -/
theorem squeezedSet_eq :
    L.squeezedSet = range ((cutQuot w L.rects).comp (timeLift w L.segmentDepth)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨⟨p, t⟩, rfl⟩
    obtain ⟨p', rfl⟩ := ((bookSchedule w).isFixedIsotopy_isotopy.bijective t).2 p
    exact ⟨(p', t), rfl⟩

/-- **A collar meets the squeezed book in its inner end alone.** -/
theorem collar_mem_squeezedSet_iff (c : Fin L.coupons)
    (p : ((L.segment c).doublePattern w).Space) :
    L.collar c p ∈ L.squeezedSet ↔ p.1.2 = 0 := by
  rw [L.squeezedSet_eq]
  exact (L.segment c).collarMap_mem_range_iff (fun y hy => L.mem_rects_iff c y hy)
    L.segmentDepth_mem (L.segmentDepth_eq c) p

/-- A point of the inner end is a point of an inner copy. -/
theorem exists_innerEnd_eq (c : Fin L.coupons) (p : ((L.segment c).doublePattern w).Space)
    (hp : p.1.2 = 0) : ∃ d q,
      p = ((L.segment c).doublePattern w).inner ((L.segment c).doubleTri w d q) := by
  obtain ⟨i, q, hq⟩ := ((L.segment c).doublePattern w).surjective p.1.1
  obtain ⟨d, rfl⟩ := (L.segment c).doubleIndex.surjective i
  rw [(L.segment c).doublePattern_tri] at hq
  exact ⟨d, q, Subtype.ext (Prod.ext hq.symm hp)⟩

/-- An open point of the squeezed book in a collar is inside a free face. -/
theorem exists_seamFace_of_collar {t : Fin L.cutPart.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {c : Fin L.coupons}
    {p : ((L.segment c).doublePattern w).Space}
    (h : L.collar c p = L.cutIncl (L.cutPart.cell t y)) :
    ∃ d q, (∀ l, 0 < q l) ∧ t = (L.seamFace c d).1 ∧
      y = stdSimplex.map (L.seamFace c d).2.succAbove q ∧
      p = ((L.segment c).doublePattern w).inner ((L.segment c).doubleTri w d q) := by
  obtain ⟨d, q, hp⟩ := L.exists_innerEnd_eq c p
    ((L.collar_mem_squeezedSet_iff c p).1 (h ▸ (L.cutPart.cell t y).2))
  have e : L.cutPart.cell t y = Orbifold.faceMapping L.cutPart (L.seamFace c d) q :=
    Subtype.val_injective (h.symm.trans (hp ▸ (L.cutIncl_seamFace c d q).symm))
  obtain ⟨rfl, rfl⟩ := eq_face_of_cell_eq (L.isMatched_innerEnd c d).1 hy e
  refine ⟨d, q, fun l => lt_of_le_of_ne (q.2.1 l) fun h0 => ?_, rfl, rfl, hp⟩
  refine (Finset.card_le_one.1 hy ((L.seamFace c d).2.succAbove l) ?_ (L.seamFace c d).2 ?_ :) |>
    Fin.succAbove_ne _ _
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (stdSimplex.map_succAbove_apply _ q l).trans h0.symm⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ q⟩

/-- An open point of the collars in the squeezed book is inside an inner copy. -/
theorem exists_innerEnd_of_mem {c : Fin L.coupons} {u : Fin (L.collarOf c).card}
    {y : stdSimplex ℝ (Fin 4)} (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : ((L.collarOf c).cell u y).1.2 = 0) :
    ∃ d q, (imageIndex L.collarOf ⟨c, u⟩, y) = ((L.innerEnd c d).1,
      stdSimplex.map (L.innerEnd c d).2.succAbove q) := by
  obtain ⟨i, q, hq, ⟨e, -⟩ | ⟨-, e⟩⟩ := (L.segment c).exists_face_of_mem_ends w id hy
    (((L.segment c).doublePattern w).mem_ends_iff.2 (Or.inl h))
  · obtain ⟨d, rfl⟩ := (L.segment c).doubleIndex.surjective i
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨d, q, rfl⟩
  · rw [e] at h
    exact absurd h ((L.segment c).open_doubleTri w i hq).2.ne'

/-- A free face of the collars is an inner or an outer copy. -/
theorem eq_innerEnd_or_outerEnd {b : Fin L.collarPart.card × Fin 4}
    (h : L.collarPart.mate b = none) : ∃ c d, b = L.innerEnd c d ∨ b = L.outerEnd c d := by
  obtain ⟨u, l⟩ := b
  obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex L.collarOf).surjective u
  have hm : (L.collarOf c).mate (u, l) = none :=
    Option.map_eq_none_iff.1 ((imageMate_index L.collarOf (u, l)).symm.trans h)
  obtain ⟨i, hi⟩ := ((L.segment c).doublePattern w).eq_innerFace_or_outerFace id hm
  obtain ⟨d, rfl⟩ := (L.segment c).doubleIndex.surjective i
  refine ⟨c, d, hi.imp (fun e => ?_) fun e => ?_⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e <;> rfl

/-- **No outer copy is matched.** -/
theorem not_isMatched_outerEnd (c : Fin L.coupons) (d : (L.segment c).Cell × Bool)
    (a : Fin L.cutPart.card × Fin 4) :
    ¬IsMatched L.cutPart L.collarPart L.cutIncl L.collarsIncl a (L.outerEnd c d) := fun h => by
  have hx := (h.2.2 stdSimplex.barycenter).symm
  rw [L.collarsIncl_outerEnd] at hx
  have h0 := (L.collar_mem_squeezedSet_iff c _).1
    ((congrArg (· ∈ L.squeezedSet) hx).mpr (Subtype.coe_prop _))
  have hpos := ((L.segment c).open_doubleTri w ((L.segment c).doubleIndex d)
    (q := stdSimplex.barycenter) fun l => show (0 : ℝ) < (Fintype.card (Fin 3) : ℝ)⁻¹ by norm_num).2
  rw [(L.segment c).doublePattern_tri] at hpos
  exact hpos.ne' h0

/-- The strand leaves one of two matched faces and enters the other. -/
theorem outgoing_seamFace (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) :
    L.cutPart.outgoing (L.seamFace c d) = !L.collarPart.outgoing (L.innerEnd c d) := by
  have hinner : L.collarPart.outgoing (L.innerEnd c d) = !(L.segment c).cellPositive d := by
    refine Eq.trans ?_ ((((L.segment c).doublePattern w).outgoing_innerFace id
      ((L.segment c).doubleIndex d)).trans
        (congrArg (!·) ((L.segment c).doublePattern_positive w d)))
    exact outgoing_imageIndex L.collarOf L.collar L.isAlone_collar c
      (((L.segment c).doublePattern w).innerFace id ((L.segment c).doubleIndex d))
  rw [hinner, Bool.not_not, PinchCollar.Segment.cellPositive,
    ← (L.segment c).rising_index w d.1]
  let Λ := turnedLayering w
  have hr : ∀ {i}, i = Λ.closing.symm (number n ((L.segment c).index d.1)) →
      Λ.rising 0 (Λ.closing i) = Λ.rising 0 (number n ((L.segment c).index d.1)) :=
    fun {i} hi => congrArg (Λ.rising 0) ((congrArg Λ.closing hi).trans
      (Λ.closing.apply_symm_apply _))
  have kl : ∀ i, (Λ.positive (CutBook.lastFace Λ i).1 ==
      DualModel.isUpper (CutBook.lastFace Λ i).2) = Λ.rising 0 (Λ.closing i) := fun i => by
    have ha := CutBook.atStage_sideFace Λ Λ.flips i
    have hl : ¬Λ.IsLower (CutBook.lastFace Λ i) := fun h =>
      absurd (CutBook.atStage_lower ha h).1 (not_le.2 (CutBook.lastFace Λ i).1.isLt)
    rw [Bool.eq_iff_iff, Λ.outgoing_stageOf,
      Λ.rising_atFace le_rfl (show Λ.AtFace Λ.flips i (CutBook.lastFace Λ i) from Or.inl ha),
      ← Λ.rising_closing]
    simp [hl]
  have kf : ∀ i, (Λ.positive (CutBook.firstFace Λ i).1 ==
      DualModel.isUpper (CutBook.firstFace Λ i).2) = !Λ.rising 0 (Λ.closing i) := fun i => by
    have ha := CutBook.atStage_sideFace Λ 0 (Λ.closing i)
    have hl : Λ.IsLower (CutBook.firstFace Λ i) := by_contra fun h =>
      Nat.not_lt_zero _ (CutBook.atStage_upper ha h).1
    rw [Bool.eq_iff_iff, Λ.outgoing_stageOf,
      Λ.rising_atFace (Nat.zero_le _)
        (show Λ.AtFace 0 (Λ.closing i) (CutBook.firstFace Λ i) from Or.inl ha)]
    simp [hl]
  obtain ⟨k, e⟩ := d
  cases e
  · exact ((kl _).trans (hr rfl)).trans (Bool.xor_false _).symm
  · exact ((kf _).trans (congrArg (!·) (hr rfl))).trans (Bool.xor_true _).symm

/-- **The squeezed book and the collars meet along matched faces.** -/
theorem isMeeting_parts : IsMeeting L.cutPart L.collarPart L.cutIncl L.collarsIncl where
  injective₁ := Subtype.val_injective
  injective₂ := Subtype.val_injective
  cover x := by
    refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨c, p, e⟩ := L.exists_collarMap_eq_of_notMem_range x fun h =>
      hx ⟨⟨x, L.squeezedSet_eq ▸ h⟩, rfl⟩
    exact ⟨⟨x, mem_iUnion.2 ⟨c, p, e⟩⟩, rfl⟩
  outgoing_eq a b h := by
    obtain ⟨c, d, rfl | rfl⟩ := L.eq_innerEnd_or_outerEnd h.2.1
    · rw [show a = L.seamFace c d from eq_of_faceMapping_eq h.1 (Subtype.val_injective
        ((h.2.2 _).trans ((L.isMatched_innerEnd c d).2.2 _).symm))]
      exact L.outgoing_seamFace c d
    · exact absurd h (L.not_isMatched_outerEnd c d a)
  meet₁ t y hy := by
    rintro ⟨⟨x, hx⟩, e⟩
    obtain ⟨c, p, hp⟩ := mem_iUnion.1 hx
    obtain ⟨d, q, -, rfl, rfl, -⟩ := L.exists_seamFace_of_collar hy (hp.trans e)
    exact ⟨_, _, stdSimplex.map_succAbove_apply_self _ q, L.isMatched_innerEnd c d⟩
  meet₂ t y hy := by
    rintro ⟨x, e⟩
    obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex L.collarOf).surjective t
    have e' : (x : CutBook w L.rects) = L.collar c ((L.collarOf c).cell u y) :=
      e.trans (congrArg Subtype.val
        (DFunLike.congr_fun (imageCell_index L.collarOf L.collar c u) y))
    obtain ⟨d, q, h⟩ := L.exists_innerEnd_of_mem hy
      ((L.collar_mem_squeezedSet_iff c _).1 (e' ▸ x.2))
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
    dsimp only at h₁
    rw [h₁]
    exact ⟨_, _, stdSimplex.map_succAbove_apply_self _ q, L.isMatched_innerEnd c d⟩

/-- **The outer ends of the collars.** -/
def outerEnds : Set (CutBook w L.rects) :=
  ⋃ c, range fun z => L.collar c (((L.segment c).doublePattern w).outer z)

/-- **The union of the squeezed book and the collars**, with exactly the outer copies free. -/
theorem exists_bookCollarSystem :
    ∃ (U : TetraSystem (CutBook w L.rects) L.outerEnds)
      (e : Fin L.cutPart.card ⊕ Fin L.collarPart.card ≃ Fin U.card),
      IsPart L.cutPart U L.cutIncl (e ∘ Sum.inl) ∧
      IsPart L.collarPart U L.collarsIncl (e ∘ Sum.inr) ∧
      (∀ a b, L.cutPart.mate a = some b →
        U.mate (e (.inl a.1), a.2) = some (e (.inl b.1), b.2)) ∧
      (∀ a b, L.collarPart.mate a = some b →
        U.mate (e (.inr a.1), a.2) = some (e (.inr b.1), b.2)) ∧
      (∀ c d, U.mate (e (.inl (L.seamFace c d).1), (L.seamFace c d).2) =
        some (e (.inr (L.innerEnd c d).1), (L.innerEnd c d).2)) ∧
      Orbifold.freeFaces U =
        {f | ∃ c d, f = fun q =>
          L.collar c (((L.segment c).doublePattern w).outer ((L.segment c).doubleTri w d q))} := by
  have hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (L.cutIncl (L.cutPart.cell t y) ∈ L.outerEnds ↔ ∃ j, y j = 0 ∧
        L.cutPart.mate (t, j) = none ∧
        ∀ b, ¬IsMatched L.cutPart L.collarPart L.cutIncl L.collarsIncl (t, j) b) := by
    intro t y hy
    constructor
    · intro h
      obtain ⟨c, z, hz⟩ := mem_iUnion.1 h
      obtain ⟨d, q, hq, -, -, hp⟩ := L.exists_seamFace_of_collar hy hz
      have hpos := ((L.segment c).open_doubleTri w ((L.segment c).doubleIndex d) hq).2
      rw [(L.segment c).doublePattern_tri] at hpos
      obtain rfl : z = (L.segment c).doubleTri w d q := (congrArg (fun p => p.1.1) hp :)
      exact absurd (congrArg (fun p => p.1.2) hp :) hpos.ne'
    · rintro ⟨j, -, hm, hn⟩
      obtain ⟨i, ⟨c, hc⟩, ha⟩ := (CutBook.isCut_iff _ _ _).1 (Layering.cutMate_eq_none.1 hm)
      obtain ⟨k, hk⟩ := (L.segment c).exists_index_eq hc
      obtain rfl : (turnedLayering w).closing.symm (number n ((L.segment c).index k)) = i :=
        (turnedLayering w).closing.symm_apply_eq.2 hk
      exfalso
      rcases ha with ha | ha
      · exact hn (L.innerEnd c (k, false)) (ha ▸ L.isMatched_innerEnd c (k, false))
      · exact hn (L.innerEnd c (k, true)) (ha ▸ L.isMatched_innerEnd c (k, true))
  have hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (L.collarsIncl (L.collarPart.cell t y) ∈ L.outerEnds ↔ ∃ j, y j = 0 ∧
        L.collarPart.mate (t, j) = none ∧
        ∀ a, ¬IsMatched L.cutPart L.collarPart L.cutIncl L.collarsIncl a (t, j)) := by
    intro t y hy
    obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex L.collarOf).surjective t
    have ec : L.collarsIncl (L.collarPart.cell (imageIndex L.collarOf ⟨c, u⟩) y) =
        L.collar c ((L.collarOf c).cell u y) :=
      congrArg Subtype.val (DFunLike.congr_fun (imageCell_index L.collarOf L.collar c u) y)
    rw [ec]
    constructor
    · intro h
      obtain ⟨c', z, hz⟩ := mem_iUnion.1 h
      obtain ⟨rfl, hv⟩ := Sigma.mk.inj (L.isAlone_collar c u y hy c' _ hz)
      have hv := eq_of_heq hv
      obtain ⟨i, q, hq, ⟨-, e⟩ | ⟨e, -⟩⟩ := (L.segment c').exists_face_of_mem_ends w id hy
        (Or.inr ⟨z, hv⟩)
      · exfalso
        have hpos := ((L.segment c').open_doubleTri w i hq).2
        have ez := hv.trans e
        obtain rfl : z = ((L.segment c').doublePattern w).tri i q :=
          (congrArg (fun p => p.1.1) ez :)
        exact hpos.ne' (congrArg (fun p => p.1.2) ez :)
      · obtain ⟨d, rfl⟩ := (L.segment c').doubleIndex.surjective i
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        refine ⟨_, stdSimplex.map_succAbove_apply_self _ q, ?_,
          fun a => L.not_isMatched_outerEnd c' d a⟩
        exact (imageMate_index L.collarOf _).trans
          (congrArg (Option.map _) (((L.segment c').doublePattern w).mate_outerFace id _))
    · rintro ⟨j, hj, hm, hn⟩
      obtain ⟨c', d, e | e⟩ := L.eq_innerEnd_or_outerEnd hm
      · exact absurd (e ▸ L.isMatched_innerEnd c' d) (hn _)
      · obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
        refine mem_iUnion.2 ⟨c', (L.segment c').doubleTri w d q, ?_⟩
        rw [← ec]
        refine (L.collarsIncl_outerEnd c' d q).symm.trans ?_
        rw [← e]
        unfold Orbifold.faceMapping
        rfl
  obtain ⟨U, e, h₁, h₂, hm₁, hm₂, hm₁₂, hfree⟩ := L.isMeeting_parts.exists_union _ hB₁ hB₂
  refine ⟨U, e, h₁, h₂, hm₁, hm₂, fun c d => hm₁₂ _ _ (L.isMatched_innerEnd c d), ?_⟩
  rw [hfree]
  ext f
  constructor
  · rintro (⟨⟨t, j⟩, hm, hn, rfl⟩ | ⟨b, hb, hn, rfl⟩)
    · obtain ⟨i, ⟨c, hc⟩, ha⟩ := (CutBook.isCut_iff _ _ _).1 (Layering.cutMate_eq_none.1 hm)
      obtain ⟨k, hk⟩ := (L.segment c).exists_index_eq hc
      obtain rfl : (turnedLayering w).closing.symm (number n ((L.segment c).index k)) = i :=
        (turnedLayering w).closing.symm_apply_eq.2 hk
      rcases ha with ha | ha
      · refine absurd ?_ (hn (L.innerEnd c (k, false)))
        rw [ha]
        exact L.isMatched_innerEnd c (k, false)
      · refine absurd ?_ (hn (L.innerEnd c (k, true)))
        rw [ha]
        exact L.isMatched_innerEnd c (k, true)
    · obtain ⟨c, d, rfl | rfl⟩ := L.eq_innerEnd_or_outerEnd hb
      · exact absurd (L.isMatched_innerEnd c d) (hn _)
      · exact ⟨c, d, funext fun q => L.collarsIncl_outerEnd c d q⟩
  · rintro ⟨c, d, rfl⟩
    refine Or.inr ⟨L.outerEnd c d, ?_, L.not_isMatched_outerEnd c d,
      funext fun q => (L.collarsIncl_outerEnd c d q).symm⟩
    exact (imageMate_index L.collarOf _).trans
      (congrArg (Option.map _) (((L.segment c).doublePattern w).mate_outerFace id _))

end FieldTheoryResults.CutExterior.Layout

end
