/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.DoublePattern
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum

/-!
# The middles of the collar of a segment

A middle of an edge of the collar of the double is one on the inner end, or one of these: at the
two private vertices, over a side from the bottom or the top to the end of a slit, and over a side
from the bottom to the top in the middle and on the outer end.  A middle of a face is one on the
inner end, or one over a triangle, twice over a half of a gap, or over one of these sides.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.GapSide`: the sides from the bottom to the top.
* `FieldTheoryResults.PinchCollar.Segment.edgePoint`, `facePoint`: the middles away from the inner end.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.edgePoint_injective`, `facePoint_injective`: they are different.
* `FieldTheoryResults.PinchCollar.Segment.cellWeight_halfCorner`, `cellWeight_slitCorner`: the weights.
* `FieldTheoryResults.PinchCollar.Segment.mem_edgeCentres_iff`, `mem_faceCentres_iff`: there are no others.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

/-- A half of a gap in the double: the slot, whether after it, and the copy. -/
abbrev Half : Type :=
  Fin s.size × Bool × Bool

/-- The triangle of a half of a gap. -/
abbrev halfCell (h : s.Half) : s.Cell × Bool :=
  ((h.1, .inr h.2.1), h.2.2)

/-- The sides from the bottom to the top: the two copies of one are one side at the two ends of
the segment. -/
abbrev GapSide : Type :=
  {p : Fin (s.size + 1) × Bool // p.2 = true ∨ (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < s.size)}

/-- The side on the outer edge of a half of a gap. -/
def gapSideOf (h : s.Half) : s.GapSide :=
  if hin : 0 < ((bif h.2.1 then h.1.succ else h.1.castSucc : Fin (s.size + 1)) : ℕ) ∧
      ((bif h.2.1 then h.1.succ else h.1.castSucc : Fin (s.size + 1)) : ℕ) < s.size then
    ⟨(bif h.2.1 then h.1.succ else h.1.castSucc, h.2.2), Or.inr hin⟩
  else ⟨(bif h.2.1 then h.1.succ else h.1.castSucc, true), Or.inl rfl⟩

/-- A half at a side. -/
def gapHalf (g : s.GapSide) : s.Half :=
  if h : (g.1.1 : ℕ) < s.size then (⟨g.1.1, h⟩, false, g.1.2)
  else (⟨s.size - 1, Nat.sub_lt s.size_pos one_pos⟩, true, g.1.2)

/-- The corner of a half of a gap at the bottom, `false`, or the top. -/
def halfCorner (h : s.Half) (v : Bool) : (s.doublePattern w).Corner :=
  ⟨(v, s.doubleIndex (s.halfCell h), bif v then 2 else 0), by
    cases v <;> simp [doublePattern, cellCorner]⟩

/-- The corner of a triangle at a slit. -/
def slitCorner (j : Fin s.size) (b e : Bool) : (s.doublePattern w).Corner :=
  ⟨(b, s.doubleIndex ((j, .inl b), e), bif b then 2 else 0), by
    cases b <;> simp [doublePattern, cellCorner]⟩

/-- The middles of edges away from the inner end: at the private vertices; over the side below,
`false`, or above at a half of a gap; over a gap in the middle, `false`, and on the outer end. -/
abbrev EdgeName : Type :=
  Bool ⊕ (s.Half × Bool) ⊕ (s.GapSide × Bool)

/-- The middles of faces away from the inner end: over a triangle; over a half of a gap on the
outer end; over the side below, `false`, or above at a half of a gap; over a gap at the bottom,
`false`, and at the top. -/
abbrev FaceName : Type :=
  (s.Cell × Bool) ⊕ s.Half ⊕ (s.Half × Bool) ⊕ (s.GapSide × Bool)

/-- The number of the tetrahedron of a corner. -/
abbrev cornerNumber (c : (s.doublePattern w).Corner) :
    Fin ((s.doublePattern w).collarSystem id).card :=
  (s.doublePattern w).cornerIndex c

/-- **The middle of a named edge.** -/
def edgePoint : s.EdgeName → (s.doublePattern w).Space
  | .inl v => ((s.doublePattern w).collarSystem id).edgeCentre
      (s.cornerNumber w (s.halfCorner w (⟨0, s.size_pos⟩, false, true) v))
      (bif v then 2 else 0) (bif v then 3 else 1)
  | .inr (.inl (h, u)) => ((s.doublePattern w).collarSystem id).edgeCentre
      (s.cornerNumber w (s.halfCorner w h u)) (bif u then 1 else 0) (bif u then 3 else 2)
  | .inr (.inr (g, u)) => ((s.doublePattern w).collarSystem id).edgeCentre
      (s.cornerNumber w (s.halfCorner w (s.gapHalf g) u)) 0 3

/-- **The middle of a named face.** -/
def facePoint : s.FaceName → (s.doublePattern w).Space
  | .inl ((j, .inl b), e) => ((s.doublePattern w).collarSystem id).faceCentre
      (s.cornerNumber w (s.slitCorner w j b e)) (bif b then 2 else 1)
  | .inl ((j, .inr b), e) => ((s.doublePattern w).collarSystem id).faceCentre
      (s.cornerNumber w (s.halfCorner w (j, b, e) false)) 1
  | .inr (.inl h) => ((s.doublePattern w).collarSystem id).faceCentre
      (s.cornerNumber w (s.halfCorner w h true)) 2
  | .inr (.inr (.inl (h, u))) => ((s.doublePattern w).collarSystem id).faceCentre
      (s.cornerNumber w (s.halfCorner w h u)) (bif u then 0 else 3)
  | .inr (.inr (.inr (g, u))) => ((s.doublePattern w).collarSystem id).faceCentre
      (s.cornerNumber w (s.halfCorner w (s.gapHalf g) u)) (bif u then 1 else 2)

/-- The middle of a side of a triangle on the inner end, by the opposite corner. -/
def innerSide (d : s.Cell × Bool) (l : Fin 3) : (s.doublePattern w).Space :=
  (s.doublePattern w).inner (s.doubleTri w d (stdSimplex.map l.succAbove stdSimplex.barycenter))

/-- The middle of a triangle on the inner end. -/
def innerMiddle (d : s.Cell × Bool) : (s.doublePattern w).Space :=
  (s.doublePattern w).inner (s.doubleTri w d stdSimplex.barycenter)

/-! ### Points of the tetrahedra -/

/-- The middle of the first `m + 1` vertices has equal weights. -/
theorem barycenter_coe (m : ℕ) (a : Fin (m + 1)) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1))) a = 1 / ((m : ℝ) + 1) := by
  show (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1))).1 a = _
  simp [stdSimplex.barycenter_apply]

/-- The middle of a simplex lies off the vertices it misses only. -/
theorem map_barycenter_eq_zero_iff {m n : ℕ} (f : Fin (m + 1) → Fin n) (l : Fin n) :
    stdSimplex.map f (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1))) l = 0 ↔
      ∀ a, f a ≠ l := by
  rw [FieldTheoryResults.Orbifold.map_coord, Finset.sum_eq_zero_iff_of_nonneg fun a _ => ?_]
  · refine ⟨fun h a ha => ?_, fun h a _ => if_neg (h a)⟩
    have := h a (Finset.mem_univ a)
    rw [if_pos ha, barycenter_coe] at this
    exact (one_div_ne_zero (by positivity)) this
  · split_ifs
    exacts [stdSimplex.zero_le _ _, le_rfl]

/-- The middle of a simplex that misses no vertex is inside. -/
theorem map_barycenter_pos {m n : ℕ} {f : Fin (m + 1) → Fin n} (hf : Surjective f) (l : Fin n) :
    0 < stdSimplex.map f (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1))) l :=
  lt_of_le_of_ne (stdSimplex.zero_le _ _) fun h =>
    ((map_barycenter_eq_zero_iff f l).1 h.symm _ (hf l).choose_spec).elim

/-- The weight of a point of a triangle at the bottom, `false`, or the top. -/
theorem weight_doubleTri (v : Bool) (d : s.Cell × Bool) (q : stdSimplex ℝ (Fin 3)) :
    (s.doublePattern w).weight v (s.doubleTri w d q) =
      (s.cellCorner v d.1).elim 0 fun l => q l := by
  rw [← s.doublePattern_tri w d]
  refine ((s.doublePattern w).weight_tri v (s.doubleIndex d) q).trans ?_
  simp [Pattern.cornerValue, doublePattern]

/-- A point of the tetrahedron at a corner of a half of a gap. -/
theorem cell_halfCorner (h : s.Half) (v : Bool) (y : stdSimplex ℝ (Fin 4)) :
    (((s.doublePattern w).collarSystem id).cell (s.cornerNumber w (s.halfCorner w h v)) y).1 =
      (s.doubleTri w (s.halfCell h) (stdSimplex.map (bif v then 2 else 0 : Fin 3).predAbove y),
        bif v then y 0 + y 3 else y 0) := by
  show ((s.doublePattern w).cell id _ y).1 = _
  simp only [Pattern.cell, Equiv.symm_apply_apply, Pattern.cellPoint_coe]
  refine Prod.ext (DFunLike.congr_fun (s.doublePattern_tri w _) _) ?_
  cases v
  · exact zero_add _
  · show (s.doublePattern w).cornerValue false (s.doubleIndex (s.halfCell h), _) + y 3 = y 0 + y 3
    refine (congrArg (· + y 3) ((s.doublePattern w).cornerValue_of_corner
      (i := s.doubleIndex (s.halfCell h)) (k := 0)
      (by simp [doublePattern, cellCorner]) _)).trans ?_
    exact congrArg (· + y 3) (FieldTheoryResults.Orbifold.collapse_apply_other 2 0 (by decide) y)

/-- A point of the tetrahedron at a corner of a triangle at a slit. -/
theorem cell_slitCorner (j : Fin s.size) (b e : Bool) (y : stdSimplex ℝ (Fin 4)) :
    (((s.doublePattern w).collarSystem id).cell (s.cornerNumber w (s.slitCorner w j b e)) y).1 =
      (s.doubleTri w ((j, .inl b), e)
        (stdSimplex.map (bif b then 2 else 0 : Fin 3).predAbove y), y (bif b then 3 else 0)) := by
  show ((s.doublePattern w).cell id _ y).1 = _
  simp only [Pattern.cell, Equiv.symm_apply_apply, Pattern.cellPoint_coe]
  refine Prod.ext (DFunLike.congr_fun (s.doublePattern_tri w _) _) ?_
  cases b
  · exact zero_add _
  · show (s.doublePattern w).cornerValue false (s.doubleIndex ((j, .inl true), e), _) + y 3 = y 3
    rw [(s.doublePattern w).cornerValue_eq_zero (by simp [doublePattern, cellCorner]), zero_add]

/-- A point of the collar by its height and its weights at the bottom and the top. -/
def weights (p : (s.doublePattern w).Space) : ℝ × ℝ × ℝ :=
  (p.1.2, (s.doublePattern w).weight false p.1.1, (s.doublePattern w).weight true p.1.1)

/-- The weights at a named edge. -/
theorem weights_edgePoint (x : s.EdgeName) :
    s.weights w (s.edgePoint w x) =
      Sum.elim (fun v => (1 / 2, bif v then 0 else 1, bif v then 1 else 0))
        (Sum.elim (fun p => (1 / 2, bif p.2 then 0 else 1 / 2, bif p.2 then 1 / 2 else 0))
          fun p => (bif p.2 then 1 else 1 / 2, 1 / 2, 1 / 2)) x := by
  rcases x with (_ | _) | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    simp [weights, edgePoint, edgeCentre, cell_halfCorner, weight_doubleTri,
      cellCorner, FieldTheoryResults.Orbifold.predAbove_apply, edgeMiddle, FieldTheoryResults.Orbifold.map_coord,
      Fin.sum_univ_two, Fin.sum_univ_four, barycenter_coe] <;> norm_num

/-- The weights at a named face. -/
theorem weights_facePoint (x : s.FaceName) :
    s.weights w (s.facePoint w x) =
      Sum.elim (fun d => (1 / 3, (s.cellCorner false d.1).elim 0 fun _ => 1 / 3,
          (s.cellCorner true d.1).elim 0 fun _ => 1 / 3))
        (Sum.elim (fun _ => (2 / 3, 1 / 3, 1 / 3))
          (Sum.elim (fun p => (1 / 3, bif p.2 then 0 else 2 / 3, bif p.2 then 2 / 3 else 0))
            fun p => (bif p.2 then 2 / 3 else 1 / 3, bif p.2 then 1 / 3 else 2 / 3,
              bif p.2 then 2 / 3 else 1 / 3))) x := by
  rcases x with ⟨⟨j, (_ | _) | b⟩, e⟩ | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    simp [weights, facePoint, faceCentre, cell_halfCorner, cell_slitCorner,
      weight_doubleTri, cellCorner, faceMiddle, FieldTheoryResults.Orbifold.predAbove_apply,
      FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_three, Fin.sum_univ_four, barycenter_coe,
      Fin.succAbove] <;> norm_num

/-- A point with one weight zero is in one triangle, or in two along the edge there. -/
theorem eq_or_glueEdge_of_doubleTri_eq {m : ℕ} {f : Fin (m + 1) → Fin 3} {p : Fin 3}
    (hf : ∀ l, (∀ a, f a ≠ l) ↔ l = p) {d d' : s.Cell × Bool} {q' : stdSimplex ℝ (Fin 3)}
    (h : s.doubleTri w d (stdSimplex.map f stdSimplex.barycenter) = s.doubleTri w d' q') :
    d = d' ∨ ∃ p', s.glueEdge d p = some (d', p') := by
  set q : stdSimplex ℝ (Fin 3) := stdSimplex.map f stdSimplex.barycenter
  have hq : ∀ l, q l = 0 ↔ l = p := fun l => (map_barycenter_eq_zero_iff f l).trans (hf l)
  let P := s.doublePattern w
  let C : Fin P.card × stdSimplex ℝ (Fin 3) → Prop := fun z => z = (s.doubleIndex d, q) ∨
    ∃ p', P.mate (s.doubleIndex d, p) = some (z.1, p') ∧ z.2 p' = 0 ∧
      ∀ i, q (p.succAbove i) = z.2 (p'.succAbove i)
  have closed : ∀ z z', P.Step z z' → C z → C z' := by
    rintro ⟨u, x⟩ ⟨u', x'⟩ ⟨k, k', r, hm, hx, hx'⟩ hC
    obtain rfl : x = stdSimplex.map k.succAbove r := hx
    obtain rfl : x' = stdSimplex.map k'.succAbove r := hx'
    rcases hC with e | ⟨p', hp, -, hi⟩
    · obtain ⟨rfl, hxq⟩ := Prod.mk.inj e
      obtain rfl : k = p := (hq k).1 (by rw [← hxq]; exact stdSimplex.map_succAbove_apply_self k r)
      refine Or.inr ⟨k', hm, stdSimplex.map_succAbove_apply_self k' r, fun i => ?_⟩
      rw [← hxq]
      exact (stdSimplex.map_succAbove_apply k r i).trans
        (stdSimplex.map_succAbove_apply k' r i).symm
    · obtain rfl : k = p' := by
        by_contra hne
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
        exact Fin.succAbove_ne p i
          ((hq _).1 ((hi i).trans (stdSimplex.map_succAbove_apply_self _ r)))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm.symm.trans (P.mate_symm _ _ hp)))
      refine Or.inl (Prod.ext rfl (stdSimplex.ext (funext fun l => ?_)))
      rcases Fin.eq_self_or_eq_succAbove k' l with rfl | ⟨i, rfl⟩
      · exact (stdSimplex.map_succAbove_apply_self _ r).trans ((hq _).2 rfl).symm
      · exact (stdSimplex.map_succAbove_apply _ r i).trans
          ((stdSimplex.map_succAbove_apply _ r i).symm.trans (hi i).symm)
  have hP : ∀ z z', EqvGen P.Step z z' → (C z ↔ C z') := by
    intro z z' hz
    induction hz with
    | rel a b hab => exact ⟨closed a b hab, closed b a (P.step_symm hab)⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hjoin : EqvGen P.Step (s.doubleIndex d, q) (s.doubleIndex d', q') :=
    P.glued (s.doubleIndex d, q) (s.doubleIndex d', q') <| by
      simpa [P, doublePattern] using h
  rcases (hP _ _ hjoin).1 (Or.inl rfl) with e | ⟨p', hp, -⟩
  · exact Or.inl (s.doubleIndex.injective (Prod.mk.inj e).1).symm
  · refine Or.inr ⟨p', ?_⟩
    obtain ⟨⟨c, l⟩, hc, e⟩ := Option.map_eq_some_iff.1 hp
    simp only [Equiv.symm_apply_apply] at hc
    obtain ⟨hd, rfl⟩ := Prod.mk.inj e
    obtain rfl : c = d' := s.doubleIndex.injective hd
    exact hc

/-- A half is known by a point with no weight at the bottom, or none at the top. -/
theorem half_eq_of_doubleTri_eq {m : ℕ} {f : Fin (m + 1) → Fin 3} {p : Fin 3}
    (hf : ∀ l, (∀ a, f a ≠ l) ↔ l = p) (hp : p ≠ 1) {h h' : s.Half} {q' : stdSimplex ℝ (Fin 3)}
    (e : s.doubleTri w (s.halfCell h) (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w (s.halfCell h') q') : h = h' := by
  obtain ⟨j, b, c⟩ := h
  obtain ⟨j', b', c'⟩ := h'
  rcases s.eq_or_glueEdge_of_doubleTri_eq w hf e with he | ⟨p', he⟩
  · simp_all [halfCell]
  · exfalso
    fin_cases p <;> simp [glueEdge, halfCell] at he hp

/-- The side of a half is that of the half across it. -/
theorem gapSideOf_across {h h' : s.Half} (e : s.across h.1 h.2.1 h.2.2 = s.halfCell h') :
    s.gapSideOf h' = s.gapSideOf h := by
  obtain ⟨j, b, c⟩ := h
  obtain ⟨j', b', c'⟩ := h'
  cases b <;> simp only [across] at e <;> split_ifs at e with hj <;>
    simp [halfCell, Prod.ext_iff, Fin.ext_iff] at e <;>
    obtain ⟨⟨hj', rfl⟩, rfl⟩ := e <;>
    simp only [gapSideOf, cond_true, cond_false, Fin.val_succ, Fin.val_castSucc] <;>
    split_ifs with h₁ h₂ <;>
    refine Subtype.ext ?_ <;>
    simp [Prod.ext_iff, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega

/-- A half of a side is at it. -/
theorem gapSideOf_gapHalf (g : s.GapSide) : s.gapSideOf (s.gapHalf g) = g := by
  obtain ⟨⟨i, c⟩, hg⟩ := g
  have := i.isLt
  have := s.size_pos
  simp only [gapHalf]
  split_ifs <;> simp only [gapSideOf, cond_true, cond_false, Fin.val_succ, Fin.val_castSucc] <;>
    split_ifs <;> refine Subtype.ext (Prod.ext (Fin.ext ?_) ?_) <;> rcases hg with hg | hg <;>
    cases c <;> simp only [Fin.val_succ, Fin.val_castSucc] at hg ⊢ <;>
    first | rfl | omega | exact absurd hg Bool.false_ne_true

/-- The half of the side of a half is this half or the one across. -/
theorem gapHalf_gapSideOf (h : s.Half) :
    s.gapHalf (s.gapSideOf h) = h ∨
      s.across h.1 h.2.1 h.2.2 = s.halfCell (s.gapHalf (s.gapSideOf h)) := by
  obtain ⟨j, b, c⟩ := h
  have := j.isLt
  cases b <;> cases c <;>
    simp only [across, gapSideOf, cond_true, cond_false, Fin.val_succ, Fin.val_castSucc] <;>
    split_ifs <;> simp only [gapHalf, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;>
    simp [halfCell, Prod.ext_iff, Fin.ext_iff] at * <;> omega

/-- The side of a half at its point without weight at the end of the slit. -/
theorem gapSideOf_eq_of_doubleTri_eq {m : ℕ} {f : Fin (m + 1) → Fin 3}
    (hf : ∀ l, (∀ a, f a ≠ l) ↔ l = 1) {h h' : s.Half} {q' : stdSimplex ℝ (Fin 3)}
    (e : s.doubleTri w (s.halfCell h) (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w (s.halfCell h') q') : s.gapSideOf h = s.gapSideOf h' := by
  rcases s.eq_or_glueEdge_of_doubleTri_eq w hf e with he | ⟨p', he⟩
  · obtain ⟨j, b, c⟩ := h
    obtain ⟨j', b', c'⟩ := h'
    simp_all [halfCell]
  · simp only [halfCell, glueEdge, Matrix.cons_val_one, Matrix.cons_val_zero,
      Option.some.injEq, Prod.mk.injEq] at he
    exact (s.gapSideOf_across he.1).symm

/-- The same places in one triangle. -/
theorem doubleTri_congr (d : s.Cell × Bool) {m : ℕ} {f g : Fin (m + 1) → Fin 3}
    (h : ∀ a, f a = g a) :
    s.doubleTri w d (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w d (stdSimplex.map g stdSimplex.barycenter) := by
  rw [funext h]

/-- The bottom and the top are one point in all halves of gaps. -/
theorem doubleTri_pole {p : Fin 3} (hp : p ≠ 1) (h h' : s.Half) {m : ℕ}
    {f g : Fin (m + 1) → Fin 3} (hf : ∀ a, f a = p) (hg : ∀ a, g a = p) :
    s.doubleTri w (s.halfCell h) (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w (s.halfCell h') (stdSimplex.map g stdSimplex.barycenter) := by
  obtain rfl : f = g := funext fun a => (hf a).trans (hg a).symm
  refine s.doubleTri_eq_of_joined w (s.joined_pole hp ?_ h h')
  refine (FieldTheoryResults.Orbifold.map_coord _ _ _).trans ?_
  simp only [hf, if_true]
  exact stdSimplex.sum_eq_one _

/-- The points without weight at the end of the slit in the half of a side. -/
theorem doubleTri_gapHalf (h : s.Half) {m : ℕ} {f g : Fin (m + 1) → Fin 3}
    (hfg : ∀ a, f a = g a ∧ f a ≠ 1) :
    s.doubleTri w (s.halfCell h) (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w (s.halfCell (s.gapHalf (s.gapSideOf h)))
        (stdSimplex.map g stdSimplex.barycenter) := by
  obtain rfl : f = g := funext fun a => (hfg a).1
  rcases s.gapHalf_gapSideOf h with e | e
  · rw [e]
  obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq (1 : Fin 3)
    (stdSimplex.map f stdSimplex.barycenter)
    ((map_barycenter_eq_zero_iff f 1).2 fun a => (hfg a).2)
  rw [← hu]
  exact s.doubleTri_edge w (by simp [glueEdge, halfCell, e]) u

/-- A side of a triangle at a slit in the half of a gap there. -/
theorem doubleTri_side (j : Fin s.size) (b b' e : Bool) {m : ℕ} {f g : Fin (m + 1) → Fin 3}
    (u : Fin (m + 1) → Fin 2)
    (hf : ∀ a, f a = (bif b then (bif b' then 0 else 1) else (bif b' then 1 else 2) :
      Fin 3).succAbove (u a))
    (hg : ∀ a, g a = (bif b then 0 else 2 : Fin 3).succAbove (u a)) :
    s.doubleTri w ((j, .inl b), e) (stdSimplex.map f stdSimplex.barycenter) =
      s.doubleTri w (s.halfCell (j, b', e)) (stdSimplex.map g stdSimplex.barycenter) := by
  obtain rfl : f = (bif b then (bif b' then 0 else 1) else (bif b' then 1 else 2) :
    Fin 3).succAbove ∘ u := funext hf
  obtain rfl : g = (bif b then 0 else 2 : Fin 3).succAbove ∘ u := funext hg
  rw [← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]
  exact s.doubleTri_edge w (by cases b <;> cases b' <;> rfl) _

/-- A side on the inner end as a point of the surface and a height. -/
theorem coe_innerSide (d : s.Cell × Bool) (l : Fin 3) :
    (s.innerSide w d l).1 =
      (s.doubleTri w d (stdSimplex.map l.succAbove stdSimplex.barycenter), 0) :=
  rfl

/-- A middle on the inner end as a point of the surface and a height. -/
theorem coe_innerMiddle (d : s.Cell × Bool) :
    (s.innerMiddle w d).1 =
      (s.doubleTri w d (stdSimplex.map id stdSimplex.barycenter), 0) := by
  rw [stdSimplex.map_id_apply]
  rfl

/-- **The middles in the tetrahedron of a half at the bottom.** -/
theorem centres_halfCorner_false (h : s.Half) :
    let T := (s.doublePattern w).collarSystem id
    let t := s.cornerNumber w (s.halfCorner w h false)
    T.edgeCentre t 0 1 = s.edgePoint w (.inl false) ∧
      T.edgeCentre t 0 2 = s.edgePoint w (.inr (.inl (h, false))) ∧
      T.edgeCentre t 1 2 = s.innerSide w (s.halfCell h) 2 ∧
      T.edgeCentre t 2 3 = s.innerSide w (s.halfCell h) 0 ∧
      T.edgeCentre t 1 3 = s.innerSide w (s.halfCell h) 1 ∧
      T.edgeCentre t 0 3 = s.edgePoint w (.inr (.inr (s.gapSideOf h, false))) ∧
      T.faceCentre t 0 = s.innerMiddle w (s.halfCell h) ∧
      T.faceCentre t 1 = s.facePoint w (.inl (s.halfCell h)) ∧
      T.faceCentre t 2 = s.facePoint w (.inr (.inr (.inr (s.gapSideOf h, false)))) ∧
      T.faceCentre t 3 = s.facePoint w (.inr (.inr (.inl (h, false)))) := by
  obtain ⟨j, b, e⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine Subtype.ext ?_
  all_goals simp only [edgePoint, facePoint, edgeCentre, faceCentre, cell_halfCorner,
    coe_innerSide, coe_innerMiddle, edgeMiddle, faceMiddle, stdSimplex.map_comp_apply, cond_false]
  all_goals refine Prod.ext ?_ (by simp [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove])
  · exact s.doubleTri_pole w (p := 0) (by decide) _ _ (by decide) (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_gapHalf w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_gapHalf w _ (by decide)

/-- **The middles in the tetrahedron of a half at the top.** -/
theorem centres_halfCorner_true (h : s.Half) :
    let T := (s.doublePattern w).collarSystem id
    let t := s.cornerNumber w (s.halfCorner w h true)
    T.edgeCentre t 0 1 = s.edgePoint w (.inr (.inl (h, false))) ∧
      T.edgeCentre t 0 2 = s.edgePoint w (.inr (.inr (s.gapSideOf h, false))) ∧
      T.edgeCentre t 1 2 = s.innerSide w (s.halfCell h) 0 ∧
      T.edgeCentre t 2 3 = s.edgePoint w (.inl true) ∧
      T.edgeCentre t 1 3 = s.edgePoint w (.inr (.inl (h, true))) ∧
      T.edgeCentre t 0 3 = s.edgePoint w (.inr (.inr (s.gapSideOf h, true))) ∧
      T.faceCentre t 0 = s.facePoint w (.inr (.inr (.inl (h, true)))) ∧
      T.faceCentre t 1 = s.facePoint w (.inr (.inr (.inr (s.gapSideOf h, true)))) ∧
      T.faceCentre t 2 = s.facePoint w (.inr (.inl h)) ∧
      T.faceCentre t 3 = s.facePoint w (.inl (s.halfCell h)) := by
  obtain ⟨j, b, e⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine Subtype.ext ?_
  all_goals simp only [edgePoint, facePoint, edgeCentre, faceCentre, cell_halfCorner,
    coe_innerSide, edgeMiddle, faceMiddle, stdSimplex.map_comp_apply, cond_true, cond_false]
  all_goals refine Prod.ext ?_ (by simp [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove])
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_gapHalf w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_pole w (p := 2) (by decide) _ _ (by decide) (by decide)
  · exact s.doubleTri_gapHalf w _ (by decide)
  · exact s.doubleTri_gapHalf w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)

/-- **The middles in the tetrahedron of a triangle at a slit, at the bottom.** -/
theorem centres_slitCorner_false (j : Fin s.size) (e : Bool) :
    let T := (s.doublePattern w).collarSystem id
    let t := s.cornerNumber w (s.slitCorner w j false e)
    T.edgeCentre t 0 1 = s.edgePoint w (.inl false) ∧
      T.edgeCentre t 0 2 = s.edgePoint w (.inr (.inl ((j, false, e), false))) ∧
      T.edgeCentre t 1 2 = s.innerSide w ((j, .inl false), e) 2 ∧
      T.edgeCentre t 2 3 = s.innerSide w ((j, .inl false), e) 0 ∧
      T.edgeCentre t 1 3 = s.innerSide w ((j, .inl false), e) 1 ∧
      T.edgeCentre t 0 3 = s.edgePoint w (.inr (.inl ((j, true, e), false))) ∧
      T.faceCentre t 0 = s.innerMiddle w ((j, .inl false), e) ∧
      T.faceCentre t 1 = s.facePoint w (.inl ((j, .inl false), e)) ∧
      T.faceCentre t 2 = s.facePoint w (.inr (.inr (.inl ((j, true, e), false)))) ∧
      T.faceCentre t 3 = s.facePoint w (.inr (.inr (.inl ((j, false, e), false)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine Subtype.ext ?_
  all_goals simp only [edgePoint, facePoint, edgeCentre, faceCentre, cell_halfCorner,
    cell_slitCorner, coe_innerSide, coe_innerMiddle, edgeMiddle, faceMiddle,
    stdSimplex.map_comp_apply, cond_false]
  all_goals refine Prod.ext ?_ (by simp [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove])
  · exact (s.doubleTri_side w j false true e (g := fun _ => 0) (fun _ => 0) (by decide)
      (by decide)).trans (s.doubleTri_pole w (p := 0) (by decide) _ _ (by decide) (by decide))
  · exact s.doubleTri_side w j false false e ![0, 1] (by decide) (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_side w j false true e ![0, 1] (by decide) (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_side w j false true e ![0, 0, 1] (by decide) (by decide)
  · exact s.doubleTri_side w j false false e ![0, 0, 1] (by decide) (by decide)

/-- **The middles in the tetrahedron of a triangle at a slit, at the top.** -/
theorem centres_slitCorner_true (j : Fin s.size) (e : Bool) :
    let T := (s.doublePattern w).collarSystem id
    let t := s.cornerNumber w (s.slitCorner w j true e)
    T.edgeCentre t 0 1 = s.innerSide w ((j, .inl true), e) 2 ∧
      T.edgeCentre t 0 2 = s.innerSide w ((j, .inl true), e) 1 ∧
      T.edgeCentre t 1 2 = s.innerSide w ((j, .inl true), e) 0 ∧
      T.edgeCentre t 2 3 = s.edgePoint w (.inl true) ∧
      T.edgeCentre t 1 3 = s.edgePoint w (.inr (.inl ((j, true, e), true))) ∧
      T.edgeCentre t 0 3 = s.edgePoint w (.inr (.inl ((j, false, e), true))) ∧
      T.faceCentre t 0 = s.facePoint w (.inr (.inr (.inl ((j, true, e), true)))) ∧
      T.faceCentre t 1 = s.facePoint w (.inr (.inr (.inl ((j, false, e), true)))) ∧
      T.faceCentre t 2 = s.facePoint w (.inl ((j, .inl true), e)) ∧
      T.faceCentre t 3 = s.innerMiddle w ((j, .inl true), e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine Subtype.ext ?_
  all_goals simp only [edgePoint, facePoint, edgeCentre, faceCentre, cell_halfCorner,
    cell_slitCorner, coe_innerSide, coe_innerMiddle, edgeMiddle, faceMiddle,
    stdSimplex.map_comp_apply, cond_true]
  all_goals refine Prod.ext ?_ (by simp [FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two,
    Fin.sum_univ_three, barycenter_coe, Fin.succAbove])
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact s.doubleTri_congr w _ (by decide)
  · exact (s.doubleTri_side w j true true e (g := fun _ => 2) (fun _ => 1) (by decide)
      (by decide)).trans (s.doubleTri_pole w (p := 2) (by decide) _ _ (by decide) (by decide))
  · exact s.doubleTri_side w j true true e ![0, 1] (by decide) (by decide)
  · exact s.doubleTri_side w j true false e ![0, 1] (by decide) (by decide)
  · exact s.doubleTri_side w j true true e ![0, 1, 1] (by decide) (by decide)
  · exact s.doubleTri_side w j true false e ![0, 1, 1] (by decide) (by decide)
  · exact s.doubleTri_congr w _ (by decide)

/-- **Every tetrahedron is at a corner of a half of a gap or of a triangle at a slit.** -/
theorem exists_cornerNumber_eq (t : Fin ((s.doublePattern w).collarSystem id).card) :
    (∃ h v, s.cornerNumber w (s.halfCorner w h v) = t) ∨
      ∃ j b e, s.cornerNumber w (s.slitCorner w j b e) = t := by
  obtain ⟨⟨⟨v, i, k⟩, hk⟩, rfl⟩ := (s.doublePattern w).cornerIndex.surjective t
  obtain ⟨⟨⟨j, b | b⟩, e⟩, rfl⟩ := s.doubleIndex.surjective i
  · obtain rfl : b = v := by
      cases b <;> cases v <;> simp [doublePattern, cellCorner] at hk ⊢
    exact Or.inr ⟨j, b, e, congrArg _ (Pattern.corner_ext _ rfl rfl)⟩
  · exact Or.inl ⟨(j, b, e), v, congrArg _ (Pattern.corner_ext _ rfl rfl)⟩

theorem edgePoint_injective : Injective (s.edgePoint w) := by
  intro x y e
  have hk := congrArg (s.weights w) e
  simp only [weights_edgePoint] at hk
  have hx := congrArg (fun p : (s.doublePattern w).Space => p.1.1) e
  rcases x with (_ | _) | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    rcases y with (_ | _) | ⟨h', (_ | _)⟩ | ⟨g', (_ | _)⟩ <;> norm_num at hk
  all_goals try rfl
  all_goals simp only [edgePoint, edgeCentre, cell_halfCorner, edgeMiddle,
    stdSimplex.map_comp_apply, cond_true, cond_false] at hx
  · rw [s.half_eq_of_doubleTri_eq w (p := 2) (by decide) (by decide) hx]
  · rw [s.half_eq_of_doubleTri_eq w (p := 0) (by decide) (by decide) hx]
  all_goals
    have := s.gapSideOf_eq_of_doubleTri_eq w (by decide) hx
    rw [gapSideOf_gapHalf, gapSideOf_gapHalf] at this
    rw [this]

theorem facePoint_injective : Injective (s.facePoint w) := by
  intro x y e
  have hk := congrArg (s.weights w) e
  simp only [weights_facePoint] at hk
  have hx := congrArg (fun p : (s.doublePattern w).Space => p.1.1) e
  rcases x with ⟨⟨j, (_ | _) | b⟩, c⟩ | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    rcases y with ⟨⟨j', (_ | _) | b'⟩, c'⟩ | h' | ⟨h', (_ | _)⟩ | ⟨g', (_ | _)⟩ <;>
    norm_num [cellCorner] at hk
  all_goals simp only [facePoint, faceCentre, cell_halfCorner, cell_slitCorner, faceMiddle,
    stdSimplex.map_comp_apply, cond_true, cond_false] at hx
  iterate 4
    have hd := congrArg Prod.fst
      (s.eq_of_doubleTri_eq_of_pos w (map_barycenter_pos (by decide)) hx)
    simp_all [halfCell, Prod.ext_iff]
  · rw [s.half_eq_of_doubleTri_eq w (p := 2) (by decide) (by decide) hx]
  · rw [s.half_eq_of_doubleTri_eq w (p := 0) (by decide) (by decide) hx]
  all_goals
    have := s.gapSideOf_eq_of_doubleTri_eq w (by decide) hx
    rw [gapSideOf_gapHalf, gapSideOf_gapHalf] at this
    rw [this]

/-- The named middles are not on the inner end. -/
theorem edgePoint_notMem_inner (x : s.EdgeName) :
    s.edgePoint w x ∉ range (s.doublePattern w).inner := by
  rintro ⟨z, hz⟩
  have := congrArg (fun p => (s.weights w p).1) hz
  rcases x with (_ | _) | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    simp only [weights_edgePoint] at this <;> norm_num [weights, Pattern.inner] at this

/-- The named middles of faces are not on the inner end. -/
theorem facePoint_notMem_inner (x : s.FaceName) :
    s.facePoint w x ∉ range (s.doublePattern w).inner := by
  rintro ⟨z, hz⟩
  have := congrArg (fun p => (s.weights w p).1) hz
  rcases x with d | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
    simp only [weights_facePoint] at this <;> norm_num [weights, Pattern.inner] at this

/-- **The middles of the edges of the collar.** -/
theorem mem_edgeCentres_iff (p : (s.doublePattern w).Space) :
    p ∈ ((s.doublePattern w).collarSystem id).edgeCentres ↔
      (∃ x, s.edgePoint w x = p) ∨ ∃ d l, s.innerSide w d l = p := by
  constructor
  · intro hp
    obtain ⟨t, a, b, hab, rfl⟩ := TetraSystem.mem_edgeCentres _ |>.1 hp
    have six : (a, b) = (0, 1) ∨ (a, b) = (0, 2) ∨ (a, b) = (1, 2) ∨ (a, b) = (2, 3) ∨
        (a, b) = (1, 3) ∨ (a, b) = (0, 3) := by
      clear hp
      revert hab
      revert a b
      decide
    rcases s.exists_cornerNumber_eq w t with ⟨h, (_ | _), rfl⟩ | ⟨j, (_ | _), e', rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s.centres_halfCorner_false w h
      rcases six with e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [Or.inl ⟨_, h1.symm⟩, Or.inl ⟨_, h2.symm⟩, Or.inr ⟨_, _, h3.symm⟩,
        Or.inr ⟨_, _, h4.symm⟩, Or.inr ⟨_, _, h5.symm⟩, Or.inl ⟨_, h6.symm⟩]
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s.centres_halfCorner_true w h
      rcases six with e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [Or.inl ⟨_, h1.symm⟩, Or.inl ⟨_, h2.symm⟩, Or.inr ⟨_, _, h3.symm⟩,
        Or.inl ⟨_, h4.symm⟩, Or.inl ⟨_, h5.symm⟩, Or.inl ⟨_, h6.symm⟩]
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s.centres_slitCorner_false w j e'
      rcases six with e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [Or.inl ⟨_, h1.symm⟩, Or.inl ⟨_, h2.symm⟩, Or.inr ⟨_, _, h3.symm⟩,
        Or.inr ⟨_, _, h4.symm⟩, Or.inr ⟨_, _, h5.symm⟩, Or.inl ⟨_, h6.symm⟩]
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s.centres_slitCorner_true w j e'
      rcases six with e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [Or.inr ⟨_, _, h1.symm⟩, Or.inr ⟨_, _, h2.symm⟩, Or.inr ⟨_, _, h3.symm⟩,
        Or.inl ⟨_, h4.symm⟩, Or.inl ⟨_, h5.symm⟩, Or.inl ⟨_, h6.symm⟩]
  · rintro (⟨x, rfl⟩ | ⟨d, l, rfl⟩)
    · rw [TetraSystem.mem_edgeCentres]
      rcases x with (_ | _) | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;> simp only [edgePoint, cond] <;>
        refine ⟨_, _, _, ?_, rfl⟩ <;> decide
    · let F := (s.doublePattern w).innerFace id (s.doubleIndex d)
      refine TetraSystem.mem_edgeCentres _ |>.2 ⟨F.1, F.2.succAbove (l.succAbove 0),
        F.2.succAbove (l.succAbove 1),
        Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide)), ?_⟩
      have h := (s.doublePattern w).cell_innerFace id (s.doubleIndex d)
        (stdSimplex.map l.succAbove stdSimplex.barycenter)
      rw [s.doublePattern_tri w d] at h
      refine Eq.trans ?_ h
      refine congrArg (((s.doublePattern w).collarSystem id).cell F.1) ?_
      rw [← TetraSystem.map_edgeMiddle, ← TetraSystem.map_edgeMiddle, edgeMiddle]
      exact congrArg (fun g => stdSimplex.map F.2.succAbove (stdSimplex.map l.succAbove g))
        ((congrArg (fun g => stdSimplex.map g stdSimplex.barycenter)
          (funext fun a => by fin_cases a <;> rfl)).trans (stdSimplex.map_id_apply _))

/-- **The middles of the faces of the collar.** -/
theorem mem_faceCentres_iff (p : (s.doublePattern w).Space) :
    p ∈ ((s.doublePattern w).collarSystem id).faceCentres ↔
      (∃ x, s.facePoint w x = p) ∨ ∃ d, s.innerMiddle w d = p := by
  constructor
  · intro hp
    obtain ⟨t, a, rfl⟩ := TetraSystem.mem_faceCentres _ |>.1 hp
    have four : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
      clear hp
      revert a
      decide
    rcases s.exists_cornerNumber_eq w t with ⟨h, (_ | _), rfl⟩ | ⟨j, (_ | _), e', rfl⟩
    · obtain ⟨-, -, -, -, -, -, f0, f1, f2, f3⟩ := s.centres_halfCorner_false w h
      rcases four with rfl | rfl | rfl | rfl
      exacts [Or.inr ⟨_, f0.symm⟩, Or.inl ⟨_, f1.symm⟩, Or.inl ⟨_, f2.symm⟩, Or.inl ⟨_, f3.symm⟩]
    · obtain ⟨-, -, -, -, -, -, f0, f1, f2, f3⟩ := s.centres_halfCorner_true w h
      rcases four with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨_, f0.symm⟩, Or.inl ⟨_, f1.symm⟩, Or.inl ⟨_, f2.symm⟩, Or.inl ⟨_, f3.symm⟩]
    · obtain ⟨-, -, -, -, -, -, f0, f1, f2, f3⟩ := s.centres_slitCorner_false w j e'
      rcases four with rfl | rfl | rfl | rfl
      exacts [Or.inr ⟨_, f0.symm⟩, Or.inl ⟨_, f1.symm⟩, Or.inl ⟨_, f2.symm⟩, Or.inl ⟨_, f3.symm⟩]
    · obtain ⟨-, -, -, -, -, -, f0, f1, f2, f3⟩ := s.centres_slitCorner_true w j e'
      rcases four with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨_, f0.symm⟩, Or.inl ⟨_, f1.symm⟩, Or.inl ⟨_, f2.symm⟩, Or.inr ⟨_, f3.symm⟩]
  · rintro (⟨x, rfl⟩ | ⟨d, rfl⟩)
    · rw [TetraSystem.mem_faceCentres]
      rcases x with ⟨⟨j, (_ | _) | b⟩, e⟩ | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
        simp only [facePoint, cond] <;> exact ⟨_, _, rfl⟩
    · let F := (s.doublePattern w).innerFace id (s.doubleIndex d)
      refine TetraSystem.mem_faceCentres _ |>.2 ⟨F.1, F.2, ?_⟩
      have h := (s.doublePattern w).cell_innerFace id (s.doubleIndex d) stdSimplex.barycenter
      rw [s.doublePattern_tri w d] at h
      exact h

/-- The collar has two vertices more than the double. -/
theorem card_vertexPoints_notMem_inner :
    ((((s.doublePattern w).collarSystem id).vertexPoints : Set (s.doublePattern w).Space) \
      range (s.doublePattern w).inner).ncard = 2 := by
  let T := (s.doublePattern w).collarSystem id
  let h₀ : s.Half := (⟨0, s.size_pos⟩, false, true)
  let A := T.cell (s.cornerNumber w (s.halfCorner w h₀ false)) (stdSimplex.vertex 0)
  let B := T.cell (s.cornerNumber w (s.halfCorner w h₀ true)) (stdSimplex.vertex 3)
  have hv : ∀ {n : ℕ} (i : Fin n), stdSimplex.vertex (S := ℝ) i =
      stdSimplex.map (fun _ : Fin 1 => i) stdSimplex.barycenter := fun {n} i => by
    rw [show stdSimplex.barycenter = stdSimplex.vertex (S := ℝ) (0 : Fin 1) from
      Subsingleton.elim _ _, stdSimplex.map_vertex]
  have key : (T.vertexPoints : Set (s.doublePattern w).Space) \
      range (s.doublePattern w).inner = {A, B} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro p ⟨hp, hr⟩
      obtain ⟨t, i, rfl⟩ := (TetraSystem.mem_vertexPoints _).1 hp
      have inn : (T.cell t (stdSimplex.vertex i)).1.2 ≠ 0 := fun e =>
        hr ⟨(T.cell t (stdSimplex.vertex i)).1.1, Subtype.ext (Prod.ext rfl e.symm)⟩
      rcases s.exists_cornerNumber_eq w t with ⟨h, (_ | _), rfl⟩ | ⟨j, (_ | _), e, rfl⟩ <;>
        fin_cases i <;>
        simp [T, cell_halfCorner, cell_slitCorner, stdSimplex.vertex_coe] at inn
      all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      · exact Or.inl (Subtype.ext (by
          simp only [T, A, cell_halfCorner, cond_false, hv, stdSimplex.map_comp_apply]
          exact Prod.ext (s.doubleTri_pole w (p := 0) (by decide) _ _ (by decide) (by decide))
            rfl))
      · exact Or.inl (Subtype.ext (by
          simp only [T, A, cell_halfCorner, cond_false, cond_true, hv, stdSimplex.map_comp_apply]
          exact Prod.ext (s.doubleTri_pole w (p := 0) (by decide) _ _ (by decide) (by decide))
            (by simp [FieldTheoryResults.Orbifold.map_coord])))
      · exact Or.inr (Subtype.ext (by
          simp only [T, B, cell_halfCorner, cond_true, hv, stdSimplex.map_comp_apply]
          exact Prod.ext (s.doubleTri_pole w (p := 2) (by decide) _ _ (by decide) (by decide))
            rfl))
      · exact Or.inl (Subtype.ext (by
          simp only [T, A, cell_halfCorner, cell_slitCorner, cond_false, hv,
            stdSimplex.map_comp_apply]
          exact Prod.ext ((s.doubleTri_side w j false true e (g := fun _ => 0) (fun _ => 0)
            (by decide) (by decide)).trans
              (s.doubleTri_pole w (p := 0) (by decide) _ _ (by decide) (by decide))) rfl))
      · exact Or.inr (Subtype.ext (by
          simp only [T, B, cell_halfCorner, cell_slitCorner, cond_true, hv,
            stdSimplex.map_comp_apply]
          exact Prod.ext ((s.doubleTri_side w j true true e (g := fun _ => 2) (fun _ => 1)
            (by decide) (by decide)).trans
              (s.doubleTri_pole w (p := 2) (by decide) _ _ (by decide) (by decide)))
            (by simp [FieldTheoryResults.Orbifold.map_coord])))
    · rintro p (rfl | rfl)
      all_goals
        refine ⟨(TetraSystem.mem_vertexPoints _).2 ⟨_, _, rfl⟩, fun ⟨z, hz⟩ => ?_⟩
        have := congrArg (fun p : (s.doublePattern w).Space => p.1.2) hz
        simp [T, A, B, cell_halfCorner, Pattern.inner, stdSimplex.vertex_coe] at this
  rw [key, Set.ncard_pair]
  intro e
  have := congrArg (fun p => (s.weights w p).2.1) e
  simp [T, A, B, h₀, weights, cell_halfCorner, weight_doubleTri, cellCorner,
    stdSimplex.map_vertex, stdSimplex.vertex_coe, FieldTheoryResults.Orbifold.predAbove_apply] at this

open DefectTQFT.SurgeryHQFT in
/-- **The tetrahedron over a half of a gap**, at the bottom or the top. -/
theorem cellWeight_halfCorner {k J I₀ : Type*} (gp gn : StateSum.TetWeights k J I₀)
    (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀) (h : s.Half)
    (v : Bool) :
    cellWeight ((s.doublePattern w).collarSystem id) gp gn
        (s.cornerNumber w (s.halfCorner w h v)) χ σ =
      bif v then
        (bif h.2.1 != h.2.2 then gn else gp)
          (χ (s.edgePoint w (.inr (.inl (h, false)))))
          (χ (s.edgePoint w (.inr (.inr (s.gapSideOf h, false)))))
          (χ (s.innerSide w (s.halfCell h) 0)) (χ (s.edgePoint w (.inl true)))
          (χ (s.edgePoint w (.inr (.inl (h, true)))))
          (χ (s.edgePoint w (.inr (.inr (s.gapSideOf h, true)))))
          (σ (s.facePoint w (.inr (.inr (.inl (h, true))))))
          (σ (s.facePoint w (.inr (.inr (.inr (s.gapSideOf h, true))))))
          (σ (s.facePoint w (.inr (.inl h)))) (σ (s.facePoint w (.inl (s.halfCell h))))
      else
        (bif h.2.1 != h.2.2 then gp else gn)
          (χ (s.edgePoint w (.inl false))) (χ (s.edgePoint w (.inr (.inl (h, false)))))
          (χ (s.innerSide w (s.halfCell h) 2)) (χ (s.innerSide w (s.halfCell h) 0))
          (χ (s.innerSide w (s.halfCell h) 1))
          (χ (s.edgePoint w (.inr (.inr (s.gapSideOf h, false)))))
          (σ (s.innerMiddle w (s.halfCell h))) (σ (s.facePoint w (.inl (s.halfCell h))))
          (σ (s.facePoint w (.inr (.inr (.inr (s.gapSideOf h, false))))))
          (σ (s.facePoint w (.inr (.inr (.inl (h, false)))))) := by
  unfold DefectTQFT.SurgeryHQFT.cellWeight
  have hs : ((s.doublePattern w).collarSystem id).positive
      (s.cornerNumber w (s.halfCorner w h v)) = ((h.2.1 != h.2.2) != v) := by
    show (s.doublePattern w).cornerSign id ((s.doublePattern w).cornerIndex.symm
      ((s.doublePattern w).cornerIndex _)) = _
    rw [Equiv.symm_apply_apply, Pattern.cornerSign]
    show (!((s.doublePattern w).positive (s.doubleIndex (s.halfCell h)) == _)) = _
    rw [s.doublePattern_positive w (s.halfCell h)]
    obtain ⟨j, b, e⟩ := h
    cases v <;> cases b <;> cases e <;>
      simp [Pattern.fresh, halfCorner, FieldTheoryResults.Orbifold.freshPosition, cellPositive]
  rw [hs]
  cases v
  · obtain ⟨h1, h2, h3, h4, h5, h6, f0, f1, f2, f3⟩ := s.centres_halfCorner_false w h
    simp only [h1, h2, h3, h4, h5, h6, f0, f1, f2, f3, cond_false, Bool.bne_false]
    cases h.2.1 != h.2.2 <;> rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, f0, f1, f2, f3⟩ := s.centres_halfCorner_true w h
    simp only [h1, h2, h3, h4, h5, h6, f0, f1, f2, f3, cond_true, Bool.bne_true]
    cases h.2.1 != h.2.2 <;> rfl

open DefectTQFT.SurgeryHQFT in
/-- **The tetrahedron over a triangle at a slit**, at the bottom or the top. -/
theorem cellWeight_slitCorner {k J I₀ : Type*} (gp gn : StateSum.TetWeights k J I₀)
    (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀) (j : Fin s.size)
    (b e : Bool) :
    cellWeight ((s.doublePattern w).collarSystem id) gp gn
        (s.cornerNumber w (s.slitCorner w j b e)) χ σ =
      bif b then
        (bif e then gn else gp)
          (χ (s.innerSide w ((j, .inl b), e) 2)) (χ (s.innerSide w ((j, .inl b), e) 1))
          (χ (s.innerSide w ((j, .inl b), e) 0)) (χ (s.edgePoint w (.inl true)))
          (χ (s.edgePoint w (.inr (.inl ((j, true, e), true)))))
          (χ (s.edgePoint w (.inr (.inl ((j, false, e), true)))))
          (σ (s.facePoint w (.inr (.inr (.inl ((j, true, e), true))))))
          (σ (s.facePoint w (.inr (.inr (.inl ((j, false, e), true))))))
          (σ (s.facePoint w (.inl ((j, .inl b), e)))) (σ (s.innerMiddle w ((j, .inl b), e)))
      else
        (bif e then gn else gp)
          (χ (s.edgePoint w (.inl false)))
          (χ (s.edgePoint w (.inr (.inl ((j, false, e), false)))))
          (χ (s.innerSide w ((j, .inl b), e) 2)) (χ (s.innerSide w ((j, .inl b), e) 0))
          (χ (s.innerSide w ((j, .inl b), e) 1))
          (χ (s.edgePoint w (.inr (.inl ((j, true, e), false)))))
          (σ (s.innerMiddle w ((j, .inl b), e))) (σ (s.facePoint w (.inl ((j, .inl b), e))))
          (σ (s.facePoint w (.inr (.inr (.inl ((j, true, e), false))))))
          (σ (s.facePoint w (.inr (.inr (.inl ((j, false, e), false)))))) := by
  unfold DefectTQFT.SurgeryHQFT.cellWeight
  have hs : ((s.doublePattern w).collarSystem id).positive
      (s.cornerNumber w (s.slitCorner w j b e)) = !e := by
    show (s.doublePattern w).cornerSign id ((s.doublePattern w).cornerIndex.symm
      ((s.doublePattern w).cornerIndex _)) = _
    rw [Equiv.symm_apply_apply, Pattern.cornerSign]
    show (!((s.doublePattern w).positive (s.doubleIndex ((j, .inl b), e)) == _)) = _
    rw [s.doublePattern_positive w ((j, .inl b), e)]
    cases b <;> cases e <;>
      simp [Pattern.fresh, slitCorner, FieldTheoryResults.Orbifold.freshPosition, cellPositive]
  rw [hs]
  cases b
  · obtain ⟨h1, h2, h3, h4, h5, h6, f0, f1, f2, f3⟩ := s.centres_slitCorner_false w j e
    simp only [h1, h2, h3, h4, h5, h6, f0, f1, f2, f3, cond_false]
    cases e <;> rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, f0, f1, f2, f3⟩ := s.centres_slitCorner_true w j e
    simp only [h1, h2, h3, h4, h5, h6, f0, f1, f2, f3, cond_true]
    cases e <;> rfl

/-- The tetrahedra of the collar. -/
def cornerEquiv : (s.Half × Bool) ⊕ (Fin s.size × Bool × Bool) ≃
    Fin ((s.doublePattern w).collarSystem id).card :=
  Equiv.ofBijective (Sum.elim (fun x => s.cornerNumber w (s.halfCorner w x.1 x.2))
    fun x => s.cornerNumber w (s.slitCorner w x.1 x.2.1 x.2.2)) <| by
  constructor
  · rintro (⟨⟨j, b, c⟩, v⟩ | ⟨j, b, c⟩) (⟨⟨j', b', c'⟩, v'⟩ | ⟨j', b', c'⟩) he <;>
      have hc := (s.doublePattern w).cornerIndex.injective he <;>
      have hv := congrArg (fun c : (s.doublePattern w).Corner => c.1.1) hc <;>
      have hd := congrArg (fun c : (s.doublePattern w).Corner => s.doubleIndex.symm c.1.2.1) hc <;>
      simp [halfCorner, slitCorner, halfCell, doublePattern] at hv hd <;> simp [hv, hd]
  · intro t
    rcases s.exists_cornerNumber_eq w t with ⟨h, v, rfl⟩ | ⟨j, b, e, rfl⟩
    exacts [⟨.inl (h, v), rfl⟩, ⟨.inr (j, b, e), rfl⟩]

/-- **The degree of an edge over a side at the bottom or the top**: that of the side on the inner
end by that of the side to the private vertex. -/
theorem colourDeg_edgePoint {G : Type*} [Group G]
    (ρ : DefectTQFT.SurgeryHQFT.PathDegree (s.doublePattern w).Space G) (h : s.Half) :
    let d := DefectTQFT.SurgeryHQFT.colourDeg ρ ((s.doublePattern w).collarSystem id)
    d (s.edgePoint w (.inr (.inl (h, false)))) =
        d (s.innerSide w (s.halfCell h) 2) * d (s.edgePoint w (.inl false)) ∧
      d (s.edgePoint w (.inr (.inl (h, true)))) =
        d (s.edgePoint w (.inl true)) * d (s.innerSide w (s.halfCell h) 0) ∧
      d (s.edgePoint w (.inr (.inr (s.gapSideOf h, false)))) =
        d (s.innerSide w (s.halfCell h) 1) * d (s.edgePoint w (.inl false)) ∧
      d (s.edgePoint w (.inr (.inr (s.gapSideOf h, true)))) =
        d (s.edgePoint w (.inl true)) *
          d (s.edgePoint w (.inr (.inr (s.gapSideOf h, false)))) := by
  have hT := (s.doublePattern w).isGlued_collarSystem id
  obtain ⟨f₁, f₂, f₃, -, f₅, f₆, -⟩ := s.centres_halfCorner_false w h
  obtain ⟨-, t₂, t₃, t₄, t₅, t₆, -⟩ := s.centres_halfCorner_true w h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [← f₁, ← f₂, ← f₃]
    iterate 3 rw [DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre ρ _ hT (by decide)]
    exact ρ.deg_edge_trans _ _ _ _ _
  · simp only [← t₃, ← t₄, ← t₅]
    iterate 3 rw [DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre ρ _ hT (by decide)]
    exact ρ.deg_edge_trans _ _ _ _ _
  · simp only [← f₁, ← f₅, ← f₆]
    iterate 3 rw [DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre ρ _ hT (by decide)]
    exact ρ.deg_edge_trans _ _ _ _ _
  · simp only [← t₂, ← t₄, ← t₆]
    iterate 3 rw [DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre ρ _ hT (by decide)]
    exact ρ.deg_edge_trans _ _ _ _ _

end Segment

end FieldTheoryResults.PinchCollar

end
