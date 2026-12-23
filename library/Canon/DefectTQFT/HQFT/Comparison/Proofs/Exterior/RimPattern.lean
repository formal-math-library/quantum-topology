/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.DoublePattern
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSystem
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces

/-!
# The triangles on the boxes of a graph make a closed pattern

Each coupon gives two copies of the standard segment, glued along the edge of the rectangle as in
the double of the segment.  The sides of a slit of the copy towards the inputs go onto those of
the copy towards the outputs at the other end of the arc.  Nothing else is identified, and so the
triangles make a closed pattern on the frontier of the thickened graph.

## Main definitions

* `FieldTheoryResults.CutExterior.SheetCell`, `sheetPoint`: the triangles and their points.
* `FieldTheoryResults.CutExterior.sheetMate`: the gluing of their edges.

## Main results

* `FieldTheoryResults.CutExterior.exists_isClosedPattern_rim`: they make a closed pattern.
-/

open Set Function Complex FieldTheoryResults.SurgeryHQFT
open Relation (EqvGen)
open HQFTExterior (graphBody)
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The triangles on the boxes: a cell of a coupon in a copy, `false` towards the inputs. -/
abbrev SheetCell : Type :=
  Σ c : Fin Γ.coupons, (wholeSegment (Γ.size_pos c)).Cell × Bool

/-- A cell as a triangle of the standard segment. -/
def cellStd {r : ℕ} (hr : 0 < r) (d : (wholeSegment hr).Cell) : segmentTriangles r 0 r :=
  ⟨number r ((wholeSegment hr).index d), (wholeSegment hr).index_mem d⟩

/-- The place on the page of a point of a cell. -/
def sheetPlace (x : SheetCell Γ) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  stdFace (Γ.size_pos x.1) (cellStd (Γ.size_pos x.1) x.2.1) q

/-- The point on the boxes of a point of a cell. -/
def sheetPoint (x : SheetCell Γ) (q : stdSimplex ℝ (Fin 3)) : W.W :=
  rimPoint Γ x.1 x.2.2 (sheetPlace Γ x q)

/-- The cell at the other end of the arc of a slot. -/
def slitPartner : SheetCell Γ → SheetCell Γ
  | ⟨c, (j, κ), e⟩ =>
    let a : Γ.Arc := cond e (Γ.perm.symm ⟨c, j⟩) (Γ.perm ⟨c, j⟩)
    ⟨a.1, (a.2, κ), !e⟩

/-- The edge glued to an edge. -/
def sheetMate (a : SheetCell Γ × Fin 3) : SheetCell Γ × Fin 3 :=
  (((wholeSegment (Γ.size_pos a.1.1)).glueEdge a.1.2 a.2).map fun y => (⟨a.1.1, y.1⟩, y.2)).getD
    (slitPartner Γ a.1, a.2)

/-- Two triangles glued along an edge, as points. -/
def SheetStep (z z' : SheetCell Γ × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k u, z.2 = stdSimplex.map (Fin.succAbove k) u ∧
    z' = ((sheetMate Γ (z.1, k)).1, stdSimplex.map (sheetMate Γ (z.1, k)).2.succAbove u)

/-- The edges without a partner in the double are the sides of the slits. -/
theorem glueEdge_eq_none_iff {r : ℕ} (hr : 0 < r) (d : (wholeSegment hr).Cell × Bool)
    (p : Fin 3) : (wholeSegment hr).glueEdge d p = none ↔
      ∃ κ, d.1.2 = .inl κ ∧ p = slitCorner κ := by
  rcases d with ⟨⟨j, (_ | _) | b⟩, e⟩ <;> fin_cases p <;>
    simp [Segment.glueEdge, slitCorner]

/-- The mate of an edge glued in the double. -/
theorem sheetMate_of_some {x : SheetCell Γ} {p : Fin 3}
    {y : ((wholeSegment (Γ.size_pos x.1)).Cell × Bool) × Fin 3}
    (h : (wholeSegment (Γ.size_pos x.1)).glueEdge x.2 p = some y) :
    sheetMate Γ (x, p) = (⟨x.1, y.1⟩, y.2) := by
  simp [sheetMate, h]

/-- The mate of a side of a slit. -/
theorem sheetMate_of_none {x : SheetCell Γ} {p : Fin 3}
    (h : (wholeSegment (Γ.size_pos x.1)).glueEdge x.2 p = none) :
    sheetMate Γ (x, p) = (slitPartner Γ x, p) := by
  simp [sheetMate, h]

/-- The other end of the other end is the cell. -/
theorem slitPartner_slitPartner (x : SheetCell Γ) : slitPartner Γ (slitPartner Γ x) = x := by
  obtain ⟨c, ⟨j, κ⟩, e⟩ := x
  cases e
  · show (⟨(Γ.perm.symm (Γ.perm ⟨c, j⟩)).1, ((Γ.perm.symm (Γ.perm ⟨c, j⟩)).2, κ), false⟩ :
      SheetCell Γ) = _
    rw [Equiv.symm_apply_apply]
  · show (⟨(Γ.perm (Γ.perm.symm ⟨c, j⟩)).1, ((Γ.perm (Γ.perm.symm ⟨c, j⟩)).2, κ), true⟩ :
      SheetCell Γ) = _
    rw [Equiv.apply_symm_apply]

/-- The other end from the slot at the other end of the arc. -/
theorem slitPartner_eq {c c' : Fin Γ.coupons} {j : Fin (Γ.size c)} {j' : Fin (Γ.size c')}
    {κ : Bool ⊕ Bool} {e : Bool}
    (h : cond e (Γ.perm.symm ⟨c, j⟩) (Γ.perm ⟨c, j⟩) = (⟨c', j'⟩ : Γ.Arc)) :
    slitPartner Γ ⟨c, (j, κ), e⟩ = ⟨c', (j', κ), !e⟩ :=
  congrArg (fun a : Γ.Arc => (⟨a.1, (a.2, κ), !e⟩ : SheetCell Γ)) h

/-- The gluing is mutual and glues no edge to itself. -/
theorem sheetMate_spec (a : SheetCell Γ × Fin 3) :
    sheetMate Γ (sheetMate Γ a) = a ∧ sheetMate Γ a ≠ a := by
  obtain ⟨⟨c, d⟩, p⟩ := a
  cases h : (wholeSegment (Γ.size_pos c)).glueEdge d p with
  | some y =>
    obtain ⟨h', hne⟩ := (wholeSegment (Γ.size_pos c)).glueEdge_symm (d' := y.1) (p' := y.2) h
    rw [sheetMate_of_some Γ (x := ⟨c, d⟩) h, sheetMate_of_some Γ (x := ⟨c, y.1⟩) h']
    refine ⟨rfl, fun e => hne ?_⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 e₁).2) e₂
  | none =>
    obtain ⟨⟨j, k⟩, e⟩ := d
    obtain ⟨κ, hk, hp⟩ := (glueEdge_eq_none_iff _ _ _).1 h
    simp only at hk
    subst hk hp
    rw [sheetMate_of_none Γ (x := ⟨c, (j, .inl κ), e⟩) h,
      sheetMate_of_none Γ (x := slitPartner Γ ⟨c, (j, .inl κ), e⟩)
        ((glueEdge_eq_none_iff _ _ _).2 ⟨κ, rfl, rfl⟩),
      slitPartner_slitPartner]
    refine ⟨rfl, fun h' => ?_⟩
    have := congrArg (fun z : SheetCell Γ × Fin 3 => z.1.2.2) h'
    simp [slitPartner] at this

/-- Glued edges are run through in opposite senses. -/
theorem sheetMate_direction (a : SheetCell Γ × Fin 3) :
    ((wholeSegment (Γ.size_pos a.1.1)).cellPositive a.1.2 == decide (a.2 = 1)) =
      !((wholeSegment (Γ.size_pos (sheetMate Γ a).1.1)).cellPositive (sheetMate Γ a).1.2 ==
        decide ((sheetMate Γ a).2 = 1)) := by
  obtain ⟨⟨c, d⟩, p⟩ := a
  cases h : (wholeSegment (Γ.size_pos c)).glueEdge d p with
  | some y =>
    rw [sheetMate_of_some Γ h]
    simpa [Segment.cellPositive, beq_eq_decide] using
      ((wholeSegment (Γ.size_pos c)).glueEdge_spec (d' := y.1) (p' := y.2) h).2
  | none =>
    obtain ⟨⟨j, k⟩, e⟩ := d
    obtain ⟨κ, hk, hp⟩ := (glueEdge_eq_none_iff _ _ _).1 h
    simp only at hk
    subst hk hp
    rw [sheetMate_of_none Γ h]
    cases e <;> cases κ <;> simp [slitPartner, slitCorner, Segment.cellPositive]

/-- One point of the double is one point on the boxes. -/
theorem sheetPoint_eq_of_doubleTri {c : Fin Γ.coupons}
    {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (wholeSegment (Γ.size_pos c)).doubleTri [] d q =
      (wholeSegment (Γ.size_pos c)).doubleTri [] d' q') :
    sheetPoint Γ ⟨c, d⟩ q = sheetPoint Γ ⟨c, d'⟩ q' := by
  obtain ⟨hp, he⟩ := (wholeSegment (Γ.size_pos c)).sheet_eq_iff.1 h
  have hz : sheetPlace Γ ⟨c, d⟩ q = sheetPlace Γ ⟨c, d'⟩ q' :=
    congrArg (fun x => ((wholeSegment (Γ.size_pos c)).movedPoint
      (x, (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) : ℂ)) hp
  show rimPoint Γ c d.2 _ = rimPoint Γ c d'.2 _
  rw [← hz]
  rcases he with he | hg
  · rw [he]
  · exact rimPoint_eq_of_ramp Γ c _ _
      ((couponRamp_stdMoved_eq_zero_iff (Γ.size_pos c) (cellStd _ d.1) q).2 hg)

/-- One place of two copies of a coupon on which they agree is one point of the double. -/
theorem doubleTri_eq_of_sheetPlace {c : Fin Γ.coupons}
    {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (hz : sheetPlace Γ ⟨c, d⟩ q = sheetPlace Γ ⟨c, d'⟩ q')
    (hb : d.2 = d'.2 ∨ couponRamp (Γ.size c) (sheetPlace Γ ⟨c, d⟩ q) = 0) :
    (wholeSegment (Γ.size_pos c)).doubleTri [] d q =
      (wholeSegment (Γ.size_pos c)).doubleTri [] d' q' := by
  refine (wholeSegment (Γ.size_pos c)).sheet_eq_iff.2
    ⟨Subtype.ext (stdMoved_injective _ hz), hb.imp id fun hR => ?_⟩
  exact (couponRamp_stdMoved_eq_zero_iff (Γ.size_pos c) (cellStd _ d.1) q).1 hR

/-- The place of a point of a side of a slit. -/
theorem sheetPlace_slit {c : Fin Γ.coupons} (j : Fin (Γ.size c)) (κ e : Bool)
    (u : stdSimplex ℝ (Fin 2)) :
    sheetPlace Γ ⟨c, (j, .inl κ), e⟩ (stdSimplex.map (slitCorner κ).succAbove u) =
      (j : ℕ) + slitOffset κ u := by
  refine coe_stdFace_slit (Γ.size_pos c) j κ _ ?_ u
  simp [cellStd, Segment.index, Segment.slot, wholeSegment]

/-- Glued edges are one edge on the boxes. -/
theorem sheetPoint_edge (a : SheetCell Γ × Fin 3) (u : stdSimplex ℝ (Fin 2)) :
    sheetPoint Γ a.1 (stdSimplex.map a.2.succAbove u) =
      sheetPoint Γ (sheetMate Γ a).1 (stdSimplex.map (sheetMate Γ a).2.succAbove u) := by
  obtain ⟨⟨c, d⟩, p⟩ := a
  cases h : (wholeSegment (Γ.size_pos c)).glueEdge d p with
  | some y =>
    rw [sheetMate_of_some Γ h]
    exact sheetPoint_eq_of_doubleTri Γ
      ((wholeSegment (Γ.size_pos c)).doubleTri_edge [] (d' := y.1) (p' := y.2) h u)
  | none =>
    obtain ⟨⟨j, k⟩, e⟩ := d
    obtain ⟨κ, hk, hp⟩ := (glueEdge_eq_none_iff _ _ _).1 h
    simp only at hk
    subst hk hp
    rw [sheetMate_of_none Γ h]
    cases e
    · exact (congrArg (rimPoint Γ c false) (sheetPlace_slit Γ j κ false u)).trans
        ((rimPoint_eq_of_perm Γ (j' := (Γ.perm ⟨c, j⟩).2) rfl (norm_slitOffset κ u)).trans
          (congrArg (rimPoint Γ _ true) (sheetPlace_slit Γ (Γ.perm ⟨c, j⟩).2 κ true u).symm))
    · exact (congrArg (rimPoint Γ c true) (sheetPlace_slit Γ j κ true u)).trans
        ((rimPoint_eq_of_perm Γ (j := (Γ.perm.symm ⟨c, j⟩).2)
          (Γ.perm.apply_symm_apply ⟨c, j⟩) (norm_slitOffset κ u)).symm.trans
          (congrArg (rimPoint Γ _ false)
            (sheetPlace_slit Γ (Γ.perm.symm ⟨c, j⟩).2 κ false u).symm))

/-- Joined points of a double are joined on the boxes. -/
theorem eqvGen_of_doubleTri_eq {c : Fin Γ.coupons}
    {d d' : (wholeSegment (Γ.size_pos c)).Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (wholeSegment (Γ.size_pos c)).doubleTri [] d q =
      (wholeSegment (Γ.size_pos c)).doubleTri [] d' q') :
    EqvGen (SheetStep Γ) (⟨c, d⟩, q) (⟨c, d'⟩, q') := by
  set s := wholeSegment (Γ.size_pos c)
  have key : ∀ z z', EqvGen (PinchCollar.EdgeStep s.doubleMate) z z' →
      EqvGen (SheetStep Γ) (⟨c, s.doubleIndex.symm z.1⟩, z.2)
        (⟨c, s.doubleIndex.symm z'.1⟩, z'.2) := by
    intro z z' hz
    induction hz with
    | rel z z' hzz =>
      obtain ⟨p, p', u, hm, hx, hy⟩ := hzz
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      refine .rel _ _ ⟨p, u, hx, ?_⟩
      rw [sheetMate_of_some Γ (x := ⟨c, s.doubleIndex.symm z.1⟩) hb, hy, ← e₁,
        Equiv.symm_apply_apply]
    | refl z => exact .refl _
    | symm z z' _ ih => exact ih.symm _ _
    | trans z z' z'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  simpa using key _ _ (s.joined_of_eq [] h)

/-- **Equal points on the boxes are joined.** -/
theorem eqvGen_of_sheetPoint_eq {x x' : SheetCell Γ} {q q' : stdSimplex ℝ (Fin 3)}
    (h : sheetPoint Γ x q = sheetPoint Γ x' q') : EqvGen (SheetStep Γ) (x, q) (x', q') := by
  obtain ⟨c, d⟩ := x
  obtain ⟨c', d'⟩ := x'
  rcases rimPoint_eq_cases Γ (stdFace (Γ.size_pos c) (cellStd _ d.1) q).2
      (stdFace (Γ.size_pos c') (cellStd _ d'.1) q').2 h with
    ⟨rfl, hz, hb⟩ | ⟨j, j', hn, ho, hperm⟩
  · exact eqvGen_of_doubleTri_eq Γ (doubleTri_eq_of_sheetPlace Γ hz hb)
  change ‖sheetPlace Γ ⟨c, d⟩ q - (j : ℕ)‖ = 1 / 20 at hn
  change sheetPlace Γ ⟨c, d⟩ q - (j : ℕ) = sheetPlace Γ ⟨c', d'⟩ q' - (j' : ℕ) at ho
  obtain ⟨κ, u, hu⟩ := exists_slitOffset_eq hn
  set q₁ := stdSimplex.map (slitCorner κ).succAbove u with hq₁
  have h₁ : EqvGen (SheetStep Γ) (⟨c, d⟩, q) (⟨c, (j, .inl κ), d.2⟩, q₁) :=
    eqvGen_of_doubleTri_eq Γ (doubleTri_eq_of_sheetPlace Γ
      (by rw [sheetPlace_slit, hu, add_sub_cancel]) (Or.inl rfl))
  have h₂ : EqvGen (SheetStep Γ) (⟨c', (j', .inl κ), d'.2⟩, q₁) (⟨c', d'⟩, q') :=
    eqvGen_of_doubleTri_eq Γ (doubleTri_eq_of_sheetPlace Γ
      (by rw [sheetPlace_slit, hu, ho, add_sub_cancel]) (Or.inl rfl))
  refine h₁.trans _ _ _ (EqvGen.trans _ _ _ (.rel _ _ ⟨slitCorner κ, u, rfl, ?_⟩) h₂)
  rw [sheetMate_of_none Γ ((glueEdge_eq_none_iff _ _ _).2 ⟨κ, rfl, rfl⟩)]
  refine Prod.ext ?_ rfl
  rcases hperm with ⟨hb, hb', hp⟩ | ⟨hb, hb', hp⟩
  · show (⟨c', (j', .inl κ), d'.2⟩ : SheetCell Γ) = slitPartner Γ ⟨c, (j, .inl κ), d.2⟩
    rw [show d.2 = false from hb, show d'.2 = true from hb']
    exact (slitPartner_eq Γ (e := false) hp).symm
  · show (⟨c', (j', .inl κ), d'.2⟩ : SheetCell Γ) = slitPartner Γ ⟨c, (j, .inl κ), d.2⟩
    rw [show d.2 = true from hb, show d'.2 = false from hb']
    exact (slitPartner_eq Γ (e := true) (Γ.perm.symm_apply_eq.2 hp.symm)).symm

/-- The kinds of cells in the order left, above, below, right. -/
def cellKind : Fin 4 ≃ Bool ⊕ Bool where
  toFun := ![.inr false, .inl true, .inl false, .inr true]
  invFun := Sum.elim (fun b => cond b 1 2) fun b => cond b 3 0
  left_inv m := by fin_cases m <;> rfl
  right_inv k := by rcases k with (_ | _) | (_ | _) <;> rfl

/-- The cell of a slot of this kind is the triangle of the slot. -/
theorem cellStd_cellKind {r : ℕ} (hr : 0 < r) (k : Fin r) (m : Fin 4) :
    cellStd hr (k, cellKind m) = cellTriangle k m := by
  refine Subtype.ext (congrArg (number r) ?_)
  fin_cases m <;>
    simp [cellKind, cellIndex, Segment.index, Segment.slot, Segment.gapOf, wholeSegment]

/-- The numbering by coupon, copy, slot and kind as one of cells. -/
def sheetIndex : (Σ c : Fin Γ.coupons, Bool × Fin (Γ.size c) × Fin 4) ≃ SheetCell Γ :=
  Equiv.sigmaCongrRight fun _ =>
    (Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr cellKind).prodCongr (Equiv.refl _))

/-- **The triangles on the boxes make a closed pattern on the frontier**, in any numbering. -/
theorem exists_isClosedPattern_rim {N : ℕ}
    (e : Fin N ≃ Σ c : Fin Γ.coupons, Bool × Fin (Γ.size c) × Fin 4)
    (tri : Fin N → C(stdSimplex ℝ (Fin 3), frontier (graphBody Γ)))
    (htri : ∀ i q, (tri i q : W.W) = rimSheet Γ (e i).1 (e i).2.1
      (stdFace (Γ.size_pos (e i).1) (cellTriangle (e i).2.2.1 (e i).2.2.2) q)) :
    ∃ positive mate, DeltaSurface.IsClosedPattern tri positive mate := by
  set E : Fin N ≃ SheetCell Γ := e.trans (sheetIndex Γ) with hE
  have hpt : ∀ i q, (tri i q : W.W) = sheetPoint Γ (E i) q := fun i q => by
    rw [htri]
    exact (congrArg (fun j => rimPoint Γ (e i).1 (e i).2.1 (stdFace (Γ.size_pos _) j q : ℂ))
      (cellStd_cellKind (Γ.size_pos _) (e i).2.2.1 (e i).2.2.2)).symm
  refine ⟨fun i => (wholeSegment (Γ.size_pos (E i).1)).cellPositive (E i).2,
    fun a => (E.symm (sheetMate Γ (E a.1, a.2)).1, (sheetMate Γ (E a.1, a.2)).2),
    fun a => ?_, fun a h => ?_, fun a u => ?_, fun a => ?_, fun z z' h => ?_, fun p => ?_⟩
  · simp [(sheetMate_spec Γ (E a.1, a.2)).1]
  · refine (sheetMate_spec Γ (E a.1, a.2)).2 ?_
    conv_rhs => rw [← h]
    simp
  · refine Subtype.ext ?_
    rw [hpt, hpt, Equiv.apply_symm_apply]
    exact sheetPoint_edge Γ (E a.1, a.2) u
  · dsimp only
    rw [Equiv.apply_symm_apply]
    exact sheetMate_direction Γ (E a.1, a.2)
  · have key : ∀ y y', EqvGen (SheetStep Γ) y y' →
        EqvGen (DeltaSurface.EdgeStep fun a : Fin N × Fin 3 =>
          (E.symm (sheetMate Γ (E a.1, a.2)).1, (sheetMate Γ (E a.1, a.2)).2))
          (E.symm y.1, y.2) (E.symm y'.1, y'.2) := by
      intro y y' hy
      induction hy with
      | rel y y' hyy =>
        obtain ⟨k, u, hy, rfl⟩ := hyy
        exact .rel _ _ ⟨k, u, hy, by simp⟩
      | refl y => exact .refl _
      | symm y y' _ ih => exact ih.symm _ _
      | trans y y' y'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    have := key _ _ (eqvGen_of_sheetPoint_eq Γ (x := E z.1) (x' := E z'.1) (q := z.2) (q' := z'.2)
      (by rw [← hpt, ← hpt, h]))
    simpa using this
  · obtain ⟨c, b, w, hw, hp⟩ := exists_rimPoint_eq Γ p.2
    obtain ⟨i, q, hq⟩ := exists_stdFace_eq (Γ.size_pos c) hw
    obtain ⟨d, hd⟩ := (wholeSegment (Γ.size_pos c)).exists_index_eq i.2
    refine ⟨E.symm ⟨c, d, b⟩, q, Subtype.ext ?_⟩
    rw [hpt, Equiv.apply_symm_apply, ← hp, ← hq]
    exact congrArg (fun j => rimPoint Γ c b (stdFace (Γ.size_pos c) j q : ℂ)) (Subtype.ext hd)

end FieldTheoryResults.CutExterior

end
