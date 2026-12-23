/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarRim
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join

/-!
# Two collars make the rim simplicial

The collar of a closed pattern and the collar of its pieces, put on it, meet in the pieces.  They
make one glued system on the part of the product with the line under the sum of the two largest
heights, with the old triangles at the bottom and a simplicial rim at the top.

## Main definitions

* `FieldTheoryResults.DeltaSurface.topAt`: the largest height over a point of the space.
* `FieldTheoryResults.DeltaSurface.doubleCollarSpace`, `doubleCollarEnds`: the space of the two collars and
  its two ends.
* `FieldTheoryResults.DeltaSurface.lowerCollarMap`, `upperCollarMap`: the two collars in it.

## Main results

* `FieldTheoryResults.DeltaSurface.exists_twiceCollar`: the system.
* `FieldTheoryResults.DeltaSurface.isSimplicialRim_upperCollarMap`: its top is a simplicial rim.
-/

open Set Function DefectTQFT
open FieldTheoryResults.Orbifold (IsSimplicialRim faceMapping freeFaces cellCentre)
open FieldTheoryResults.RimSystem (IsMatched IsPart IsSeam isSeam_of_isGlued)

noncomputable section

namespace FieldTheoryResults.DeltaSurface

variable {X : Type} [TopologicalSpace X] {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), X)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}

variable (tri) in
/-- The largest height over a point, read in some triangle. -/
def topAt (p : X) : ℝ :=
  open scoped Classical in
  if hp : ∃ i x, tri i x = p then collarTop hp.choose_spec.choose else 0

variable (tri) in
/-- The part of the product with the line under the two largest heights. -/
def doubleCollarSpace : Set (X × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ topAt tri z.1 + topAt (pieceTri tri) z.1}

variable (tri) in
/-- The two ends of that part. -/
def doubleCollarEnds : Set (doubleCollarSpace tri) :=
  {z | z.1.2 = 0 ∨ z.1.2 = topAt tri z.1.1 + topAt (pieceTri tri) z.1.1}

/-- Over an open triangle the heights reach above `0`. -/
theorem collarTop_pos {x : stdSimplex ℝ (Fin 3)} (hx : ∀ r, x r ≠ 0) : 0 < collarTop x := by
  obtain ⟨m, hm⟩ := exists_least x
  rw [le_collarTop x m hm.1 hm.2]
  have h0 := stdSimplex.zero_le x
  have := (h0 m).lt_of_ne (hx m).symm
  linarith [le_min (h0 (m.succAbove 0)) (h0 (m.succAbove 1))]

/-- An open piece is in an open triangle. -/
theorem pieceMap_ne_zero {a : Fin 3 × Fin 2} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ r, q r ≠ 0)
    (r : Fin 3) : pieceMap a q r ≠ 0 := by
  obtain ⟨c₁, c₂, c₃⟩ := pieceMap_apply a q
  have h0 := stdSimplex.zero_le q
  have hp : ∀ r, 0 < q r := fun r => (h0 r).lt_of_ne (hq r).symm
  have key : ∀ (a : Fin 3 × Fin 2) (r : Fin 3),
      r = a.1 ∨ r = a.1.succAbove a.2 ∨ r = a.1.succAbove a.2.rev := by decide
  rcases key a r with rfl | rfl | rfl
  · rw [c₁]; linarith [hp 1]
  · rw [c₂]; linarith [hp 0, hp 1, hp 2]
  · rw [c₃]; linarith [hp 1, hp 2]

theorem barycenter_ne_zero (r : Fin 3) : (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) r ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The other weights of an open face are not `0`. -/
theorem ne_zero_of_open_face {j : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hy : (Finset.univ.filter fun i => stdSimplex.map j.succAbove q i = 0).card ≤ 1) (r : Fin 3) :
    q r ≠ 0 := fun hr =>
  Fin.succAbove_ne j r (Finset.card_le_one.1 hy (j.succAbove r)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (stdSimplex.map_succAbove_apply j q r).trans hr⟩) j
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self j q⟩))

variable (h : IsClosedPattern tri positive mate)

include h in
theorem topAt_tri (i : Fin n) (x : stdSimplex ℝ (Fin 3)) :
    topAt tri (tri i x) = collarTop x := by
  have hp : ∃ i' x', tri i' x' = tri i x := ⟨i, x, rfl⟩
  rw [topAt, dif_pos hp]
  exact collarTop_eq_of_eqvGen (h.glued (hp.choose, _) (i, x) hp.choose_spec.choose_spec)

include h in
/-- The space of one collar, by the height over a point. -/
theorem mem_collarSpace_iff (z : X × ℝ) :
    z ∈ collarSpace tri ↔ 0 ≤ z.2 ∧ z.2 ≤ topAt tri z.1 := by
  constructor
  · rintro ⟨i, x, hx, h₀, h₁⟩
    rw [← hx, topAt_tri h]
    exact ⟨h₀, h₁⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨i, x, hx⟩ := h.surjective z.1
    rw [← hx, topAt_tri h] at h₁
    exact ⟨i, x, hx, h₀, h₁⟩

include h in
theorem topAt_nonneg (p : X) : 0 ≤ topAt tri p := by
  obtain ⟨i, x, rfl⟩ := h.surjective p
  rw [topAt_tri h]
  obtain ⟨m, hm⟩ := exists_least x
  rw [le_collarTop x m hm.1 hm.2]
  have h0 := stdSimplex.zero_le x
  linarith [h0 m, le_min (h0 (m.succAbove 0)) (h0 (m.succAbove 1))]

include h in
/-- The largest height is continuous. -/
theorem continuous_topAt [T2Space X] : Continuous (topAt tri) := by
  let f : (Σ _ : Fin n, stdSimplex ℝ (Fin 3)) → X := fun z => tri z.1 z.2
  have hf : Continuous f := continuous_sigma fun i => (tri i).continuous
  have hsurj : Surjective f := fun p => by
    obtain ⟨i, x, hx⟩ := h.surjective p
    exact ⟨⟨i, x⟩, hx⟩
  refine (Topology.IsQuotientMap.continuous_iff
    (hf.isClosedMap.isQuotientMap hf hsurj)).2 ?_
  have e : topAt tri ∘ f = fun z => collarTop z.2 := funext fun z => topAt_tri h z.1 z.2
  rw [e]
  refine continuous_sigma fun i => ?_
  have hc : ∀ r : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x r := fun r =>
    (continuous_apply r).comp continuous_subtype_val
  exact (continuous_const.sub ((hc 0).min ((hc 1).min (hc 2)))).sub
    (continuous_const.mul ((hc 0).max ((hc 1).max (hc 2))))

/-- The first collar in the space of both. -/
def lowerCollarMap : C(collarSpace tri, doubleCollarSpace tri) where
  toFun z := ⟨z.1, ((mem_collarSpace_iff h z.1).1 z.2).1,
    ((mem_collarSpace_iff h z.1).1 z.2).2.trans (le_add_of_nonneg_right
      (topAt_nonneg h.pieces z.1.1))⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The second collar in the space of both: on the first. -/
def upperCollarMap [T2Space X] : C(collarSpace (pieceTri tri), doubleCollarSpace tri) where
  toFun z := ⟨(z.1.1, topAt tri z.1.1 + z.1.2),
    add_nonneg (topAt_nonneg h _) ((mem_collarSpace_iff h.pieces z.1).1 z.2).1,
    by linarith [((mem_collarSpace_iff h.pieces z.1).1 z.2).2]⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (((continuous_topAt h).comp (continuous_fst.comp continuous_subtype_val)).add
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

variable [T2Space X]

theorem lowerCollarMap_topFace (a : Fin n × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) :
    lowerCollarMap h (topFace tri a q) =
      upperCollarMap h (bottomFace (pieceTri tri) ((pieceIndex n).symm a) q) := by
  refine Subtype.ext ?_
  show (topFace tri a q).1 = (_, _)
  rw [fst_topFace, show (bottomFace (pieceTri tri) ((pieceIndex n).symm a) q).1 =
    (pieceTri tri ((pieceIndex n).symm a) q, 0) from collarCell_bottom _ q]
  simp only [pieceTri, Equiv.apply_symm_apply, ContinuousMap.comp_apply, topAt_tri h, add_zero]

/-- The free faces of the two collars that are put on one another. -/
theorem isMatched_topIndex (a : Fin n × (Fin 3 × Fin 2)) :
    IsMatched (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
      (upperCollarMap h) (topIndex h a) (bottomIndex h.pieces ((pieceIndex n).symm a)) :=
  ⟨(mate_eq_none_iff h _).2 (.inr ⟨a, rfl⟩),
    (mate_eq_none_iff h.pieces _).2 (.inl ⟨_, rfl⟩), fun w => by
      rw [faceMapping_topIndex, faceMapping_bottomIndex]
      exact lowerCollarMap_topFace h a w⟩

/-- No bottom face of the first collar is put on the second. -/
theorem not_isMatched_bottomIndex (i : Fin n) (b) :
    ¬IsMatched (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
      (upperCollarMap h) (bottomIndex h i) b := fun hm => by
  have e := congrArg (fun z : doubleCollarSpace tri => z.1) (hm.2.2 stdSimplex.barycenter)
  rw [faceMapping_bottomIndex] at e
  set z := faceMapping (subdivisionCollar h.pieces) b stdSimplex.barycenter
  have e' : (bottomFace tri i stdSimplex.barycenter).1 = (z.1.1, topAt tri z.1.1 + z.1.2) := e
  rw [show (bottomFace tri i stdSimplex.barycenter).1 = (tri i stdSimplex.barycenter, 0) from
    collarCell_bottom i _] at e'
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
  rw [← e₁, topAt_tri h] at e₂
  have h₂ := ((mem_collarSpace_iff h.pieces z.1).1 z.2).1
  have hp := collarTop_pos barycenter_ne_zero
  linarith

/-- No top face of the second collar is put on the first. -/
theorem not_isMatched_topIndex (b : Fin (n * 6) × (Fin 3 × Fin 2)) (a) :
    ¬IsMatched (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
      (upperCollarMap h) a (topIndex h.pieces b) := fun hm => by
  have e := congrArg (fun z : doubleCollarSpace tri => z.1) (hm.2.2 stdSimplex.barycenter)
  rw [faceMapping_topIndex] at e
  set z := faceMapping (subdivisionCollar h) a stdSimplex.barycenter
  set q : stdSimplex ℝ (Fin 3) := stdSimplex.barycenter
  have e' : z.1 = ((topFace (pieceTri tri) b q).1.1,
    topAt tri (topFace (pieceTri tri) b q).1.1 + (topFace (pieceTri tri) b q).1.2) := e
  have h₁ := ((mem_collarSpace_iff h z.1).1 z.2).2
  rw [e'] at h₁
  rw [fst_topFace] at h₁
  have hp : 0 < collarTop (pieceMap b.2 q) := collarTop_pos (pieceMap_ne_zero barycenter_ne_zero)
  dsimp only at h₁
  linarith

/-- **The two collars meet only in the pieces.** -/
theorem isSeam_twiceCollar :
    IsSeam (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
      (upperCollarMap h) := by
  refine isSeam_of_isGlued ?_ ?_ ?_ ?_ ?_ (isGlued_subdivisionCollar h)
    (isGlued_subdivisionCollar h.pieces)
  · exact fun z z' e => Subtype.ext (congrArg (fun z : doubleCollarSpace tri => z.1) e)
  · intro z z' e
    have e' : (z.1.1, topAt tri z.1.1 + z.1.2) = (z'.1.1, topAt tri z'.1.1 + z'.1.2) :=
      congrArg (fun z : doubleCollarSpace tri => z.1) e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    rw [e₁, add_left_cancel_iff] at e₂
    exact Subtype.ext (Prod.ext e₁ e₂)
  · rintro ⟨⟨p, t⟩, h₀, h₁⟩
    rcases le_total t (topAt tri p) with ht | ht
    · exact .inl ⟨⟨(p, t), (mem_collarSpace_iff h _).2 ⟨h₀, ht⟩⟩, rfl⟩
    · dsimp only at h₁
      exact .inr ⟨⟨(p, t - topAt tri p), (mem_collarSpace_iff h.pieces _).2
        ⟨sub_nonneg.2 ht, by dsimp only; linarith⟩⟩,
        Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))⟩
  · intro a b hab
    rcases (mate_eq_none_iff h a).1 hab.1 with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · exact absurd hab (not_isMatched_bottomIndex h i b)
    rcases (mate_eq_none_iff h.pieces b).1 hab.2.1 with ⟨t, rfl⟩ | ⟨c', rfl⟩
    · obtain rfl : t = (pieceIndex n).symm c := by
        have e := RimSystem.eq_of_faceMapping_eq (T := subdivisionCollar h.pieces)
          (a := bottomIndex h.pieces t) hab.2.1
          (a' := bottomIndex h.pieces ((pieceIndex n).symm c)) ?_
        · exact (Prod.mk.inj ((collarIndex _).symm.injective (congrArg Prod.fst e))).1
        · refine Subtype.ext ?_
          have e := congrArg (fun z : doubleCollarSpace tri => z.1)
            ((hab.2.2 stdSimplex.barycenter).symm.trans
              ((isMatched_topIndex h c).2.2 stdSimplex.barycenter))
          set u := faceMapping (subdivisionCollar h.pieces) (bottomIndex h.pieces t)
            stdSimplex.barycenter
          set v := faceMapping (subdivisionCollar h.pieces)
            (bottomIndex h.pieces ((pieceIndex n).symm c)) stdSimplex.barycenter
          have e' : (u.1.1, topAt tri u.1.1 + u.1.2) = (v.1.1, topAt tri v.1.1 + v.1.2) := e
          obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
          rw [e₁, add_left_cancel_iff] at e₂
          exact Prod.ext e₁ e₂
      obtain ⟨i, m, s⟩ := c
      simp only [TetraSystem.outgoing, subdivisionCollar, Orbifold.systemOfGluing, topIndex,
        bottomIndex, Equiv.apply_symm_apply, collarPositive, piecePositive, DualModel.isUpper]
      fin_cases s <;> cases positive i <;> cases decide (m = 1) <;> rfl
    · exact absurd hab (not_isMatched_topIndex h c' _)
  · intro z z' e
    have e' : z.1 = (z'.1.1, topAt tri z'.1.1 + z'.1.2) :=
      congrArg (fun z : doubleCollarSpace tri => z.1) e
    obtain ⟨t, q, hq⟩ := h.pieces.surjective z'.1.1
    have hh : z'.1.2 = 0 := by
      have h₁ := ((mem_collarSpace_iff h z.1).1 z.2).2
      have h₂ := ((mem_collarSpace_iff h.pieces z'.1).1 z'.2).1
      rw [e'] at h₁
      dsimp only at h₁
      linarith
    refine ⟨_, _, q, isMatched_topIndex h (pieceIndex n t), ?_⟩
    rw [faceMapping_topIndex]
    refine Subtype.ext ?_
    rw [fst_topFace, e', hh, add_zero, ← hq]
    exact congrArg (fun x => (_, x)) (topAt_tri h _ _).symm

/-- **The system of the two collars.** -/
theorem exists_twiceCollar :
    ∃ (U : TetraSystem (doubleCollarSpace tri) (doubleCollarEnds tri))
      (e : Fin (subdivisionCollar h).card ⊕ Fin (subdivisionCollar h.pieces).card ≃ Fin U.card),
      IsPart (subdivisionCollar h) U (lowerCollarMap h) (e ∘ Sum.inl) ∧
      IsPart (subdivisionCollar h.pieces) U (upperCollarMap h) (e ∘ Sum.inr) ∧ U.IsGlued ∧
      freeFaces U = range (fun i => lowerCollarMap h ∘ bottomFace tri i) ∪
        range (fun b => upperCollarMap h ∘ topFace (pieceTri tri) b) := by
  have free₁ : ∀ a, ((subdivisionCollar h).mate a = none ∧
      ∀ b, ¬IsMatched (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
        (upperCollarMap h) a b) ↔ ∃ i, a = bottomIndex h i := by
    refine fun a => ⟨fun ha => ?_, ?_⟩
    · rcases (mate_eq_none_iff h a).1 ha.1 with hi | ⟨c, rfl⟩
      · exact hi
      · exact absurd (isMatched_topIndex h c) (ha.2 _)
    · rintro ⟨i, rfl⟩
      exact ⟨(mate_eq_none_iff h _).2 (.inl ⟨i, rfl⟩), not_isMatched_bottomIndex h i⟩
  have free₂ : ∀ b, ((subdivisionCollar h.pieces).mate b = none ∧
      ∀ a, ¬IsMatched (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
        (upperCollarMap h) a b) ↔ ∃ c, b = topIndex h.pieces c := by
    refine fun b => ⟨fun hb => ?_, ?_⟩
    · rcases (mate_eq_none_iff h.pieces b).1 hb.1 with ⟨t, rfl⟩ | hc
      · have := isMatched_topIndex h (pieceIndex n t)
        rw [Equiv.symm_apply_apply] at this
        exact absurd this (hb.2 _)
      · exact hc
    · rintro ⟨c, rfl⟩
      exact ⟨(mate_eq_none_iff h.pieces _).2 (.inr ⟨c, rfl⟩), not_isMatched_topIndex h c⟩
  have hseam := isSeam_twiceCollar h
  refine (fun hjoin => ?_) (hseam.exists_join (doubleCollarEnds tri) ?_ ?_)
  · obtain ⟨U, e, h₁, h₂, hU, -, -, -, hfree⟩ := hjoin
    refine ⟨U, e, h₁, h₂, hU, hfree.trans (congrArg₂ (· ∪ ·) (Set.ext fun f => ?_)
      (Set.ext fun f => ?_))⟩
    · constructor
      · rintro ⟨a, ha, ha', rfl⟩
        obtain ⟨i, rfl⟩ := (free₁ a).1 ⟨ha, ha'⟩
        exact ⟨i, by rw [faceMapping_bottomIndex]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨ha, ha'⟩ := (free₁ _).2 ⟨i, rfl⟩
        exact ⟨_, ha, ha', by rw [faceMapping_bottomIndex]⟩
    · constructor
      · rintro ⟨b, hb, hb', rfl⟩
        obtain ⟨c, rfl⟩ := (free₂ b).1 ⟨hb, hb'⟩
        exact ⟨c, by rw [faceMapping_topIndex]⟩
      · rintro ⟨c, rfl⟩
        obtain ⟨hb, hb'⟩ := (free₂ _).2 ⟨c, rfl⟩
        exact ⟨_, hb, hb', by rw [faceMapping_topIndex]⟩
  · intro t y hy
    obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
    obtain ⟨hbot, htop⟩ := collarHeight_eq_iff p y hy
    have hcell : (subdivisionCollar h).cell ((collarIndex n).symm (i, p)) y =
        collarCell tri (i, p) y := by
      simp [subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]
    constructor
    · rintro (e | e)
      · rw [hcell] at e
        obtain ⟨rfl, hy₃⟩ := hbot.1 e
        exact ⟨3, hy₃, (mate_eq_none_iff h _).2 (.inl ⟨i, rfl⟩),
          not_isMatched_bottomIndex h i⟩
      · exfalso
        rw [hcell] at e
        obtain ⟨hm, hm'⟩ := collarHeight_mem p y
        have e' : collarHeight p y = topAt tri (tri i (collarBase p y)) +
            topAt (pieceTri tri) (tri i (collarBase p y)) := e
        rw [topAt_tri h] at e'
        have h₂ := topAt_nonneg h.pieces (tri i (collarBase p y))
        obtain ⟨hne, hface⟩ := htop.1 (by linarith)
        obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨s, hs⟩ : ∃ s : Fin 2, y ((![1, 0] : Fin 2 → Fin 4) s) = 0 :=
          hface.elim (fun e => ⟨1, e⟩) fun e => ⟨0, e⟩
        obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ y hs
        have hb : tri i (collarBase (some m) (stdSimplex.map
            ((![1, 0] : Fin 2 → Fin 4) s).succAbove q)) =
            pieceTri tri ((pieceIndex n).symm (i, (m, s))) q := by
          simp only [pieceTri, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
          exact congrArg Prod.fst (fst_topFace (tri := tri) (i, (m, s)) q)
        rw [hb, topAt_tri h.pieces] at e'
        linarith [collarTop_pos (ne_zero_of_open_face hy)]
    · rintro ⟨j, hj, hj', hfree⟩
      obtain ⟨i', e⟩ := (free₁ _).1 ⟨hj', hfree⟩
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((collarIndex n).symm.injective e₁)
      refine .inl ?_
      rw [hcell]
      exact hbot.2 ⟨rfl, hj⟩
  · intro t y hy
    obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex (n * 6)).symm.surjective t
    obtain ⟨hbot, htop⟩ := collarHeight_eq_iff p y hy
    have hcell : (subdivisionCollar h.pieces).cell ((collarIndex (n * 6)).symm (i, p)) y =
        collarCell (pieceTri tri) (i, p) y := by
      simp [subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]
    constructor
    · rintro (e | e)
      · exfalso
        rw [hcell] at e
        obtain ⟨hm, -⟩ := collarHeight_mem p y
        have e' : topAt tri (pieceTri tri i (collarBase p y)) + collarHeight p y = 0 := e
        have h₁ := topAt_nonneg h (pieceTri tri i (collarBase p y))
        obtain ⟨rfl, hy₃⟩ := hbot.1 (by linarith)
        obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq 3 y hy₃
        have hb : pieceTri tri i (collarBase none (stdSimplex.map (Fin.succAbove 3) q)) =
            pieceTri tri i q :=
          congrArg Prod.fst (collarCell_bottom (tri := pieceTri tri) i q)
        rw [hb, pieceTri, ContinuousMap.comp_apply, topAt_tri h] at e'
        linarith [collarTop_pos
          (pieceMap_ne_zero (a := (pieceIndex n i).2) (ne_zero_of_open_face hy))]
      · rw [hcell] at e
        have e' : topAt tri (pieceTri tri i (collarBase p y)) + collarHeight p y =
            topAt tri (pieceTri tri i (collarBase p y)) +
              topAt (pieceTri tri) (pieceTri tri i (collarBase p y)) := e
        rw [add_left_cancel_iff, topAt_tri h.pieces] at e'
        obtain ⟨hne, hface⟩ := htop.1 e'
        obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 hne
        rcases hface with hf | hf
        · exact ⟨0, hf, (mate_eq_none_iff h.pieces _).2 (.inr ⟨(i, (m, 1)), rfl⟩),
            not_isMatched_topIndex h (i, (m, 1))⟩
        · exact ⟨1, hf, (mate_eq_none_iff h.pieces _).2 (.inr ⟨(i, (m, 0)), rfl⟩),
            not_isMatched_topIndex h (i, (m, 0))⟩
    · rintro ⟨j, hj, hj', hfree⟩
      obtain ⟨c, e⟩ := (free₂ _).1 ⟨hj', hfree⟩
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((collarIndex _).symm.injective e₁)
      refine .inr ?_
      rw [hcell]
      show topAt tri (pieceTri tri c.1 (collarBase (some c.2.1) y)) + collarHeight (some c.2.1) y =
        topAt tri (pieceTri tri c.1 (collarBase (some c.2.1) y)) +
          topAt (pieceTri tri) (pieceTri tri c.1 (collarBase (some c.2.1) y))
      rw [add_left_cancel_iff]
      refine (htop.2 ⟨Option.some_ne_none _, ?_⟩).trans (topAt_tri h.pieces c.1 _).symm
      obtain ⟨i, m, s⟩ := c
      fin_cases s
      exacts [.inr hj, .inl hj]

/-- **The top of the two collars is a simplicial rim.** -/
theorem isSimplicialRim_upperCollarMap :
    IsSimplicialRim (range fun b => upperCollarMap h ∘ topFace (pieceTri tri) b)
      fun z => cornerLevel (pieceTri tri) z.1.1 := by
  have hrim := isSimplicialRim_topFace_pieces h
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hrim.strictMono _ ⟨b, rfl⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ S S' hS hS' e
    refine congrArg (upperCollarMap h) (hrim.eq_of_vertices _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ S S' hS hS' ?_)
    refine (isSeam_twiceCollar h).injective₂.image_injective ?_
    rwa [Set.image_image, Set.image_image]

end FieldTheoryResults.DeltaSurface

end
