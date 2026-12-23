/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarPieces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeNumbering

/-!
# The ends of the collars: the old triangles and, after two, a simplicial rim

The free faces of the collar of a closed pattern are its triangles at the bottom and its pieces at
the top.  The corners of a piece are of three kinds, so in the pattern of the pieces the corners of
a triangle differ and no triangle is glued to itself.  Such a pattern has pieces that are known by
their corners: the top of the collar of the pieces is a simplicial rim.

## Main definitions

* `FieldTheoryResults.DeltaSurface.bottomFace`, `topFace`: the free faces of a collar.
* `FieldTheoryResults.DeltaSurface.cornerLevel`: the kind of a corner of a piece.

## Main results

* `FieldTheoryResults.DeltaSurface.mate_eq_none_iff`: these are the free faces.
* `FieldTheoryResults.DeltaSurface.isSimplicialRim_topFace_pieces`: the second top is a simplicial rim.
-/

open Set Function DefectTQFT
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (spanMap spanMap_apply spanMap_map edgeTransfer IsSimplicialRim cellCentre
  cellCentre_apply faceMapping)

noncomputable section

namespace FieldTheoryResults.DeltaSurface

variable {X : Type} [TopologicalSpace X] {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), X)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}

variable (tri) in
/-- An old triangle in the collar. -/
def bottomFace (i : Fin n) (q : stdSimplex ℝ (Fin 3)) : collarSpace tri :=
  collarCell tri (i, none) (stdSimplex.map (Fin.succAbove 3) q)

variable (tri) in
/-- A piece in the collar. -/
def topFace (a : Fin n × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) : collarSpace tri :=
  collarCell tri (a.1, some a.2.1)
    (stdSimplex.map ((![1, 0] : Fin 2 → Fin 4) a.2.2).succAbove q)

theorem fst_topFace (a : Fin n × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) :
    (topFace tri a q).1 = (tri a.1 (pieceMap a.2 q), collarTop (pieceMap a.2 q)) :=
  collarCell_top a.1 a.2.1 a.2.2 q

variable (h : IsClosedPattern tri positive mate)

/-- The free face at the bottom of the collar over a triangle. -/
def bottomIndex (i : Fin n) : Fin (subdivisionCollar h).card × Fin 4 :=
  ((collarIndex n).symm (i, none), 3)

/-- The free face at the top of the collar over a piece. -/
def topIndex (a : Fin n × (Fin 3 × Fin 2)) : Fin (subdivisionCollar h).card × Fin 4 :=
  ((collarIndex n).symm (a.1, some a.2.1), (![1, 0] : Fin 2 → Fin 4) a.2.2)

theorem faceMapping_bottomIndex (i : Fin n) :
    faceMapping (subdivisionCollar h) (bottomIndex h i) = bottomFace tri i := funext fun q => by
  simp [bottomFace, bottomIndex, faceMapping, subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]

theorem faceMapping_topIndex (a : Fin n × (Fin 3 × Fin 2)) :
    faceMapping (subdivisionCollar h) (topIndex h a) = topFace tri a := funext fun q => by
  simp [topFace, topIndex, faceMapping, subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]

/-- The faces without mates are those at the bottom and at the top. -/
theorem mate_eq_none_iff (b : Fin (subdivisionCollar h).card × Fin 4) :
    (subdivisionCollar h).mate b = none ↔
      (∃ i, b = bottomIndex h i) ∨ ∃ a, b = topIndex h a := by
  obtain ⟨t, j⟩ := b
  have hmate : (subdivisionCollar h).mate (t, j) = none ↔
      collarMate mate (collarIndex n t, j) = none := Option.map_eq_none_iff
  rw [hmate]
  obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
  rw [Equiv.apply_symm_apply]
  constructor
  · intro hj
    rcases p with _ | m
    · induction j using Fin.lastCases with
      | last => exact .inl ⟨i, rfl⟩
      | cast m => simp [collarMate] at hj
    · fin_cases j <;> simp [collarMate] at hj
      · exact .inr ⟨(i, (m, 1)), rfl⟩
      · exact .inr ⟨(i, (m, 0)), rfl⟩
  · rintro (⟨i', e⟩ | ⟨⟨i', m, s⟩, e⟩)
    · obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((collarIndex n).symm.injective e₁)
      show Fin.lastCases _ _ (Fin.last 3) = none
      rw [Fin.lastCases_last]
    · obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((collarIndex n).symm.injective e₁)
      fin_cases s <;> rfl

variable (tri) in
/-- The kind of a corner of a piece: old corner, centre or middle. -/
def cornerLevel (p : X) : ℕ :=
  open scoped Classical in
  if ∃ i, tri i centrePoint = p then 1 else if ∃ i m, tri i (sideMiddlePoint m) = p then 2 else 0

theorem pieceMap_vertex (a : Fin 3 × Fin 2) (j : Fin 3) :
    pieceMap a (stdSimplex.vertex j) =
      ![stdSimplex.vertex (a.1.succAbove a.2), centrePoint, sideMiddlePoint a.1] j := by
  refine stdSimplex.ext (funext fun r => (spanMap_apply _ _ _).trans ?_)
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [stdSimplex.vertex_coe, hb])
    fun hn => absurd (Finset.mem_univ j) hn]
  simp [stdSimplex.vertex_coe]

include h in
theorem eq_of_tri_centre {i i' : Fin n} {x : stdSimplex ℝ (Fin 3)}
    (e : tri i centrePoint = tri i' x) : i = i' ∧ centrePoint = x := by
  have hz : (Finset.univ.filter fun r => centrePoint r = 0).card ≤ 1 := by simp
  rcases eq_or_eq_mate h.mate_mate hz (h.glued (i, _) (i', x) e) with e' | ⟨k, hk, -, -⟩
  · exact e'
  · simp at hk

include h in
theorem eq_or_mate_of_tri_middle {i i' : Fin n} {m : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (e : tri i (sideMiddlePoint m) = tri i' x) :
    (i = i' ∧ sideMiddlePoint m = x) ∨
      (i' = (mate (i, m)).1 ∧ x = sideMiddlePoint (mate (i, m)).2) := by
  have hz : (Finset.univ.filter fun r => sideMiddlePoint m r = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp at ha hb
      exact ha.trans hb.symm
  rcases eq_or_eq_mate h.mate_mate hz (h.glued (i, _) (i', x) e) with e' | ⟨k, hk, hi, hx⟩
  · exact .inl e'
  · obtain rfl : k = m := by simpa using hk
    refine .inr ⟨hi, hx.trans (stdSimplex.ext (funext fun r => ?_))⟩
    refine (map_perm_apply _ _ r).trans ?_
    simp only [sideMiddlePoint_apply]
    refine if_congr ?_ rfl rfl
    rw [Equiv.symm_apply_eq, FieldTheoryResults.Orbifold.edgeTransfer_self]

theorem centrePoint_ne_sideMiddlePoint (m : Fin 3) : centrePoint ≠ sideMiddlePoint m := fun e => by
  have := congrArg (fun x : stdSimplex ℝ (Fin 3) => x m) e
  simp at this

theorem sideMiddlePoint_injective : Injective sideMiddlePoint := fun m m' e => by
  have := congrArg (fun x : stdSimplex ℝ (Fin 3) => x m) e
  simpa using this

include h in
/-- The corners of a piece have the kinds `0`, `1`, `2`. -/
theorem cornerLevel_pieceMap (i : Fin n) (a : Fin 3 × Fin 2) (j : Fin 3) :
    cornerLevel tri (tri i (pieceMap a (stdSimplex.vertex j))) = j := by
  have hc : ∀ c i' m, tri i' (sideMiddlePoint m) ≠ tri i (stdSimplex.vertex c) := by
    intro c i' m e
    have hne : ∀ m', stdSimplex.vertex c ≠ sideMiddlePoint m' := fun m' e => by
      have := congrArg (fun x : stdSimplex ℝ (Fin 3) => x c) e
      simp [stdSimplex.vertex_coe] at this
      split_ifs at this <;> norm_num at this
    rcases eq_or_mate_of_tri_middle h e with ⟨-, e'⟩ | ⟨-, e'⟩
    exacts [hne _ e'.symm, hne _ e']
  have hcc : ∀ c i', tri i' centrePoint ≠ tri i (stdSimplex.vertex c) := by
    intro c i' e
    have := congrArg (fun x : stdSimplex ℝ (Fin 3) => x c) (eq_of_tri_centre h e).2
    simp [stdSimplex.vertex_coe] at this
  rw [pieceMap_vertex, cornerLevel]
  fin_cases j
  · simp [hc, hcc]
  · simp
  · have hm : ∀ i', tri i' centrePoint ≠ tri i (sideMiddlePoint a.1) := fun i' e =>
      centrePoint_ne_sideMiddlePoint _ (eq_of_tri_centre h e).2
    simp [hm]

include h in
/-- Among the pieces, the corners of a triangle differ. -/
theorem injective_pieceTri_vertex (t : Fin (n * 6)) :
    Injective fun j => pieceTri tri t (stdSimplex.vertex j) := fun j j' e => by
  have h₁ := congrArg (cornerLevel tri) e
  simp only [pieceTri, ContinuousMap.comp_apply, cornerLevel_pieceMap h] at h₁
  exact Fin.ext h₁

include h in
/-- Among the pieces, no triangle is glued to itself. -/
theorem pieceMate_fst_ne (b : Fin (n * 6) × Fin 3) : (pieceMate mate b).1 ≠ b.1 := by
  obtain ⟨t, j⟩ := b
  obtain ⟨⟨i, a⟩, rfl⟩ := (pieceIndex n).symm.surjective t
  intro e
  fin_cases j <;> simp [pieceMate, pieceEdge] at e
  · exact (spokePiece_spec a).2.2.2.2.2 e
  · obtain ⟨e₁, e₂⟩ := e
    exact h.mate_ne (i, a.1) (Prod.ext e₁ (congrArg Prod.fst e₂))
  · exact (spokePiece_spec a).2.1 e

/-- The place of a point of a piece depends on the corners that carry weight only. -/
theorem pieceMap_congr {a b : Fin 3 × Fin 2} {q : stdSimplex ℝ (Fin 3)}
    (e : ∀ j, q j ≠ 0 → pieceMap a (stdSimplex.vertex j) = pieceMap b (stdSimplex.vertex j)) :
    pieceMap a q = pieceMap b q := by
  refine stdSimplex.ext (funext fun r => ?_)
  refine (spanMap_apply _ q r).trans (Eq.trans ?_ (spanMap_apply _ q r).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (q j) 0 with hj | hj
  · rw [hj, zero_mul, zero_mul]
  · rw [← pieceMap_vertex, ← pieceMap_vertex, e j hj]

variable (hinj : ∀ i, Injective fun j => tri i (stdSimplex.vertex j))
  (hself : ∀ a, (mate a).1 ≠ a.1)

include h hinj hself in
/-- **Pieces are known by their corners** when the corners of each triangle differ and none is
glued to itself. -/
theorem tri_pieceMap_centre_eq {i i' : Fin n} {a b : Fin 3 × Fin 2} {S : Finset (Fin 3)}
    (hS : S.Nonempty) (e : ∀ j ∈ S, tri i (pieceMap a (stdSimplex.vertex j)) =
      tri i' (pieceMap b (stdSimplex.vertex j))) :
    tri i (pieceMap a (cellCentre S)) = tri i' (pieceMap b (cellCentre S)) := by
  have supp : ∀ {j}, cellCentre S j ≠ 0 → j ∈ S := fun {j} hj => by
    by_contra hn
    rw [cellCentre_apply hS, if_neg hn] at hj
    exact hj rfl
  have same : ∀ (i : Fin n) (a b : Fin 3 × Fin 2), (∀ j ∈ S,
      tri i (pieceMap a (stdSimplex.vertex j)) = tri i (pieceMap b (stdSimplex.vertex j))) →
      tri i (pieceMap a (cellCentre S)) = tri i (pieceMap b (cellCentre S)) := by
    intro i a b e
    refine congrArg (tri i) (pieceMap_congr fun j hj => ?_)
    have e := e j (supp hj)
    rw [pieceMap_vertex, pieceMap_vertex] at e ⊢
    fin_cases j
    · exact congrArg stdSimplex.vertex (hinj i e)
    · rfl
    · rcases eq_or_mate_of_tri_middle h e with ⟨-, e'⟩ | ⟨e', -⟩
      · exact e'
      · exact absurd e'.symm (hself (i, a.1))
  by_cases h₁ : (1 : Fin 3) ∈ S
  · have e₁ := e 1 h₁
    rw [pieceMap_vertex, pieceMap_vertex] at e₁
    obtain ⟨rfl, -⟩ := eq_of_tri_centre h (x := centrePoint) (by simpa using e₁)
    exact same i a b e
  by_cases h₂ : (2 : Fin 3) ∈ S
  · have e₂ := e 2 h₂
    rw [pieceMap_vertex, pieceMap_vertex] at e₂
    rcases eq_or_mate_of_tri_middle h (m := a.1) (x := sideMiddlePoint b.1)
        (by simpa using e₂) with ⟨rfl, -⟩ | ⟨rfl, hb⟩
    · exact same i a b e
    · have across : ∀ q : stdSimplex ℝ (Fin 3), q 1 = 0 →
          tri i (pieceMap a q) = tri (mate (i, a.1)).1 (pieceMap (b.1, a.2) q) := fun q hq => by
        obtain ⟨hz, hh⟩ := map_edgeTransfer_pieceMap (m := a.1) b.1 a.2 hq
        rw [hh, sideMiddlePoint_injective hb]
        exact h.tri_transfer hz
      have hz : cellCentre S 1 = 0 := by rw [cellCentre_apply hS, if_neg h₁]
      refine (across _ hz).trans (same _ _ _ fun j hj => ?_)
      rw [← e j hj]
      exact (across _ (by
        rw [stdSimplex.vertex_coe]
        exact Pi.single_eq_of_ne (fun hj' : (1 : Fin 3) = j => h₁ (hj'.symm ▸ hj)) _)).symm
  have hS0 : S = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun j hj => by
    fin_cases j
    exacts [rfl, absurd hj h₁, absurd hj h₂]⟩
  subst hS0
  rw [FieldTheoryResults.Orbifold.cellCentre_singleton]
  exact e 0 (Finset.mem_singleton_self 0)

include h hinj hself in
/-- **The top of the collar is a simplicial rim.** -/
theorem isSimplicialRim_topFace :
    IsSimplicialRim (range (topFace tri)) fun z => cornerLevel tri z.1.1 := by
  have level : ∀ a j, cornerLevel tri (topFace tri a (stdSimplex.vertex j)).1.1 = j := fun a j => by
    rw [fst_topFace]
    exact cornerLevel_pieceMap h a.1 a.2 j
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ j j' hjj'
    simpa only [level] using Fin.lt_def.1 hjj'
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ S S' hS - e
  have hpt : ∀ j ∈ S, topFace tri a (stdSimplex.vertex j) =
      topFace tri b (stdSimplex.vertex j) ∧ j ∈ S' := fun j hj => by
    obtain ⟨j', hj', e'⟩ := e ▸ mem_image_of_mem
      (fun i => topFace tri a (stdSimplex.vertex i)) (Finset.mem_coe.2 hj)
    have := congrArg (fun z : collarSpace tri => cornerLevel tri z.1.1) e'
    simp only [level] at this
    obtain rfl := Fin.ext this
    exact ⟨e'.symm, hj'⟩
  have hback : ∀ j ∈ S', j ∈ S := fun j hj => by
    obtain ⟨j', hj', e'⟩ := e.symm ▸ mem_image_of_mem
      (fun i => topFace tri b (stdSimplex.vertex i)) (Finset.mem_coe.2 hj)
    have := congrArg (fun z : collarSpace tri => cornerLevel tri z.1.1) e'
    simp only [level] at this
    obtain rfl := Fin.ext this
    exact hj'
  obtain rfl : S = S' := Finset.ext fun j => ⟨fun hj => (hpt j hj).2, hback j⟩
  have key := tri_pieceMap_centre_eq h hinj hself hS fun j hj => by
    have e₁ := congrArg (fun z : collarSpace tri => z.1.1) (hpt j hj).1
    simpa only [fst_topFace] using e₁
  refine Subtype.ext ?_
  rw [fst_topFace, fst_topFace]
  exact Prod.ext key (collarTop_eq_of_eqvGen (h.glued (a.1, _) (b.1, _) key))

include h in
/-- **After two collars the top is a simplicial rim**, for every closed pattern. -/
theorem isSimplicialRim_topFace_pieces :
    IsSimplicialRim (range (topFace (pieceTri tri))) fun z => cornerLevel (pieceTri tri) z.1.1 :=
  isSimplicialRim_topFace h.pieces (injective_pieceTri_vertex h) (pieceMate_fst_ne h)

end FieldTheoryResults.DeltaSurface

end
