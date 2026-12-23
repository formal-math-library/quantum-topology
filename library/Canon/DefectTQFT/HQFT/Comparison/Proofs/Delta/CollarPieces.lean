/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSystem

/-!
# The pieces of a closed pattern are a closed pattern

A piece has as corners a corner of a triangle, its centre and the middle of a side at the corner.
The weights of a point on its corners are found from the least, middle and greatest weight on the
triangle, so pieces agree only where their corners do, and the pieces are glued as the triangles
are, across their centres and along the spokes.

## Main definitions

* `FieldTheoryResults.DeltaSurface.pieceMap`, `pieceTri`, `pieceMate`, `piecePositive`: the pieces.

## Main results

* `FieldTheoryResults.DeltaSurface.IsClosedPattern.pieces`: the pieces are a closed pattern.
* `FieldTheoryResults.DeltaSurface.eq_or_eq_mate`: open triangles and open edges are met only across edges.
-/

open Set Function
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (spanMap spanMap_apply edgeTransfer edgeTransfer_self edgeTransfer_succAbove
  edgeTransfer_trans)

noncomputable section

namespace FieldTheoryResults.DeltaSurface

/-- The piece at the end `a.2` of the side opposite `a.1`: the corner, the centre, the middle. -/
def pieceMap (a : Fin 3 × Fin 2) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) :=
  spanMap ![stdSimplex.vertex (a.1.succAbove a.2), centrePoint, sideMiddlePoint a.1]

/-- The piece on the other side of a spoke. -/
def spokePiece (a : Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  ![![(2, 1), (1, 1)], ![(2, 0), (0, 1)], ![(1, 0), (0, 0)]] a.1 a.2

/-- The piece on the other side of the middle of a side, in the same triangle. -/
def radiusPiece (a : Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  (a.1, a.2.rev)

theorem spokePiece_spec : ∀ a : Fin 3 × Fin 2, spokePiece (spokePiece a) = a ∧
    spokePiece a ≠ a ∧ (spokePiece a).1 ≠ a.1 ∧
    (spokePiece a).1.succAbove (spokePiece a).2 = a.1.succAbove a.2 ∧
    radiusPiece (radiusPiece a) = a ∧ radiusPiece a ≠ a := by
  decide

/-- The six pieces of a triangle are a hexagon. -/
theorem piece_hexagon : ∀ a b : Fin 3 × Fin 2, b = a ∨ b = radiusPiece a ∨ b = spokePiece a ∨
    b = spokePiece (radiusPiece a) ∨ b = radiusPiece (spokePiece a) ∨
    b = spokePiece (radiusPiece (spokePiece a)) := by
  decide

theorem pieceMap_apply (a : Fin 3 × Fin 2) (q : stdSimplex ℝ (Fin 3)) :
    pieceMap a q a.1 = q 1 / 3 ∧
      pieceMap a q (a.1.succAbove a.2) = q 0 + q 1 / 3 + q 2 / 2 ∧
      pieceMap a q (a.1.succAbove a.2.rev) = q 1 / 3 + q 2 / 2 := by
  obtain ⟨m, s⟩ := a
  simp only [pieceMap, spanMap_apply]
  fin_cases m <;> fin_cases s <;>
    simp [Fin.sum_univ_three, Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Two maps to the plane simplex agree when they agree at the three places of a piece. -/
theorem ext_piece {x x' : stdSimplex ℝ (Fin 3)} (a : Fin 3 × Fin 2) (h₁ : x a.1 = x' a.1)
    (h₂ : x (a.1.succAbove a.2) = x' (a.1.succAbove a.2))
    (h₃ : x (a.1.succAbove a.2.rev) = x' (a.1.succAbove a.2.rev)) : x = x' := by
  refine stdSimplex.ext (funext fun r => ?_)
  have key : ∀ (a : Fin 3 × Fin 2) (r : Fin 3),
      r = a.1 ∨ r = a.1.succAbove a.2 ∨ r = a.1.succAbove a.2.rev := by decide
  rcases key a r with rfl | rfl | rfl
  exacts [h₁, h₂, h₃]

theorem pieceMap_radius (a : Fin 3 × Fin 2) {q : stdSimplex ℝ (Fin 3)} (hq : q 0 = 0) :
    pieceMap (radiusPiece a) q = pieceMap a q := by
  obtain ⟨a₁, a₂, a₃⟩ := pieceMap_apply a q
  obtain ⟨b₁, b₂, b₃⟩ := pieceMap_apply (radiusPiece a) q
  simp only [radiusPiece, Fin.rev_rev] at b₁ b₂ b₃ ⊢
  refine ext_piece a (b₁.trans a₁.symm) ?_ ?_
  · rw [b₃, a₂, hq, zero_add]
  · rw [b₂, a₃, hq, zero_add]

theorem pieceMap_spoke (a : Fin 3 × Fin 2) {q : stdSimplex ℝ (Fin 3)} (hq : q 2 = 0) :
    pieceMap (spokePiece a) q = pieceMap a q := by
  obtain ⟨a₁, a₂, a₃⟩ := pieceMap_apply a q
  obtain ⟨b₁, b₂, b₃⟩ := pieceMap_apply (spokePiece a) q
  have key : ∀ a : Fin 3 × Fin 2, (spokePiece a).1 = a.1.succAbove a.2.rev ∧
      (spokePiece a).1.succAbove (spokePiece a).2.rev = a.1 := by decide
  rw [(key a).1] at b₁
  rw [(key a).2] at b₃
  rw [(spokePiece_spec a).2.2.2.1] at b₂
  refine ext_piece a ?_ (b₂.trans a₂.symm) ?_
  · rw [b₃, a₁, hq]; ring
  · rw [b₁, a₃, hq]; ring

/-- The weights on a piece are known by the point. -/
theorem eq_of_pieceMap_eq {a b : Fin 3 × Fin 2} {q q' : stdSimplex ℝ (Fin 3)}
    (h : pieceMap a q = pieceMap b q') :
    q = q' ∧ (a.1 ≠ b.1 → q 2 = 0) ∧ (a.1.succAbove a.2 ≠ b.1.succAbove b.2 → q 0 = 0) := by
  obtain ⟨a₁, a₂, a₃⟩ := pieceMap_apply a q
  obtain ⟨b₁, b₂, b₃⟩ := pieceMap_apply b q'
  rw [← h] at b₁ b₂ b₃
  have hs := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex q
  have hs' := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex q'
  have h0 := stdSimplex.zero_le q
  have h0' := stdSimplex.zero_le q'
  have key : ∀ (a b : Fin 3 × Fin 2), (b.1 = a.1 ∨ b.1 = a.1.succAbove a.2 ∨
      b.1 = a.1.succAbove a.2.rev) ∧ (b.1.succAbove b.2 = a.1 ∨
      b.1.succAbove b.2 = a.1.succAbove a.2 ∨ b.1.succAbove b.2 = a.1.succAbove a.2.rev) ∧
      (b.1.succAbove b.2.rev = a.1 ∨ b.1.succAbove b.2.rev = a.1.succAbove a.2 ∨
        b.1.succAbove b.2.rev = a.1.succAbove a.2.rev) ∧ b.1 ≠ b.1.succAbove b.2 ∧
      b.1 ≠ b.1.succAbove b.2.rev ∧ b.1.succAbove b.2 ≠ b.1.succAbove b.2.rev ∧
      a.1 ≠ a.1.succAbove a.2 ∧ a.1 ≠ a.1.succAbove a.2.rev ∧
      a.1.succAbove a.2 ≠ a.1.succAbove a.2.rev := by
    decide
  obtain ⟨k₁, k₂, k₃, n₁, n₂, n₃, m₁, m₂, m₃⟩ := key a b
  suffices hq : q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 ∧ (a.1 ≠ b.1 → q 2 = 0) ∧
      (a.1.succAbove a.2 ≠ b.1.succAbove b.2 → q 0 = 0) by
    refine ⟨stdSimplex.ext (funext fun r => ?_), hq.2.2.2.1, hq.2.2.2.2⟩
    fin_cases r
    exacts [hq.1, hq.2.1, hq.2.2.1]
  rcases k₁ with e₁ | e₁ | e₁ <;> rcases k₂ with e₂ | e₂ | e₂ <;>
    first
    | exact absurd (e₁.trans e₂.symm) n₁
    | (rcases k₃ with e₃ | e₃ | e₃ <;>
        first
        | exact absurd (e₁.trans e₃.symm) n₂
        | exact absurd (e₂.trans e₃.symm) n₃
        | (rw [e₁] at b₁
           rw [e₂] at b₂
           rw [e₃] at b₃
           refine ⟨?_, ?_, ?_, fun hne => ?_, fun hne => ?_⟩
           all_goals
             first
             | exact absurd e₁.symm hne
             | exact absurd e₂.symm hne
             | linarith [h0 0, h0 1, h0 2, h0' 0, h0' 1, h0' 2]))

/-- Every point is in a piece. -/
theorem exists_pieceMap_eq (x : stdSimplex ℝ (Fin 3)) (m : Fin 3)
    (h₀ : x m ≤ x (m.succAbove 0)) (h₁ : x m ≤ x (m.succAbove 1)) :
    ∃ s q, pieceMap (m, s) q = x ∧ q 1 = 3 * x m := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 2, x (m.succAbove s.rev) ≤ x (m.succAbove s) :=
    (le_total (x (m.succAbove 0)) (x (m.succAbove 1))).elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩
  have hle : x m ≤ x (m.succAbove s.rev) := by fin_cases s <;> assumption
  have hsum : x m + x (m.succAbove s) + x (m.succAbove s.rev) = 1 := by
    have := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex x
    fin_cases m <;> fin_cases s <;>
      simp [Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> linarith
  have hm := stdSimplex.zero_le x m
  have hmem : ![x (m.succAbove s) - x (m.succAbove s.rev), 3 * x m,
      2 * (x (m.succAbove s.rev) - x m)] ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
  obtain ⟨c₁, c₂, c₃⟩ := pieceMap_apply (m, s) ⟨_, hmem⟩
  simp only [mk_apply] at c₁ c₂ c₃
  refine ⟨s, ⟨_, hmem⟩, ext_piece (m, s) ?_ ?_ ?_, by simp [mk_apply]⟩
  · exact c₁.trans (by simp)
  · exact c₂.trans (by simp)
  · exact c₃.trans (by simp)

/-- A piece read across the side. -/
theorem map_edgeTransfer_pieceMap {m : Fin 3} (m' : Fin 3) (s : Fin 2)
    {q : stdSimplex ℝ (Fin 3)} (hq : q 1 = 0) :
    pieceMap (m, s) q m = 0 ∧
      pieceMap (m', s) q = stdSimplex.map (edgeTransfer m m') (pieceMap (m, s) q) := by
  obtain ⟨a₁, a₂, a₃⟩ := pieceMap_apply (m, s) q
  obtain ⟨b₁, b₂, b₃⟩ := pieceMap_apply (m', s) q
  refine ⟨by rw [a₁, hq, zero_div], ext_piece (m', s) ?_ ?_ ?_⟩ <;>
    refine Eq.trans ?_ (map_perm_apply (edgeTransfer m m') _ _).symm
  · rw [(Equiv.symm_apply_eq _).2 (edgeTransfer_self m m').symm]
    exact b₁.trans a₁.symm
  · rw [(Equiv.symm_apply_eq _).2 (edgeTransfer_succAbove m m' s).symm]
    exact b₂.trans a₂.symm
  · rw [(Equiv.symm_apply_eq _).2 (edgeTransfer_succAbove m m' s.rev).symm]
    exact b₃.trans a₃.symm

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The pieces, by triangle, side and end. -/
def pieceIndex (n : ℕ) : Fin (n * 6) ≃ Fin n × (Fin 3 × Fin 2) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    ((finCongr (show 6 = 3 * 2 from rfl)).trans finProdFinEquiv.symm))

variable (tri : Fin n → C(stdSimplex ℝ (Fin 3), X)) (positive : Fin n → Bool)
  (mate : Fin n × Fin 3 → Fin n × Fin 3)

/-- The pieces in the space. -/
def pieceTri (t : Fin (n * 6)) : C(stdSimplex ℝ (Fin 3), X) :=
  (tri (pieceIndex n t).1).comp (pieceMap (pieceIndex n t).2)

/-- Their signs. -/
def piecePositive (t : Fin (n * 6)) : Bool :=
  let a := pieceIndex n t
  bif decide (a.2.2 = 0) then positive a.1 == decide (a.2.1 = 1)
    else !(positive a.1 == decide (a.2.1 = 1))

/-- Their gluing: opposite the corner in the triangle, opposite the centre across the side, and
opposite the middle along the spoke. -/
def pieceEdge (a : (Fin n × (Fin 3 × Fin 2)) × Fin 3) : (Fin n × (Fin 3 × Fin 2)) × Fin 3 :=
  ![((a.1.1, radiusPiece a.1.2), 0),
    (((mate (a.1.1, a.1.2.1)).1, ((mate (a.1.1, a.1.2.1)).2, a.1.2.2)), 1),
    ((a.1.1, spokePiece a.1.2), 2)] a.2

/-- The gluing of the pieces by number. -/
def pieceMate (a : Fin (n * 6) × Fin 3) : Fin (n * 6) × Fin 3 :=
  ((pieceIndex n).symm (pieceEdge mate (pieceIndex n a.1, a.2)).1,
    (pieceEdge mate (pieceIndex n a.1, a.2)).2)

variable {tri positive mate}

omit [TopologicalSpace X] in
/-- A point of an open triangle or open edge is identified only across that edge. -/
theorem eq_or_eq_mate (hmm : ∀ a, mate (mate a) = a) {i i' : Fin n} {x x' : stdSimplex ℝ (Fin 3)}
    (hx : (Finset.univ.filter fun r => x r = 0).card ≤ 1)
    (h : EqvGen (EdgeStep mate) (i, x) (i', x')) :
    (i = i' ∧ x = x') ∨ ∃ k, x k = 0 ∧ i' = (mate (i, k)).1 ∧
      x' = stdSimplex.map (edgeTransfer k (mate (i, k)).2) x := by
  let C : Fin n × stdSimplex ℝ (Fin 3) → Prop := fun z => (i = z.1 ∧ x = z.2) ∨ ∃ k, x k = 0 ∧
    z.1 = (mate (i, k)).1 ∧ z.2 = stdSimplex.map (edgeTransfer k (mate (i, k)).2) x
  have one : ∀ {j l}, x j = 0 → x l = 0 → j = l := fun {j l} hj hl =>
    Finset.card_le_one.1 hx j (by simp [hj]) l (by simp [hl])
  have closed : ∀ z z', EdgeStep mate z z' → C z → C z' := by
    intro z z' hz hC
    obtain ⟨k, hk, hi, hxz⟩ := exists_of_edgeStep hz
    rcases hC with ⟨rfl, rfl⟩ | ⟨l, hl, hl₁, hl₂⟩
    · exact Or.inr ⟨k, hk, hi, hxz⟩
    · have hkl : k = (mate (i, l)).2 := by
        have e : z.2 k = x ((edgeTransfer l (mate (i, l)).2).symm k) := by
          rw [hl₂, map_perm_apply]
        rw [hk] at e
        exact ((Equiv.symm_apply_eq _).1 (one e.symm hl)).trans (edgeTransfer_self _ _)
      have hm : mate (z.1, k) = (i, l) := by rw [hl₁, hkl, Prod.mk.eta, hmm]
      refine Or.inl ⟨(congrArg Prod.fst hm).symm.trans hi.symm, ?_⟩
      rw [hxz, hm, hl₂, hkl, stdSimplex.map_comp_apply]
      exact ((congrArg (fun f => stdSimplex.map f x)
        (funext fun r => edgeTransfer_trans _ _ r)).trans (stdSimplex.map_id_apply x)).symm
  have back : ∀ z z', EdgeStep mate z z' → EdgeStep mate z' z := by
    rintro z z' ⟨k, q, hz, rfl⟩
    refine ⟨(mate (z.1, k)).2, q, rfl, ?_⟩
    rw [Prod.mk.eta, hmm]
    exact Prod.ext rfl hz
  suffices H : ∀ z z', EqvGen (EdgeStep mate) z z' → (C z ↔ C z') from
    (H _ _ h).1 (Or.inl ⟨rfl, rfl⟩)
  intro z z' hz
  induction hz with
  | rel a b hab => exact ⟨closed a b hab, closed b a (back a b hab)⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [TopologicalSpace X] in
/-- Points of pieces of one triangle at one place are glued. -/
theorem eqvGen_piece_same {i : Fin n} {a b : Fin 3 × Fin 2} {q q' : stdSimplex ℝ (Fin 3)}
    (h : pieceMap a q = pieceMap b q') :
    EqvGen (EdgeStep (pieceMate mate)) ((pieceIndex n).symm (i, a), q)
      ((pieceIndex n).symm (i, b), q') := by
  obtain ⟨rfl, h₂, h₀⟩ := eq_of_pieceMap_eq h
  have step₀ : ∀ a, q 0 = 0 → EqvGen (EdgeStep (pieceMate mate))
      ((pieceIndex n).symm (i, a), q) ((pieceIndex n).symm (i, radiusPiece a), q) := by
    intro a hq
    obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq 0 q hq
    exact .rel _ _ ⟨0, u, hu.symm, by simp [pieceMate, pieceEdge, ← hu]⟩
  have step₂ : ∀ a, q 2 = 0 → EqvGen (EdgeStep (pieceMate mate))
      ((pieceIndex n).symm (i, a), q) ((pieceIndex n).symm (i, spokePiece a), q) := by
    intro a hq
    obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq 2 q hq
    exact .rel _ _ ⟨2, u, hu.symm, by simp [pieceMate, pieceEdge, ← hu]⟩
  have key : ∀ a : Fin 3 × Fin 2, (radiusPiece a).1 = a.1 ∧
      (radiusPiece a).1.succAbove (radiusPiece a).2 ≠ a.1.succAbove a.2 ∧
      (spokePiece (radiusPiece a)).1 ≠ a.1 ∧
      (spokePiece (radiusPiece a)).1.succAbove (spokePiece (radiusPiece a)).2 ≠
        a.1.succAbove a.2 ∧
      (radiusPiece (spokePiece a)).1 ≠ a.1 ∧
      (radiusPiece (spokePiece a)).1.succAbove (radiusPiece (spokePiece a)).2 ≠
        a.1.succAbove a.2 ∧
      (spokePiece (radiusPiece (spokePiece a))).1 ≠ a.1 ∧
      (spokePiece (radiusPiece (spokePiece a))).1.succAbove
        (spokePiece (radiusPiece (spokePiece a))).2 ≠ a.1.succAbove a.2 := by
    decide
  obtain ⟨-, r₀, sr₂, sr₀, rs₂, rs₀, srs₂, srs₀⟩ := key a
  rcases piece_hexagon a b with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl _
  · exact step₀ a (h₀ r₀.symm)
  · exact step₂ a (h₂ (spokePiece_spec a).2.2.1.symm)
  · exact .trans _ _ _ (step₀ a (h₀ sr₀.symm)) (step₂ _ (h₂ sr₂.symm))
  · exact .trans _ _ _ (step₂ a (h₂ rs₂.symm)) (step₀ _ (h₀ rs₀.symm))
  · exact .trans _ _ _ (.trans _ _ _ (step₂ a (h₂ srs₂.symm)) (step₀ _ (h₀ srs₀.symm)))
      (step₂ _ (h₂ srs₂.symm))

variable (h : IsClosedPattern tri positive mate)

include h in
/-- Equal points of pieces are glued. -/
theorem eqvGen_piece_of_eq {i i' : Fin n} {a a' : Fin 3 × Fin 2} {q q' : stdSimplex ℝ (Fin 3)}
    (e : tri i (pieceMap a q) = tri i' (pieceMap a' q')) :
    EqvGen (EdgeStep (pieceMate mate)) ((pieceIndex n).symm (i, a), q)
      ((pieceIndex n).symm (i', a'), q') := by
  suffices key : ∀ z z', EqvGen (EdgeStep mate) z z' → ∀ (a a' : Fin 3 × Fin 2)
      (q q' : stdSimplex ℝ (Fin 3)), pieceMap a q = z.2 → pieceMap a' q' = z'.2 →
      EqvGen (EdgeStep (pieceMate mate)) ((pieceIndex n).symm (z.1, a), q)
        ((pieceIndex n).symm (z'.1, a'), q') from
    key (i, pieceMap a q) (i', pieceMap a' q') (h.glued _ _ e) a a' q q' rfl rfl
  intro z z' hz
  induction hz with
  | rel z z' hz =>
    intro a a' q q' ha ha'
    obtain ⟨k, hk, hi, hx⟩ := exists_of_edgeStep hz
    have hle : ∀ r, z.2 k ≤ z.2 r := fun r => by rw [hk]; exact stdSimplex.zero_le z.2 r
    obtain ⟨s, u, hu, hu₁⟩ := exists_pieceMap_eq z.2 k (hle _) (hle _)
    rw [hk, mul_zero] at hu₁
    obtain ⟨-, hacross⟩ := map_edgeTransfer_pieceMap (m := k) (mate (z.1, k)).2 s hu₁
    refine .trans _ _ _ (eqvGen_piece_same (ha.trans hu.symm)) ?_
    obtain ⟨w, hw⟩ := stdSimplex.exists_map_succAbove_eq 1 u hu₁
    refine .trans _ _ _ (.rel _ ((pieceIndex n).symm ((mate (z.1, k)).1, ((mate (z.1, k)).2, s)), u)
      ⟨1, w, hw.symm, by simp [pieceMate, pieceEdge, ← hw]⟩) ?_
    rw [← hi]
    exact eqvGen_piece_same (hacross.trans (by rw [hu, ← hx, ha']))
  | refl z =>
    intro a a' q q' ha ha'
    exact eqvGen_piece_same (ha.trans ha'.symm)
  | symm z z' _ ih =>
    intro a a' q q' ha ha'
    exact .symm _ _ (ih a' a q' q ha' ha)
  | trans z z' z'' _ _ ih₁ ih₂ =>
    intro a a' q q' ha ha'
    obtain ⟨m, hm⟩ := exists_least z'.2
    obtain ⟨s, u, hu, -⟩ := exists_pieceMap_eq z'.2 m hm.1 hm.2
    exact .trans _ _ _ (ih₁ a (m, s) q u ha hu) (ih₂ (m, s) a' u q' hu ha')

include h in
/-- **The pieces of a closed pattern are a closed pattern.** -/
theorem IsClosedPattern.pieces :
    IsClosedPattern (pieceTri tri) (piecePositive positive) (pieceMate mate) where
  mate_mate := by
    intro a
    obtain ⟨t, j⟩ := a
    obtain ⟨⟨i, a⟩, rfl⟩ := (pieceIndex n).symm.surjective t
    fin_cases j <;> simp [pieceMate, pieceEdge, h.mate_mate, (spokePiece_spec a).1,
      (spokePiece_spec a).2.2.2.2.1]
  mate_ne := by
    intro a e
    obtain ⟨t, j⟩ := a
    obtain ⟨⟨i, a⟩, rfl⟩ := (pieceIndex n).symm.surjective t
    fin_cases j <;> simp [pieceMate, pieceEdge] at e
    · exact (spokePiece_spec a).2.2.2.2.2 e
    · obtain ⟨e₁, e₂⟩ := e
      exact h.mate_ne (i, a.1) (Prod.ext e₁ (congrArg Prod.fst e₂))
    · exact (spokePiece_spec a).2.1 e
  tri_edge := by
    intro b w
    obtain ⟨t, j⟩ := b
    obtain ⟨⟨i, a⟩, rfl⟩ := (pieceIndex n).symm.surjective t
    have z := stdSimplex.map_succAbove_apply_self j w
    fin_cases j <;> simp only [pieceTri, pieceMate, pieceEdge, Equiv.apply_symm_apply,
      ContinuousMap.comp_apply] <;> simp
    · exact congrArg (tri i) (pieceMap_radius a z).symm
    · obtain ⟨hz, hacross⟩ := map_edgeTransfer_pieceMap (m := a.1) (mate (i, a.1)).2 a.2 z
      exact (h.tri_transfer hz).trans (congrArg _ hacross.symm)
    · exact congrArg (tri i) (pieceMap_spoke a z).symm
  direction := by
    intro b
    obtain ⟨t, j⟩ := b
    obtain ⟨⟨i, a⟩, rfl⟩ := (pieceIndex n).symm.surjective t
    have r₀ : ∀ (P : Bool) (a : Fin 3 × Fin 2),
        (bif decide (a.2 = 0) then P == decide (a.1 = 1) else !(P == decide (a.1 = 1))) =
          !(bif decide ((radiusPiece a).2 = 0) then P == decide ((radiusPiece a).1 = 1)
            else !(P == decide ((radiusPiece a).1 = 1))) := by decide
    have r₂ : ∀ (P : Bool) (a : Fin 3 × Fin 2),
        (bif decide (a.2 = 0) then P == decide (a.1 = 1) else !(P == decide (a.1 = 1))) =
          !(bif decide ((spokePiece a).2 = 0) then P == decide ((spokePiece a).1 = 1)
            else !(P == decide ((spokePiece a).1 = 1))) := by decide
    have d := h.direction (i, a.1)
    dsimp only at d
    fin_cases j <;> simp [piecePositive, pieceMate, pieceEdge]
    · rw [r₀ (positive i) a]
    · rw [d]; cases decide (a.2 = 0) <;> simp
    · rw [r₂ (positive i) a]
  glued := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ e
    have := eqvGen_piece_of_eq h (i := (pieceIndex n t).1) (a := (pieceIndex n t).2)
      (i' := (pieceIndex n t').1) (a' := (pieceIndex n t').2) e
    simpa using this
  surjective p := by
    obtain ⟨i, x, rfl⟩ := h.surjective p
    obtain ⟨m, hm⟩ := exists_least x
    obtain ⟨s, q, hq, -⟩ := exists_pieceMap_eq x m hm.1 hm.2
    exact ⟨(pieceIndex n).symm (i, (m, s)), q, by simp [pieceTri, hq]⟩

end FieldTheoryResults.DeltaSurface

end
