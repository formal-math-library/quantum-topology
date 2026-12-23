import Canon.Bridge.Proofs.ShadowStateSum.Rows.Fingers

/-!
# The arcs join equal strands

The used slots at the fingers of a block of a triangulated shadow are those of its shape, and
each used arc has at its two ends the strand of its triangle, leaving at the one and arriving at
the other.

## Main results

* `Canon.ShadowRow.isSideSlot_blockSide`: the slots.
* `Canon.ShadowRow.sideStrand_endAt`: the strands at the ends of the arcs.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines
open Geometry.SimplicialComplex.ShadowPicture

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T)

/-- The ends of the three nested arcs of a theta. -/
theorem thetaPattern_endAt (a c : Bool) (j : Fin 3) :
    (thetaPattern a c).endAt (j.castLE (by decide)) false =
        (0, cond a ![3, 2, 1] ![2, 1, 0] j) ∧
      (thetaPattern a c).endAt (j.castLE (by decide)) true =
        (1, cond c ![1, 2, 3] ![0, 1, 2] j) := by
  revert a c j; decide

/-- The ends of the three arcs of a cross. -/
theorem crossPattern_endAt (high a c : Bool) (j : Fin 3) :
    (crossPattern high a c).endAt (j.castLE (by decide)) false =
        (0, cond a ![3, 2, 1] ![2, 1, 0] j) ∧
      (crossPattern high a c).endAt (j.castLE (by decide)) true =
        (1, cond c ![1, 2, 3] ![0, 1, 2] (cond high ![0, 2, 1] ![1, 0, 2] j)) := by
  revert high a c j; decide

theorem spreadThree_start {α : Type*} (a : Bool) (f : Fin 3 → α) (j : Fin 3) :
    spreadThree a f (cond a ![3, 2, 1] ![2, 1, 0] j) = f j.rev := by
  cases a <;> fin_cases j <;> rfl

theorem spreadThree_finish {α : Type*} (c : Bool) (f : Fin 3 → α) (j : Fin 3) :
    spreadThree c f (cond c ![1, 2, 3] ![0, 1, 2] j) = f j := by
  cases c <;> fin_cases j <;> rfl

include hK in
/-- The used slots at a finger are those of the shape. -/
theorem isSideSlot_blockSide {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (m : Fin 4) :
    IsSideSlot ε F (blockSide ε F ξ k) m ↔ m ∈ (blockShape ε F ξ).strands k := by
  classical
  cases ξ with
  | pairCore v =>
    have hfl := fun i ↦ (pairGerm_flags F v (F.pairNumbering v.1 i)).2
    have h := fun i ↦ (hasBundle_core ε F (v.germ F i)).1 m
    simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa [blockSide, fingerKey, blockShape, RowShape.strands, PairVertex.germ, hfl] using h 0
    · simpa [blockSide, fingerKey, blockShape, RowShape.strands, PairVertex.germ, hfl] using h 1
  | trueCore v part =>
    have hfl := fun p ↦ (trueGerm_flags F v p).2
    have h := fun p ↦ (hasBundle_core ε F (v.germ F p)).1 m
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [TrueVertex.germ, hfl] at h0 h1 h2 h3
    fin_cases part <;> simp [blockFingers, blockShape, RowShape.fingers] at hk <;>
      rcases hk with rfl | rfl | rfl <;>
      simp [blockSide, fingerKey, blockShape, RowShape.strands, IsSideSlot, jointSlots,
        TrueVertex.germ] at h0 h1 h2 h3 ⊢ <;>
      simp [*]
  | step g j =>
    have hi := (hasBundle_inner ε F g j).1 m
    have ho := (hasBundle_outer ε F g j).1 m
    by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid
    · have hb := get_mid_bounds ε F g j hm
      have hif : innerFlag F g j = false := by simp [innerFlag, hb.1.ne']
      have hof : outerFlag ε F g j = true := decide_eq_true (.inl hb.2)
      have hn := (hasBundle_sectorNode ε F hK g j hm rfl).1 m
      rw [blockFingers_step, if_pos hm] at hk
      simp only [innerFinger, outerFinger, hm, if_true] at hi ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simpa [-List.get_eq_getElem, blockShape, hm, RowShape.strands, hof] using ho
      · simpa [-List.get_eq_getElem, blockShape, hm, RowShape.strands] using hn
      · simpa [-List.get_eq_getElem, blockShape, hm, RowShape.strands, hif] using hi
    · rw [blockFingers_step, if_neg hm] at hk
      simp only [innerFinger, outerFinger, hm, if_false] at hi ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hs : (germSteps ε F g.1.1 g.1.2).get j with _ | high | _
      · rcases hk with rfl | rfl
        · simpa [-List.get_eq_getElem, blockShape, hs, RowShape.strands] using hi
        · simpa [-List.get_eq_getElem, blockShape, hs, RowShape.strands] using ho
      · rcases hk with rfl | rfl
        · simpa [-List.get_eq_getElem, blockShape, hs, RowShape.strands] using hi
        · simpa [-List.get_eq_getElem, blockShape, hs, RowShape.strands] using ho
      · exact absurd hs hm
  | sector s i =>
    obtain ⟨h0, h1, h2⟩ := hasBundle_sector ε F hK s i
    simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    exacts [h0.1 m, h1.1 m, h2.1 m]
  | disc v i =>
    obtain ⟨h0, h1, h2⟩ := hasBundle_disc ε F hK v i
    simp only [blockFingers, blockShape, RowShape.fingers, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    exacts [h0.1 m, h1.1 m, h2.1 m]

include hK in
/-- The strands at the ends of the used arcs. -/
theorem sideStrand_endAt (ξ : RowBlock ε F) {j : Fin 10}
    (hj : (j : ℕ) < (blockShape ε F ξ).arcCount) (e : Bool) :
    sideStrand ε F (blockSide ε F ξ ((blockShape ε F ξ).pattern.endAt j e).1)
        ((blockShape ε F ξ).pattern.endAt j e).2 =
      if e then flipStrand (arcStrand ε F ξ j) else arcStrand ε F ξ j := by
  classical
  cases ξ with
  | pairCore v =>
    have hfl := fun i ↦ pairGerm_flags F v (F.pairNumbering v.1 i)
    obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j'.castLE (by decide) = j := ⟨⟨j, hj⟩, rfl⟩
    have h := fun i ↦ (hasBundle_core ε F (v.germ F i)).2
    have hcore : ∀ i k, coreLeg ε F (v.germ F i) k = fullLeg ε F (v.germ F i) k := fun i k ↦ by
      rw [coreLeg_eq, if_neg (show ¬IsTurnedGerm F (v.germ F i).1.1 (v.germ F i).1.2 from (hfl i).1)]
      rfl
    simp only [PairVertex.germ, (hfl _).2, Bool.not_false] at h
    have harc : arcStrand ε F (.pairCore v) (j.castLE (by decide)) =
        flipStrand (coreLeg ε F (v.germ F 0) j) := by
      fin_cases j <;> rfl
    rw [harc]
    cases e
    · simp only [blockShape, RowShape.pattern, (thetaPattern_endAt true true j).1]
      rw [show blockSide ε F (.pairCore v) 0 = coreSide ε F (v.germ F 0) by
        simp [blockSide, fingerKey], PairVertex.germ, h 0, spreadThree_start]
      simp
    · simp only [blockShape, RowShape.pattern, (thetaPattern_endAt true true j).2]
      rw [show blockSide ε F (.pairCore v) 1 = coreSide ε F (v.germ F 1) by
        simp [blockSide, fingerKey], PairVertex.germ, h 1, spreadThree_finish]
      change flipStrand (coreLeg ε F (v.germ F 1) j.rev) = _
      rw [hcore, fullLeg_pair ε F hK, hcore]
      simp
  | trueCore v part =>
    have hfl := fun p ↦ trueGerm_flags F v p
    have hcore : ∀ p k, coreLeg ε F (v.germ F p) k =
        fullLeg ε F (v.germ F p) ((if (2 : Fin 4) ≤ p then ![1, 2, 0] else id) k) := fun p k ↦ by
      rw [coreLeg_eq]
      by_cases h : (2 : Fin 4) ≤ p <;> simp [TrueVertex.germ, (hfl p).1, h]
    have hb : ∀ p, sideStrand ε F (coreSide ε F (v.germ F p)) =
        spreadThree (!decide (p = 1 ∨ p = 2)) fun k ↦ flipStrand (coreLeg ε F (v.germ F p) k.rev) :=
      fun p ↦ by rw [(hasBundle_core ε F (v.germ F p)).2]; simp only [TrueVertex.germ, (hfl p).2]
    have c01 := fullLeg_true ε F hK v (p := 0) (q := 1) (i := 2) (j := 0) (by decide) (by decide)
    have c02 := fullLeg_true ε F hK v (p := 0) (q := 2) (i := 0) (j := 2) (by decide) (by decide)
    have c03 := fullLeg_true ε F hK v (p := 0) (q := 3) (i := 1) (j := 2) (by decide) (by decide)
    have c12 := fullLeg_true ε F hK v (p := 1) (q := 2) (i := 2) (j := 0) (by decide) (by decide)
    have c13 := fullLeg_true ε F hK v (p := 1) (q := 3) (i := 1) (j := 1) (by decide) (by decide)
    have c23 := fullLeg_true ε F hK v (p := 2) (q := 3) (i := 1) (j := 0) (by decide) (by decide)
    fin_cases part <;>
      simp [blockShape, RowShape.arcCount] at hj <;>
      fin_cases j <;> first | (simp at hj; done) |
      cases e <;>
      simp [blockShape, RowShape.pattern, barPattern, shiftPattern, slotAt, blockSide, fingerKey,
        arcStrand, barStrands, hb, spreadThree, sideStrand_true, sideStrand_false, jointStrand,
        flipStrand_flipStrand, Fin.rev, hcore, c01, c02, c03, c12, c13, c23]
  | step g n =>
    have hi := (hasBundle_inner ε F g n).2
    have ho := (hasBundle_outer ε F g n).2
    have hstate : stateAt ε F g.1.1 g.1.2 n =
        ((germSteps ε F g.1.1 g.1.2).get n).apply (stateAt ε F g.1.1 g.1.2 (n + 1)) :=
      stateFrom_eq_apply _ _ n
    by_cases hm : (germSteps ε F g.1.1 g.1.2).get n = .mid
    · have hb := get_mid_bounds ε F g n hm
      have hif : innerFlag F g n = false := by simp [innerFlag, hb.1.ne']
      have hof : outerFlag ε F g n = true := decide_eq_true (.inl hb.2)
      have hn := (hasBundle_sectorNode ε F hK g n hm rfl).2
      have hs := hasSector_of_get_mid ε F g n hm
      have hp := (midStep_spec _ _ (bijective_edgeOrder F g) n hm).2.2.2
      obtain ⟨hi0, -⟩ := (bijective_stateFrom_order _ _ (bijective_edgeOrder F g)
        (⟨(n : ℕ) + 1, Nat.succ_lt_succ n.2⟩ : Fin ((germSteps ε F g.1.1 g.1.2).length + 1)))
      change (stateAt ε F g.1.1 g.1.2 (n + 1)).passed
        ((stateAt ε F g.1.1 g.1.2 (n + 1)).order 0) = false at hp
      change Function.Injective (stateAt ε F g.1.1 g.1.2 (n + 1)).order at hi0
      rw [hm] at hstate
      simp only [innerFinger, outerFinger, hm, if_true, hif, hof] at hi ho
      have h10 := hi0.ne (show (1 : Fin 3) ≠ 0 by decide)
      have h20 := hi0.ne (show (2 : Fin 3) ≠ 0 by decide)
      obtain ⟨hj', hj⟩ : (blockShape ε F (.step g n)) = .mid ∧ (j : ℕ) < 4 := by
        have : blockShape ε F (.step g n) = .mid := by
          simp [-List.get_eq_getElem, blockShape, hm]
        exact ⟨this, by simpa [this, RowShape.arcCount] using hj⟩
      rw [hj']
      fin_cases j <;> first | (simp at hj; done) |
        cases e <;>
        simp [-List.get_eq_getElem, RowShape.pattern, thetaMidPattern, slotAt, arcStrand, hm, hi,
          ho, hn, spreadThree, doubleStrand, Fin.rev, legStrand, hstate, GermStep.apply, hp, hs.1,
          h10, h20, flipStrand]
    · simp only [innerFinger, outerFinger, hm, if_false] at hi ho
      rcases hs : (germSteps ε F g.1.1 g.1.2).get n with _ | high | _
      · have hj' : blockShape ε F (.step g n) =
            .theta (innerFlag F g n) (outerFlag ε F g n) := by
          simp [-List.get_eq_getElem, blockShape, hs]
        rw [hj'] at hj ⊢
        obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j'.castLE (by decide) = j := ⟨⟨j, hj⟩, rfl⟩
        rw [hs] at hstate
        have harc : arcStrand ε F (.step g n) (j.castLE (by decide)) =
            legStrand ε F g (stateAt ε F g.1.1 g.1.2 n) j.rev := by
          fin_cases j <;> simp [-List.get_eq_getElem, arcStrand, hm, Fin.rev]
        rw [harc]
        cases e
        · simp only [RowShape.pattern, (thetaPattern_endAt _ _ j).1, hi, spreadThree_start]
          rfl
        · simp only [RowShape.pattern, (thetaPattern_endAt _ _ j).2, ho, spreadThree_finish,
            hstate]
          rfl
      · have hj' : blockShape ε F (.step g n) =
            .cross high (innerFlag F g n) (outerFlag ε F g n) := by
          simp [-List.get_eq_getElem, blockShape, hs]
        rw [hj'] at hj ⊢
        obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j'.castLE (by decide) = j := ⟨⟨j, hj⟩, rfl⟩
        rw [hs] at hstate
        have harc : arcStrand ε F (.step g n) (j.castLE (by decide)) =
            legStrand ε F g (stateAt ε F g.1.1 g.1.2 n) j.rev := by
          fin_cases j <;> simp [-List.get_eq_getElem, arcStrand, hm, Fin.rev]
        rw [harc]
        cases e
        · simp only [RowShape.pattern, (crossPattern_endAt high _ _ j).1, hi, spreadThree_start]
          rfl
        · simp only [RowShape.pattern, (crossPattern_endAt high _ _ j).2, ho, spreadThree_finish,
            hstate]
          cases high <;> fin_cases j <;>
            simp [GermStep.apply, legStrand, Fin.rev, flipStrand, Equiv.swap_apply_def]
      · exact absurd hs hm
  | sector s i =>
    obtain ⟨⟨-, h0⟩, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hasBundle_sector ε F hK s i
    simp [blockShape, RowShape.arcCount] at hj
    fin_cases j <;> first | (simp at hj; done) |
      cases e <;>
      simp [blockShape, RowShape.pattern, circlePattern, slotAt, arcStrand, circleStrands, h0, h1,
        h2, doubleStrand, flipStrand]
  | disc v i =>
    obtain ⟨⟨-, h0⟩, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hasBundle_disc ε F hK v i
    simp [blockShape, RowShape.arcCount] at hj
    fin_cases j <;> first | (simp at hj; done) |
      cases e <;>
      simp [blockShape, RowShape.pattern, circlePattern, slotAt, arcStrand, circleStrands, h0, h1,
        h2, doubleStrand, flipStrand]

end Canon.ShadowRow
