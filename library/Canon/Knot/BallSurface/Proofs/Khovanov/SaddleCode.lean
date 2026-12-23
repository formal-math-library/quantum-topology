/-
Saddles between two edges on coded generators.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.CubeCode
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves

/-!
# Saddles and functionals on codes

The image of a coded chain under a saddle between two edges is again a computation with numbers.

## Main results

* `FarFloer.HaydenSundberg.saddleChains_codeChain`.
-/

noncomputable section

open Canon Canon.LinkHomology Function

namespace FarFloer.HaydenSundberg

/-- The terms of the saddle between the edges at the slots `x` and `u` of a chain of valid
codes; `E'` is the table of the edges after the saddle. -/
def saddleTerms (E E' n f x u : ℕ) : List (Code × ℤ) → Option (List (Code × ℤ))
  | [] => some []
  | t :: ts =>
    if isValidCode E n f t.1 then
      (moveImage (circleMask E n t.1.1 x) (circleMask E n t.1.1 u) (circleMask E' n t.1.1 x)
        (circleMask E' n t.1.1 u) x u u t.1.2).bind fun L =>
          (saddleTerms E E' n f x u ts).map (L.map (fun o => ((t.1.1, o), t.2)) ++ ·)
    else none

variable {R : Type*} [CommRing R]

/-- **The saddle of a coded chain.** -/
theorem saddleChains_codeChain {D : LinkDiagram} {x u : Fin D.numCrossings × Fin 4}
    {hx : D.isOutgoing x = true} {hu : D.isOutgoing u = true} {ne : x ≠ u}
    {hb : D.CanBand x u} {E E' : ℕ} (hE : ReadsEdges D.toUnorientedDiagram E)
    (hE' : ReadsEdges (D.saddle (.betweenEdges x u hx hu ne hb)).toUnorientedDiagram E') :
    ∀ {L L' : List (Code × ℤ)},
      saddleTerms E E' D.numCrossings D.numFreeCircles (slotIndex x) (slotIndex u) L = some L' →
        saddleChains R 0 0 (.betweenEdges x u hx hu ne hb) (codeChain R D.toUnorientedDiagram L) =
          codeChain R (D.saddle (.betweenEdges x u hx hu ne hb)).toUnorientedDiagram L'
  | [], L', h => by
    obtain rfl : [] = L' := Option.some.inj h
    rw [codeChain_eq_zero (L := []) rfl, map_zero, codeChain_eq_zero (L := []) rfl]
  | t :: ts, L', h => by
    classical
    rw [saddleTerms] at h
    split at h
    swap
    · simp at h
    next hv =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L₁, h₁, L₂, h₂, rfl⟩ := h
    obtain ⟨g, hg, hsingle⟩ := exists_codeChain_singleton (R := R) hE hv
    rw [← List.singleton_append, codeChain_append, map_add, hsingle, map_smul,
      saddleChains_codeChain hE hE' h₂, codeChain_append]
    congr 1
    funext g'
    rw [Pi.smul_apply, saddleChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    simp only [Matrix.col_apply, Matrix.of_apply, smul_eq_mul, codeChain, coefficientOf_map_pair]
    have hB : IsStateMask g.state t.1.1 := hg ▸ generatorCode_state g
    have hB' := generatorCode_state g'
    have hstate : t.1.1 = (generatorCode g').1 ↔
        @Eq (Finset (Fin D.numCrossings)) g'.state g.state := by
      refine ⟨fun e => Finset.ext fun i => ?_, fun e => Nat.eq_of_testBit_eq fun i => ?_⟩
      · exact decide_eq_decide.1
          ((hB'.testBit_eq i).symm.trans (
            (congrArg (Nat.testBit · i) e).symm.trans (hB.testBit_eq i)))
      · rcases lt_or_ge i D.numCrossings with hi | hi
        · refine (hB.testBit_eq ⟨i, hi⟩).trans (Eq.trans ?_ (hB'.testBit_eq ⟨i, hi⟩).symm)
          exact decide_eq_decide.2 (by rw [e]; rfl)
        · rw [Nat.testBit_lt_two_pow (hB.lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hi)),
            Nat.testBit_lt_two_pow (hB'.lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hi))]
    by_cases hs : @Eq (Finset (Fin D.numCrossings)) g'.state g.state
    · have key := frobeniusEdge_eq_count (R := R) (exists_pointIndex_eq D.toUnorientedDiagram)
        (c := D.circleOf g.state)
        (c' := (D.saddle (.betweenEdges x u hx hu ne hb)).circleOf g'.state)
        (a := .inl x) (b := .inl u) (a' := .inl x) (b' := .inl u) (l := g.label) (l' := g'.label)
        (hg ▸ generatorCode_label g) (generatorCode_label g')
        (isCircleMask_circleMask hE hB _) (isCircleMask_circleMask hE hB _)
        (isCircleMask_circleMask hE' (hstate.2 hs ▸ hB') _)
        (isCircleMask_circleMask hE' (hstate.2 hs ▸ hB') _) (L := L₁) h₁
      rw [if_pos (hstate.2 hs), Int.cast_mul, Int.cast_natCast, ← key]
      congr 1
      have hagree : AgreeAway (D.circleOf g.state)
          ((D.saddle (.betweenEdges x u hx hu ne hb)).circleOf g'.state) (.inl x) (.inl u)
          g.label g'.label ↔ AgreeOffBand (.betweenEdges x u hx hu ne hb) g g' :=
        ⟨fun H => ⟨hs, H⟩, fun H => H.2⟩
      simp only [frobeniusEdge, hagree]
      rfl
    · rw [if_neg fun e => hs (hstate.1 e), if_neg fun H => hs H.1, mul_zero, Int.cast_zero]

end FarFloer.HaydenSundberg

end
