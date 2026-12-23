/-
The twisted arcs of a word are the arcs of the twisted word.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Cancel
import Canon.Lemmas.BorderedFloer.CurveTwist.TwistWord
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding

/-!
# The twist of the type D structure of a word

The pieces after the twist are the steps of the twisted word, in order, and the arcs and their
matrices correspond.  So the box product of the twist with the type D structure of a word is that
of the twisted word with the same local system.

## Main results

* `BorderedFloer.CurveTwist.isHomotopyEquivalent_twist_wordArcs`
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open CurveUniqueness CurvePairing

/-- Whether the middle one of three steps is at a cut. -/
def IsCutStep (p d q : ZMod 4) : Prop :=
  IsPair d q ∨ IsPair p d

instance (p d q : ZMod 4) : Decidable (IsCutStep p d q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A block of two steps replaces an uncut step in `ι₀`. -/
theorem blockWord_uncut : ∀ (p d q : ZMod 4) (o : Fin (blockWord p d q).length),
    o.val + 1 < (blockWord p d q).length → d ≠ p + 2 → q ≠ d + 2 →
      stepIdem d = 0 ∧ ¬ IsCutStep p d q := by
  decide

/-- In a block of two steps both go on from their high ends or both from their low ones. -/
theorem blockWord_inside : ∀ (p d q : ZMod 4) (o : Fin (blockWord p d q).length)
    (ho : o.val + 1 < (blockWord p d q).length),
    (stepIdem (blockWord p d q)[o.val] = stepIdem d ∧
        headsHigh (blockWord p d q)[o.val] = true ∧
        stepIdem (blockWord p d q)[o.val + 1] ≠ stepIdem d ∧
        headsHigh (blockWord p d q)[o.val + 1] = true) ∨
      (stepIdem (blockWord p d q)[o.val] ≠ stepIdem d ∧
        headsHigh (blockWord p d q)[o.val] = false ∧
        stepIdem (blockWord p d q)[o.val + 1] = stepIdem d ∧
        headsHigh (blockWord p d q)[o.val + 1] = false) := by
  decide

/-- The last step of a block. -/
theorem blockWord_last : ∀ (p d q : ZMod 4) (o : Fin (blockWord p d q).length),
    d ≠ p + 2 → q ≠ d + 2 → o.val + 1 = (blockWord p d q).length →
    (stepIdem (blockWord p d q)[o.val] = stepIdem d ∧
        headsHigh (blockWord p d q)[o.val] = headsHigh d ∧
        ((d = 3 ∧ q = 2) ↔ (headsHigh d = true ∧ stepIdem d = 0)) ∧
        ((d = 3 ∧ q = 2) → IsCutStep p d q)) ∨
      (stepIdem (blockWord p d q)[o.val] ≠ stepIdem d ∧
        headsHigh (blockWord p d q)[o.val] = true ∧ headsHigh d = true ∧ ¬ (d = 3 ∧ q = 2)) := by
  decide

variable {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2))

/-- The steps before and after a step do not undo it. -/
theorem isReducedWord_neighbours (hw : IsReducedWord w) (i : Fin (k + 1)) :
    w i ≠ w (i - 1) + 2 ∧ w (i + 1) ≠ w i + 2 := by
  refine ⟨?_, hw i⟩
  have := hw (i - 1)
  rwa [sub_add_cancel] at this

/-- The pieces at cuts are the steps at pairs. -/
theorem isCut_wordArcs_iff (i : Fin (k + 1)) :
    (wordArcs w hw Φ).IsCut i ↔ IsCutStep (w (i - 1)) (w i) (w (i + 1)) := by
  have key : ∀ p d q : ZMod 4, d ≠ p + 2 → q ≠ d + 2 →
      ((if true = headsHigh d then !headsHigh q else headsHigh p) = true ↔ IsCutStep p d q) := by
    decide
  obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw i
  rw [← key _ _ _ h₁ h₂]
  show (wordArc w (i, true)).2 = true ↔ _
  simp only [wordArc]
  split_ifs with h <;> rfl

/-- The piece of a step of the twisted word. -/
def letterPiece (x : (i : Fin (k + 1)) × Fin (blockLength w i)) :
    (wordArcs w hw Φ).TwistPiece :=
  have key : ∀ (p d q : ZMod 4), d ≠ p + 2 → q ≠ d + 2 → ∀ o : Fin (blockWord p d q).length,
      (stepIdem (blockWord p d q)[o.val] = stepIdem d → stepIdem d = 0 ∨ ¬ IsCutStep p d q) ∧
        (stepIdem (blockWord p d q)[o.val] ≠ stepIdem d → stepIdem d = 0 ∧ ¬ IsCutStep p d q) := by
    decide
  if h : stepIdem ((block' w x.1)[x.2.val]'x.2.isLt) = stepIdem (w x.1) then
    .inl ⟨x.1, ((key _ _ _ (isReducedWord_neighbours hw _).1 (isReducedWord_neighbours hw _).2
      x.2).1 h).imp id fun hc hcut => hc ((isCut_wordArcs_iff hw Φ _).1 hcut)⟩
  else
    .inr ⟨x.1, ((key _ _ _ (isReducedWord_neighbours hw _).1 (isReducedWord_neighbours hw _).2
      x.2).2 h).imp id fun hc hcut => hc ((isCut_wordArcs_iff hw Φ _).1 hcut)⟩

/-- The piece keeps the handle of the step. -/
theorem twistPieceIdem_letterPiece (x : (i : Fin (k + 1)) × Fin (blockLength w i)) :
    (wordArcs w hw Φ).twistPieceIdem (letterPiece hw Φ x) =
      stepIdem ((block' w x.1)[x.2.val]'x.2.isLt) := by
  have key : ∀ (p d q : ZMod 4), ∀ o : Fin (blockWord p d q).length,
      stepIdem (blockWord p d q)[o.val] ≠ stepIdem d → stepIdem (blockWord p d q)[o.val] = 1 := by
    decide
  unfold letterPiece
  split_ifs with h
  · exact h.symm
  · exact (key _ _ _ x.2 h).symm

/-- The pieces after the twist are the steps of the twisted word. -/
theorem letterPiece_bijective : Function.Bijective (letterPiece hw Φ) := by
  have keyInj : ∀ (p d q : ZMod 4) (o o' : Fin (blockWord p d q).length),
      (stepIdem (blockWord p d q)[o.val] = stepIdem d ↔
        stepIdem (blockWord p d q)[o'.val] = stepIdem d) → o = o' := by
    decide
  have keyFirst : ∀ p d q : ZMod 4, d ≠ p + 2 → q ≠ d + 2 →
      stepIdem d = 0 ∨ ¬ IsCutStep p d q →
      ∃ o : Fin (blockWord p d q).length, stepIdem (blockWord p d q)[o.val] = stepIdem d := by
    decide
  have keySecond : ∀ p d q : ZMod 4, d ≠ p + 2 → q ≠ d + 2 →
      stepIdem d = 0 ∧ ¬ IsCutStep p d q →
      ∃ o : Fin (blockWord p d q).length, stepIdem (blockWord p d q)[o.val] ≠ stepIdem d := by
    decide
  constructor
  · rintro ⟨i, o⟩ ⟨j, o'⟩ h
    unfold letterPiece at h
    obtain rfl : i = j := by split_ifs at h <;> simp_all
    refine congrArg (Sigma.mk i) (keyInj _ _ _ o o' ?_)
    split_ifs at h with h₁ h₂ h₂
    · exact iff_of_true h₁ h₂
    · exact iff_of_false h₁ h₂
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw i
      obtain ⟨o, ho⟩ := keyFirst _ _ _ h₁ h₂
        (hi.imp id fun hc hcut => hc ((isCut_wordArcs_iff hw Φ i).2 hcut))
      exact ⟨⟨i, o⟩, dif_pos ho⟩
    · obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw i
      obtain ⟨o, ho⟩ := keySecond _ _ _ h₁ h₂
        (hi.imp id fun hc hcut => hc ((isCut_wordArcs_iff hw Φ i).2 hcut))
      exact ⟨⟨i, o⟩, dif_neg ho⟩

/-- The arc after a step inside a block. -/
theorem twistArc_inside (i : Fin (k + 1)) (o : Fin (blockLength w i))
    (ho : o.val + 1 < blockLength w i) :
    let P := wordArcs w hw Φ
    let e : P.TwistPiece × Bool :=
      (letterPiece hw Φ ⟨i, o⟩, headsHigh ((block' w i)[o.val]'o.isLt))
    P.twistArc e = (letterPiece hw Φ ⟨i, ⟨o.val + 1, ho⟩⟩,
        !headsHigh ((block' w i)[o.val + 1]'ho)) ∧
      P.twistGlue e = 1 := by
  obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw i
  obtain ⟨h0, hc⟩ := blockWord_uncut _ _ _ o ho h₁ h₂
  have hc' : ¬ (wordArcs w hw Φ).IsCut i := fun h => hc ((isCut_wordArcs_iff hw Φ i).1 h)
  have h0' : (wordArcs w hw Φ).idem i = 0 := h0
  rcases blockWord_inside _ _ _ o ho with ⟨a₁, b₁, a₂, b₂⟩ | ⟨a₁, b₁, a₂, b₂⟩
  · have e₁ : letterPiece hw Φ ⟨i, o⟩ = .inl ⟨i, .inl h0'⟩ := dif_pos a₁
    have e₂ : letterPiece hw Φ ⟨i, ⟨o.val + 1, ho⟩⟩ = .inr ⟨i, h0', hc'⟩ := dif_neg a₂
    simp only [e₁, e₂]
    rw [show headsHigh ((block' w i)[o.val]'o.isLt) = true from b₁,
      show headsHigh ((block' w i)[o.val + 1]'ho) = true from b₂]
    simp [Arcs.twistArc, Arcs.twistGlue, Arcs.IsInternal, Arcs.internalPartner, h0', hc']
  · have e₁ : letterPiece hw Φ ⟨i, o⟩ = .inr ⟨i, h0', hc'⟩ := dif_neg a₁
    have e₂ : letterPiece hw Φ ⟨i, ⟨o.val + 1, ho⟩⟩ = .inl ⟨i, .inl h0'⟩ := dif_pos a₂
    simp only [e₁, e₂]
    rw [show headsHigh ((block' w i)[o.val]'o.isLt) = false from b₁,
      show headsHigh ((block' w i)[o.val + 1]'ho) = false from b₂]
    simp [Arcs.twistArc, Arcs.twistGlue, Arcs.IsInternal, Arcs.internalPartner]

/-- The last step of a block continues the arc after the step, or after the next one at a pair
starting with right. -/
theorem source_last (i : Fin (k + 1)) (o : Fin (blockLength w i))
    (ho : o.val + 1 = blockLength w i) :
    let P := wordArcs w hw Φ
    let e : P.TwistPiece × Bool :=
      (letterPiece hw Φ ⟨i, o⟩, headsHigh ((block' w i)[o.val]'o.isLt))
    ¬ P.IsInternal e ∧
      if w i = 3 ∧ w (i + 1) = 2 then
        P.source e = (i + 1, headsHigh (w (i + 1))) ∧
          P.detour e = transposeUnit (arcMatrix Φ i)
      else P.source e = (i, headsHigh (w i)) ∧ P.detour e = 1 := by
  obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw i
  rcases blockWord_last _ _ _ o h₁ h₂ ho with ⟨a₁, b₁, hiff, himp⟩ | ⟨a₁, b₁, hd, hn⟩
  · simp only [letterPiece, dif_pos (show stepIdem ((block' w i)[o.val]'o.isLt) = _ from a₁),
      show headsHigh ((block' w i)[o.val]'o.isLt) = headsHigh (w i) from b₁]
    by_cases hc : w i = 3 ∧ w (i + 1) = 2
    · have hcut : (wordArcs w hw Φ).IsCut i := (isCut_wordArcs_iff hw Φ i).2 (himp hc)
      have h0 : (wordArcs w hw Φ).idem i = 0 := (hiff.1 hc).2
      have ht : headsHigh (w i) = true := (hiff.1 hc).1
      have hp : (wordArcs w hw Φ).partner i = i + 1 := by
        show (wordArc w (i, true)).1 = i + 1
        simp [wordArc, ht]
      have hh : headsHigh (w (i + 1)) = false := by rw [hc.2]; decide
      simp only [if_pos hc, ht, Arcs.IsInternal, Arcs.source, Arcs.detour, h0, hcut, hp, hh,
        and_self, if_true, not_true, and_false, not_false_iff, true_and]
      show wordGlue w Φ (i, true) = _
      simp [wordGlue, ht]
    · have hn : ¬ (headsHigh (w i) = true ∧ (wordArcs w hw Φ).idem i = 0) := fun h => hc (hiff.2 h)
      simp only [if_neg hc, Arcs.IsInternal, Arcs.source, Arcs.detour]
      rw [if_neg fun h => hn ⟨h.1, h.2.1⟩, if_neg fun h => hn ⟨h.1, h.2.1⟩]
      exact ⟨fun h => hn ⟨h.1, h.2.1⟩, rfl, rfl⟩
  · simp only [letterPiece, dif_neg (show ¬ stepIdem ((block' w i)[o.val]'o.isLt) = _ from a₁),
      show headsHigh ((block' w i)[o.val]'o.isLt) = true from b₁, if_neg hn]
    simp [Arcs.IsInternal, Arcs.source, Arcs.detour, hd]

/-- An arc that reaches the step `j` from before ends after the twist at the first step of its
block, or at the next one at a pair starting with down. -/
theorem target_first (j : Fin (k + 1))
    (h : (!headsHigh (w j)) = true → ¬ (wordArcs w hw Φ).IsCut j) :
    let P := wordArcs w hw Φ
    let T := P.target (j, !headsHigh (w j)) h
    if _hd : w j = 0 ∧ w (j + 1) = 1 then
      ∃ hl : 0 < blockLength w (j + 1),
        T = (letterPiece hw Φ ⟨j + 1, ⟨0, hl⟩⟩, !headsHigh ((block' w (j + 1))[0]'hl)) ∧
          P.detour T = (transposeUnit (arcMatrix Φ j))⁻¹
    else
      ∃ hl : 0 < blockLength w j,
        T = (letterPiece hw Φ ⟨j, ⟨0, hl⟩⟩, !headsHigh ((block' w j)[0]'hl)) ∧ P.detour T = 1 := by
  obtain ⟨h₁, h₂⟩ := isReducedWord_neighbours hw j
  dsimp only
  split_ifs with hd
  · obtain ⟨hj0, hj1⟩ := hd
    have key : ∀ r : ZMod 4, blockWord 0 1 r = [1] := by decide
    have hb : block' w (j + 1) = [1] := by rw [block', add_sub_cancel_right, hj0, hj1]; exact key _
    have hl : 0 < blockLength w (j + 1) := by simp [blockLength, hb]
    refine ⟨hl, ?_⟩
    have hh : headsHigh (w j) = true := by rw [hj0]; decide
    have hcut : (wordArcs w hw Φ).IsCut j :=
      (isCut_wordArcs_iff hw Φ j).2 (.inl (.inr ⟨hj0, hj1⟩))
    have hi : (wordArcs w hw Φ).idem j = 1 := by show stepIdem (w j) = 1; rw [hj0]; decide
    have hp : (wordArcs w hw Φ).partner j = j + 1 := by
      show (wordArc w (j, true)).1 = j + 1
      simp [wordArc, hh]
    have hcut' : (wordArcs w hw Φ).IsCut (j + 1) := hp ▸ hcut.partner.1
    have hi' : (wordArcs w hw Φ).idem (j + 1) = 0 := by
      show stepIdem (w (j + 1)) = 0; rw [hj1]; decide
    have hh1 : headsHigh (w (j + 1)) = false := by rw [hj1]; decide
    have he : letterPiece hw Φ ⟨j + 1, ⟨0, hl⟩⟩ = .inl ⟨j + 1, .inl hi'⟩ :=
      dif_pos (by simp [hb, hj1])
    have hgl : (wordArcs w hw Φ).glue (j + 1, true) = (transposeUnit (arcMatrix Φ j))⁻¹ := by
      show wordGlue w Φ (j + 1, true) = _
      simp [wordGlue, hh1]
    rw [he]
    simp only [hb, List.getElem_cons_zero, Arcs.target, hh, Bool.not_true, Bool.false_eq_true,
      dite_false, dif_pos (And.intro hi hcut), show headsHigh 1 = false from rfl, Bool.not_false,
      hp, Arcs.detour, hi', hcut', and_self, if_true, true_and]
    exact hgl
  · have key : ∀ p d q : ZMod 4, d ≠ p + 2 → q ≠ d + 2 →
        ((!headsHigh d) = true → ¬ IsCutStep p d q) → ¬ (d = 0 ∧ q = 1) →
        ∃ hl : 0 < (blockWord p d q).length,
          (stepIdem (blockWord p d q)[0] = stepIdem d ∧
            (!headsHigh (blockWord p d q)[0]) = !headsHigh d ∧
            ((!headsHigh d) = true → stepIdem d ≠ 0) ∧
            ((!headsHigh d) = false → stepIdem d = 1 → ¬ IsCutStep p d q)) ∨
          (stepIdem (blockWord p d q)[0] ≠ stepIdem d ∧
            (!headsHigh (blockWord p d q)[0]) = true ∧ (!headsHigh d) = true ∧ stepIdem d = 0) := by
      decide
    obtain ⟨hl, ⟨a₁, b₁, hne, hnc⟩ | ⟨a₁, b₁, hhi, h0⟩⟩ := key _ _ _ h₁ h₂
      (fun hb hc => h hb ((isCut_wordArcs_iff hw Φ j).2 hc)) hd
    · refine ⟨hl, ?_⟩
      rw [show letterPiece hw Φ ⟨j, ⟨0, hl⟩⟩ = _ from dif_pos a₁,
        show (!headsHigh ((block' w j)[0]'hl)) = !headsHigh (w j) from b₁]
      generalize hb : (!headsHigh (w j)) = b at hne hnc h
      cases b
      · have hn : ¬ ((wordArcs w hw Φ).idem j = 1 ∧ (wordArcs w hw Φ).IsCut j) := fun hh =>
          hnc rfl hh.1 ((isCut_wordArcs_iff hw Φ j).1 hh.2)
        simp [Arcs.target, Arcs.detour, hn]
      · have hn : (wordArcs w hw Φ).idem j ≠ 0 := hne rfl
        simp [Arcs.target, Arcs.detour, hn]
    · refine ⟨hl, ?_⟩
      rw [show letterPiece hw Φ ⟨j, ⟨0, hl⟩⟩ = _ from dif_neg a₁,
        show (!headsHigh ((block' w j)[0]'hl)) = true from b₁]
      have h0' : (wordArcs w hw Φ).idem j = 0 := h0
      simp [Arcs.target, Arcs.detour, hhi, h0']

/-- The lengths of the blocks along the natural numbers. -/
theorem blockEnd_eq (i : Fin (k + 1)) :
    blockEnd w i = ∑ j ∈ Finset.range (i.val + 1), blockLength w (Fin.ofNat (k + 1) j) := by
  rw [Finset.sum_range_succ, blockEnd,
    ← Fin.sum_univ_eq_sum_range (fun j => blockLength w (Fin.ofNat (k + 1) j))]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => congrArg _ (Fin.ext
      (Nat.mod_eq_of_lt (lt_trans j.isLt i.isLt)).symm)
  · exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)

/-- The blocks in order fill the twisted word. -/
theorem blockEnd_bounds (hw : IsReducedWord w) (i : Fin (k + 1)) :
    blockEnd w i ≤ twistLast w + 1 ∧
      (i = Fin.last k → blockEnd w i = twistLast w + 1) ∧
      (i ≠ Fin.last k → blockEnd w i + blockLength w (i + 1) = blockEnd w (i + 1)) := by
  have htot : twistLast w + 1 =
      ∑ j ∈ Finset.range (k + 1), blockLength w (Fin.ofNat (k + 1) j) := by
    rw [← sum_blockLength w hw,
      ← Fin.sum_univ_eq_sum_range (fun j => blockLength w (Fin.ofNat (k + 1) j))]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm)
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rw [blockEnd_eq, htot]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono i.isLt)
  · rintro rfl
    rw [blockEnd_eq, htot, Fin.val_last]
  · have e : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)
    rw [blockEnd_eq, blockEnd_eq, e, Finset.sum_range_succ _ (i.val + 1)]
    exact congrArg _ (congrArg _ (Fin.ext (by rw [e]; exact
      (Nat.mod_eq_of_lt (by have := (i + 1).isLt; omega)).symm)))

/-- The block after the last one starts at the beginning. -/
theorem blockEnd_first : blockEnd w 0 = blockLength w 0 := by
  simp [blockEnd]

/-- The transpose of the identity. -/
theorem transposeUnit_one : transposeUnit (1 : GL (Fin n) (ZMod 2)) = 1 :=
  Units.ext Matrix.transpose_one

/-- The first step of a block stands where the block before it ends. -/
theorem val_position_first (hw : IsReducedWord w) (i : Fin (k + 1))
    (hl : 0 < blockLength w i) :
    (position w hw ⟨i, ⟨0, hl⟩⟩).val + blockLength w i = blockEnd w i :=
  val_position w hw _

/-- The last step of a block stands before the end of the block. -/
theorem val_position_last (hw : IsReducedWord w) (i : Fin (k + 1)) (o : Fin (blockLength w i))
    (ho : o.val + 1 = blockLength w i) :
    (position w hw ⟨i, o⟩).val + 1 = blockEnd w i := by
  have := val_position w hw ⟨i, o⟩
  simp only at this
  omega

/-- The position after the last step of a block is that of the next step that is left. -/
theorem position_succ (hw : IsReducedWord w) (i : Fin (k + 1)) (o : Fin (blockLength w i))
    (ho : o.val + 1 = blockLength w i) :
    (blockLength w (i + 1) ≠ 0 → ∀ hl : 0 < blockLength w (i + 1),
      position w hw ⟨i + 1, ⟨0, hl⟩⟩ = position w hw ⟨i, o⟩ + 1 ∧
        (position w hw ⟨i, o⟩ = Fin.last _ ↔ i = Fin.last k)) ∧
    (blockLength w (i + 1) = 0 → ∀ hl : 0 < blockLength w (i + 1 + 1),
      position w hw ⟨i + 1 + 1, ⟨0, hl⟩⟩ = position w hw ⟨i, o⟩ + 1 ∧
        (position w hw ⟨i, o⟩ = Fin.last _ ↔ i = Fin.last k ∨ i + 1 = Fin.last k)) := by
  have hx := val_position_last hw i o ho
  have hlast : ∀ p : Fin (twistLast w + 1), p = Fin.last _ ↔ p.val + 1 = twistLast w + 1 :=
    fun p => by rw [Fin.ext_iff, Fin.val_last]; omega
  have hsucc : ∀ p q : Fin (twistLast w + 1),
      q = p + 1 ↔ (p.val + 1 = twistLast w + 1 ∧ q.val = 0 ∨
        p.val + 1 < twistLast w + 1 ∧ q.val = p.val + 1) := fun p q => by
    rw [Fin.ext_iff, Fin.val_add_one]
    have := p.isLt
    split_ifs with h
    · have := (hlast p).1 h; omega
    · have := mt (hlast p).2 h; omega
  obtain ⟨hle, hE, hE'⟩ := blockEnd_bounds hw i
  obtain ⟨hle₁, hE₁, hE₁'⟩ := blockEnd_bounds hw (i + 1)
  obtain ⟨hle₂, -, -⟩ := blockEnd_bounds hw (i + 1 + 1)
  refine ⟨fun _ hl => ?_, fun h0 hl => ?_⟩ <;> have hy := val_position_first hw _ hl
  · rw [hlast, hsucc]
    by_cases h : i = Fin.last k
    · have := hE h
      have e : i + 1 = 0 := by rw [h, Fin.last_add_one]
      have hz : blockEnd w (i + 1) = blockLength w (i + 1) := by rw [e]; exact blockEnd_first
      exact ⟨Or.inl ⟨by omega, by omega⟩, iff_of_true (by omega) h⟩
    · have := hE' h
      exact ⟨Or.inr ⟨by omega, by omega⟩, iff_of_false (by omega) h⟩
  · rw [hlast, hsucc]
    by_cases h : i = Fin.last k
    · have := hE h
      have e : i + 1 = 0 := by rw [h, Fin.last_add_one]
      have hz : blockEnd w (i + 1) = blockLength w (i + 1) := by rw [e]; exact blockEnd_first
      have h' : i + 1 ≠ Fin.last k := fun e' => by
        rw [e'] at hz hl
        rw [Fin.last_add_one] at hl
        rw [e] at h0
        exact hl.ne' h0
      have := hE₁' h'
      exact ⟨Or.inl ⟨by omega, by omega⟩, iff_of_true (by omega) (Or.inl h)⟩
    · have := hE' h
      by_cases h' : i + 1 = Fin.last k
      · have := hE₁ h'
        have hz : blockEnd w (i + 1 + 1) = blockLength w (i + 1 + 1) := by
          rw [h', Fin.last_add_one]; exact blockEnd_first
        exact ⟨Or.inl ⟨by omega, by omega⟩, iff_of_true (by omega) (Or.inr h')⟩
      · have := hE₁' h'
        exact ⟨Or.inr ⟨by omega, by omega⟩, iff_of_false (by omega) (not_or.2 ⟨h, h'⟩)⟩

/-- **Along the twisted word the twisted arcs lead from each step to the next, with the local
system on the last one.** -/
theorem twistArc_letterPiece (x : (i : Fin (k + 1)) × Fin (blockLength w i)) :
    let P := wordArcs w hw Φ
    let p := position w hw x
    let e : P.TwistPiece × Bool := (letterPiece hw Φ x, headsHigh (twistedWord w hw p))
    P.twistArc e = (letterPiece hw Φ ((position w hw).symm (p + 1)),
        !headsHigh (twistedWord w hw (p + 1))) ∧
      P.twistGlue e = transposeUnit (arcMatrix Φ p) := by
  obtain ⟨i, o⟩ := x
  dsimp only
  rw [twistedWord_position w hw]
  rcases (show o.val + 1 < blockLength w i ∨ o.val + 1 = blockLength w i by
    have := o.isLt; omega) with ho | ho
  · obtain ⟨ha, hg⟩ := twistArc_inside hw Φ i o ho
    have h₁ := val_position w hw ⟨i, o⟩
    have h₂ := val_position w hw ⟨i, ⟨o.val + 1, ho⟩⟩
    obtain ⟨hle, -, -⟩ := blockEnd_bounds hw i
    simp only at h₁ h₂
    have hne : position w hw ⟨i, o⟩ ≠ Fin.last _ := fun e => by
      have := congrArg Fin.val e; rw [Fin.val_last] at this
      have := (position w hw ⟨i, ⟨o.val + 1, ho⟩⟩).isLt
      omega
    have e : position w hw ⟨i, ⟨o.val + 1, ho⟩⟩ = position w hw ⟨i, o⟩ + 1 := by
      rw [Fin.ext_iff, Fin.val_add_one, if_neg hne]
      omega
    rw [← e, Equiv.symm_apply_apply, twistedWord_position w hw]
    exact ⟨ha, hg.trans (by rw [arcMatrix, if_neg hne, transposeUnit_one])⟩
  · obtain ⟨hint, hsrc⟩ := source_last hw Φ i o ho
    have main : ∀ (s : Fin (k + 1)) (D : GL (Fin n) (ZMod 2)),
        (wordArcs w hw Φ).source (letterPiece hw Φ ⟨i, o⟩, headsHigh ((block' w i)[o.val]'o.isLt)) =
          (s, headsHigh (w s)) →
        (wordArcs w hw Φ).detour (letterPiece hw Φ ⟨i, o⟩, headsHigh ((block' w i)[o.val]'o.isLt)) =
          D →
        ∀ (j : Fin (k + 1)) (hl : 0 < blockLength w j) (D' : GL (Fin n) (ZMod 2)),
        (∀ h, (wordArcs w hw Φ).target (s + 1, !headsHigh (w (s + 1))) h =
            (letterPiece hw Φ ⟨j, ⟨0, hl⟩⟩, !headsHigh ((block' w j)[0]'hl)) ∧
          (wordArcs w hw Φ).detour
            ((wordArcs w hw Φ).target (s + 1, !headsHigh (w (s + 1))) h) = D') →
        position w hw ⟨j, ⟨0, hl⟩⟩ = position w hw ⟨i, o⟩ + 1 →
        D * transposeUnit (arcMatrix Φ s) * D'⁻¹ =
          transposeUnit (arcMatrix Φ (position w hw ⟨i, o⟩)) →
        (wordArcs w hw Φ).twistArc (letterPiece hw Φ ⟨i, o⟩,
            headsHigh ((block' w i)[o.val]'o.isLt)) =
            (letterPiece hw Φ ((position w hw).symm (position w hw ⟨i, o⟩ + 1)),
              !headsHigh (twistedWord w hw (position w hw ⟨i, o⟩ + 1))) ∧
          (wordArcs w hw Φ).twistGlue (letterPiece hw Φ ⟨i, o⟩,
              headsHigh ((block' w i)[o.val]'o.isLt)) =
            transposeUnit (arcMatrix Φ (position w hw ⟨i, o⟩)) := by
      intro s D hs hD j hl D' hT hpos hglue
      generalize hE : (letterPiece hw Φ ⟨i, o⟩, headsHigh ((block' w i)[o.val]'o.isLt)) = E at *
      have harc : (wordArcs w hw Φ).arc ((wordArcs w hw Φ).source E) =
          (s + 1, !headsHigh (w (s + 1))) := by
        rw [hs]
        show wordArc w (s, headsHigh (w s)) = _
        simp [wordArc]
      have htarget : ∀ f h, f = (s + 1, !headsHigh (w (s + 1))) →
          (wordArcs w hw Φ).target f h =
              (letterPiece hw Φ ⟨j, ⟨0, hl⟩⟩, !headsHigh ((block' w j)[0]'hl)) ∧
            (wordArcs w hw Φ).detour ((wordArcs w hw Φ).target f h) = D' := by
        rintro f h rfl
        exact hT h
      have ht := htarget _ ((wordArcs w hw Φ).not_isCut_of_arc
        ((wordArcs w hw Φ).source_not_isCut hint)) harc
      have hA : (wordArcs w hw Φ).twistArc E =
          (wordArcs w hw Φ).target ((wordArcs w hw Φ).arc ((wordArcs w hw Φ).source E))
            ((wordArcs w hw Φ).not_isCut_of_arc ((wordArcs w hw Φ).source_not_isCut hint)) :=
        dif_neg hint
      have hgl : (wordArcs w hw Φ).glue ((wordArcs w hw Φ).source E) =
          transposeUnit (arcMatrix Φ s) := by
        rw [hs]
        show wordGlue w Φ (s, headsHigh (w s)) = _
        simp [wordGlue]
      refine ⟨?_, ?_⟩
      · rw [hA, ht.1, ← hpos, Equiv.symm_apply_apply, twistedWord_position w hw]
      · rw [Arcs.twistGlue, if_neg hint, hD, hgl, hA, ht.2, hglue]
    -- a step with an empty block after it
    have empty : blockLength w (i + 1) = 0 → i + 1 ≠ i →
        ∀ hl : 0 < blockLength w (i + 1 + 1),
          position w hw ⟨i + 1 + 1, ⟨0, hl⟩⟩ = position w hw ⟨i, o⟩ + 1 ∧
          transposeUnit (arcMatrix Φ i) * transposeUnit (arcMatrix Φ (i + 1)) =
            transposeUnit (arcMatrix Φ (position w hw ⟨i, o⟩)) := by
      intro h0 hne hl
      obtain ⟨hp, hlast⟩ := (position_succ hw i o ho).2 h0 hl
      refine ⟨hp, ?_⟩
      by_cases h : i = Fin.last k
      · rw [show arcMatrix Φ (position w hw ⟨i, o⟩) = Φ from if_pos (hlast.2 (Or.inl h)),
          show arcMatrix Φ i = Φ from if_pos h,
          show arcMatrix Φ (i + 1) = 1 from if_neg fun e => hne (e.trans h.symm),
          transposeUnit_one, mul_one]
      · rw [show arcMatrix Φ i = 1 from if_neg h, transposeUnit_one, one_mul]
        refine congrArg transposeUnit ?_
        simp only [arcMatrix, hlast, h, false_or]
    by_cases hc : w i = 3 ∧ w (i + 1) = 2
    · rw [if_pos hc] at hsrc
      have h0 : blockLength w (i + 1) = 0 := by
        have key : ∀ q, blockWord 3 2 q = [] := by decide
        simp [blockLength, block', hc.1, hc.2, key]
      have hne : i + 1 ≠ i := fun e => by
        rw [e] at hc; exact absurd (hc.1.symm.trans hc.2) (by decide)
      have hnd : ¬ (w (i + 1 + 1) = 0 ∧ w (i + 1 + 1 + 1) = 1) := fun h =>
        hw (i + 1) (by rw [h.1, hc.2]; decide)
      have hl : 0 < blockLength w (i + 1 + 1) :=
        Nat.pos_of_ne_zero ((blockLength_ne_zero w hw (i + 1)).resolve_left fun h => h h0)
      obtain ⟨hpos, hprod⟩ := empty h0 hne hl
      refine main (i + 1) _ hsrc.1 hsrc.2 (i + 1 + 1) hl 1 (fun h => ?_) hpos
        (by rw [inv_one, mul_one]; exact hprod)
      have := target_first hw Φ (i + 1 + 1) h
      dsimp only at this
      rw [dif_neg hnd] at this
      exact this.2
    · rw [if_neg hc] at hsrc
      by_cases hd : w (i + 1) = 0 ∧ w (i + 1 + 1) = 1
      · have h0 : blockLength w (i + 1) = 0 := by
          have key : ∀ p, blockWord p 0 1 = [] := by decide
          simp [blockLength, block', hd.1, hd.2, key]
        have hne : i + 1 ≠ i := fun e => by
          rw [e, e] at hd; exact absurd (hd.1.symm.trans hd.2) (by decide)
        have hl : 0 < blockLength w (i + 1 + 1) :=
          Nat.pos_of_ne_zero ((blockLength_ne_zero w hw (i + 1)).resolve_left fun h => h h0)
        obtain ⟨hpos, hprod⟩ := empty h0 hne hl
        refine main i 1 hsrc.1 hsrc.2 (i + 1 + 1) hl (transposeUnit (arcMatrix Φ (i + 1)))⁻¹
          (fun h => ?_) hpos (by rw [inv_inv, one_mul]; exact hprod)
        have := target_first hw Φ (i + 1) h
        dsimp only at this
        rw [dif_pos hd] at this
        exact this.2
      · have hl : 0 < blockLength w (i + 1) := by
          have key : ∀ p d q : ZMod 4, ¬ (p = 3 ∧ d = 2) → ¬ (d = 0 ∧ q = 1) →
              0 < (blockWord p d q).length := by decide
          simpa [blockLength, block', add_sub_cancel_right] using
            key (w i) (w (i + 1)) (w (i + 1 + 1)) hc hd
        obtain ⟨hpos, hlast⟩ := (position_succ hw i o ho).1 hl.ne' hl
        refine main i 1 hsrc.1 hsrc.2 (i + 1) hl 1 (fun h => ?_) hpos ?_
        · have := target_first hw Φ (i + 1) h
          dsimp only at this
          rw [dif_neg hd] at this
          exact this.2
        · rw [one_mul, inv_one, mul_one]
          refine congrArg transposeUnit ?_
          simp only [arcMatrix, hlast]

/-- The twisted word is reduced. -/
theorem isReducedWord_twistedWord (hw : IsReducedWord w) :
    IsReducedWord (twistedWord w hw) := fun p h => by
  let P := wordArcs w hw (1 : GL (Fin 1) (ZMod 2))
  obtain ⟨x, rfl⟩ := (position w hw).surjective p
  have ha := (twistArc_letterPiece hw (1 : GL (Fin 1) (ZMod 2)) x).1
  have hid : ∀ q, P.twistPieceIdem (letterPiece hw 1 ((position w hw).symm q)) =
      stepIdem (twistedWord w hw q) := fun q => twistPieceIdem_letterPiece hw 1 _
  have hside := P.twist.side_arc_ne (letterPiece hw 1 x, headsHigh (twistedWord w hw (position w hw x)))
  have hx := hid (position w hw x)
  rw [Equiv.symm_apply_apply] at hx
  rw [show P.twist.arc _ = _ from ha] at hside
  change endSide (P.twistPieceIdem _) _ ≠ endSide (P.twistPieceIdem _) _ at hside
  rw [hid, hx, endSide_not_headsHigh, endSide_headsHigh] at hside
  refine hside ?_
  rw [h]
  generalize twistedWord w hw (position w hw x) = d
  revert d
  decide

namespace Arcs

/-- Arcs that differ by the names of the pieces give equivalent type D structures. -/
theorem isHomotopyEquivalent_typeD_of_equiv {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (P : Arcs X n) (Q : Arcs Y n) (e : Y ≃ X)
    (hidem : ∀ y, P.idem (e y) = Q.idem y)
    (harc : ∀ y b, P.arc (e y, b) = (e (Q.arc (y, b)).1, (Q.arc (y, b)).2) ∧
      P.glue (e y, b) = Q.glue (y, b)) :
    Q.typeD.IsHomotopyEquivalent P.typeD := by
  have hpart : ∀ a b y z p q,
      P.part a b (e y, p) (e z, q) = Q.part a b (y, p) (z, q) := fun a b y z p q => by
    simp only [part_apply, partBlock, hidem, endMatrix, (harc _ _).1, (harc _ _).2]
    simp only [Prod.ext_iff, e.apply_eq_iff_eq]
  refine isHomotopyEquivalent_of_renaming (e.prodCongr (Equiv.refl _)) (fun x => hidem x.1)
    fun x y => ?_
  obtain ⟨x, p⟩ := x
  obtain ⟨y, q⟩ := y
  simp only [typeD, δ, ofParts, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hpart,
    Matrix.zero_apply]

end Arcs

/-- **The box product of the twist with the arcs of a word is that of the twisted word.** -/
theorem isHomotopyEquivalent_twist_wordArcs :
    (twist (wordArcs w hw Φ).typeD).IsHomotopyEquivalent
      (wordArcs (twistedWord w hw) (isReducedWord_twistedWord hw) Φ).typeD := by
  refine CurveExistence.isHomotopyEquivalent_trans (Arcs.isHomotopyEquivalent_twist_typeD _) ?_
  refine CurveExistence.isHomotopyEquivalent_symm (Arcs.isHomotopyEquivalent_typeD_of_equiv _ _
    ((position w hw).symm.trans (Equiv.ofBijective _ (letterPiece_bijective hw Φ))) (fun q => ?_)
    fun q b => ?_)
  · exact twistPieceIdem_letterPiece hw Φ _
  · have fwd : ∀ q, (wordArcs w hw Φ).twist.arc
          (letterPiece hw Φ ((position w hw).symm q), headsHigh (twistedWord w hw q)) =
          (letterPiece hw Φ ((position w hw).symm (q + 1)),
            !headsHigh (twistedWord w hw (q + 1))) ∧
        (wordArcs w hw Φ).twist.glue
          (letterPiece hw Φ ((position w hw).symm q), headsHigh (twistedWord w hw q)) =
          transposeUnit (arcMatrix Φ q) := fun q => by
      have := twistArc_letterPiece hw Φ ((position w hw).symm q)
      simp only [Equiv.apply_symm_apply] at this
      exact this
    show (wordArcs w hw Φ).twist.arc (letterPiece hw Φ _, b) = (letterPiece hw Φ _, _) ∧
      (wordArcs w hw Φ).twist.glue (letterPiece hw Φ ((position w hw).symm q), b) = _
    by_cases hb : b = headsHigh (twistedWord w hw q)
    · subst hb
      simpa [wordArcs, wordArc, wordGlue] using fwd q
    · obtain rfl := Bool.eq_not_of_ne hb
      obtain ⟨h₁, h₂⟩ := fwd (q - 1)
      rw [sub_add_cancel] at h₁
      have h₃ := (wordArcs w hw Φ).twist.arc_arc
        (letterPiece hw Φ ((position w hw).symm (q - 1)), headsHigh (twistedWord w hw (q - 1)))
      rw [h₁] at h₃
      have h₄ := (wordArcs w hw Φ).twist.glue_arc
        (letterPiece hw Φ ((position w hw).symm (q - 1)), headsHigh (twistedWord w hw (q - 1)))
      rw [h₁, h₂] at h₄
      simpa [wordArcs, wordArc, wordGlue] using And.intro h₃ h₄

end BorderedFloer.CurveTwist
