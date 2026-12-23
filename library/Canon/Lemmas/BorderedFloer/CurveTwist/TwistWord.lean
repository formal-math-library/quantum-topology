/-
The twist of a cyclic word.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.WordArcs
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Canon.Lemmas.Knot.GenusOneFibred.PunctureTwists
import Mathlib.Algebra.BigOperators.Fin

/-!
# Twisting words

The Dehn twist sends the step right to right and down, left to up and left, and keeps the vertical
steps; a down or up step next to its opposite cancels.  On letters this is the automorphism
`a ↦ a b⁻¹` up to conjugation.

## Main definitions

* `BorderedFloer.CurveTwist.blockWord`: the steps that replace one step, given its neighbours.
* `BorderedFloer.CurveTwist.twistedWord`: the twisted word.

## Main results

* `BorderedFloer.CurveTwist.mk_wordLetters_twistedWord`: it is a conjugate of the image of the word
  under the twist.
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open CurveUniqueness PuncturedTorus Knot.GenusOneFibred

/-- The step `a` and the next step `b` are right and up, or down and left. -/
def IsPair (a b : ZMod 4) : Prop :=
  a = 3 ∧ b = 2 ∨ a = 0 ∧ b = 1

instance (a b : ZMod 4) : Decidable (IsPair a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The steps that replace the step `d` between the steps `p` and `q`. -/
def blockWord (p d q : ZMod 4) : List (ZMod 4) :=
  if d = 3 then (if q = 2 then [3] else [3, 0])
  else if d = 1 then (if p = 0 then [1] else [2, 1])
  else if d = 2 then (if p = 3 then [] else [2])
  else (if q = 1 then [] else [0])

/-- The correction between two steps. -/
def pairLetter (a b : ZMod 4) : FreeGroup (Fin 2) :=
  if IsPair a b then FreeGroup.of 1 else 1

/-- The letters of the steps that replace a step are its twisted letter, corrected at both
ends. -/
theorem mk_blockWord (p d q : ZMod 4) (hp : d ≠ p + 2) (hq : q ≠ d + 2) :
    FreeGroup.mk ((blockWord p d q).map dirLetter) =
      (pairLetter p d)⁻¹ * twistB (FreeGroup.mk [dirLetter d]) * pairLetter d q := by
  revert hp hq
  revert p d q
  decide

/-- The entries of a list of lists follow one another in the joined list. -/
theorem getElem?_flatten_ofFn {α : Type*} : ∀ {m : ℕ} (B : Fin m → List α) (i : Fin m)
    (o : Fin (B i).length),
    (List.ofFn B).flatten[(∑ j : Fin i.val, (B (Fin.castLE i.isLt.le j)).length) + o.val]? =
      some (B i)[o] := by
  intro m
  induction m with
  | zero => exact fun B i => i.elim0
  | succ m ih =>
    intro B i
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases (fun o => ?_) (fun i o => ?_) i
    · rw [Finset.sum_eq_zero fun j _ => absurd j.isLt (by simp), zero_add,
        List.getElem?_append_left o.isLt]
      exact List.getElem?_eq_getElem o.isLt
    · have e : (∑ j : Fin i.succ.val, (B (Fin.castLE i.succ.isLt.le j)).length) + o.val =
          (B 0).length + ((∑ j : Fin i.val, (B (Fin.castLE i.isLt.le j).succ).length) + o.val) := by
        simp only [Fin.val_succ, Fin.sum_univ_succ, add_assoc]
        rfl
      rw [e, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun j => B j.succ) i o

variable {k : ℕ} (w : Fin (k + 1) → ZMod 4)

/-- The steps that replace the step `i`. -/
def block' (i : Fin (k + 1)) : List (ZMod 4) :=
  blockWord (w (i - 1)) (w i) (w (i + 1))

/-- The number of steps that replace the step `i`. -/
def blockLength (i : Fin (k + 1)) : ℕ :=
  (block' w i).length

/-- The length of the twisted word, less one. -/
def twistLast : ℕ :=
  (∑ i, blockLength w i) - 1

/-- The position after the steps that replace the step `i`. -/
def blockEnd (i : Fin (k + 1)) : ℕ :=
  (∑ j : Fin i.val, blockLength w (Fin.castLE i.isLt.le j)) + blockLength w i

/-- A step with no replacement has a neighbour with one. -/
theorem blockLength_ne_zero (hw : IsReducedWord w) (i : Fin (k + 1)) :
    blockLength w i ≠ 0 ∨ blockLength w (i + 1) ≠ 0 := by
  have key : ∀ p d q r : ZMod 4, d ≠ p + 2 → q ≠ d + 2 → r ≠ q + 2 →
      (blockWord p d q).length ≠ 0 ∨ (blockWord d q r).length ≠ 0 := by decide
  have h₁ := hw (i - 1)
  rw [sub_add_cancel] at h₁
  simpa [blockLength, block', add_sub_cancel_right] using
    key _ _ _ _ h₁ (hw i) (hw (i + 1))

/-- The twisted word is not empty. -/
theorem sum_blockLength (hw : IsReducedWord w) : ∑ i, blockLength w i = twistLast w + 1 := by
  refine (Nat.succ_pred_eq_of_ne_zero fun h => ?_).symm
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at h
  exact (blockLength_ne_zero w hw 0).elim (· (h _)) (· (h _))

/-- The positions in the twisted word. -/
def position (hw : IsReducedWord w) :
    (i : Fin (k + 1)) × Fin (blockLength w i) ≃ Fin (twistLast w + 1) :=
  finSigmaFinEquiv.trans (finCongr (sum_blockLength w hw))

/-- The twisted word. -/
def twistedWord (hw : IsReducedWord w) (p : Fin (twistLast w + 1)) : ZMod 4 :=
  (block' w ((position w hw).symm p).1)[((position w hw).symm p).2.val]'
    ((position w hw).symm p).2.isLt

variable (hw : IsReducedWord w)

/-- The value of a position. -/
theorem val_position (x : (i : Fin (k + 1)) × Fin (blockLength w i)) :
    (position w hw x).val + blockLength w x.1 = blockEnd w x.1 + x.2.val := by
  simp only [position, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
    blockEnd]
  omega

/-- The twisted word at a position. -/
theorem twistedWord_position (x : (i : Fin (k + 1)) × Fin (blockLength w i)) :
    twistedWord w hw (position w hw x) = (block' w x.1)[x.2.val]'x.2.isLt := by
  exact congrArg (fun y : (i : Fin (k + 1)) × Fin (blockLength w i) =>
    (block' w y.1)[y.2.val]'y.2.isLt) ((position w hw).symm_apply_apply x)

/-- The twisted word is the steps of all blocks in order. -/
theorem ofFn_twistedWord : List.ofFn (twistedWord w hw) = (List.ofFn (block' w)).flatten := by
  have hlen : (List.ofFn (block' w)).flatten.length = twistLast w + 1 := by
    rw [← sum_blockLength w hw, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun p h₁ h₂ => ?_
  obtain ⟨⟨i, o⟩, hx⟩ := (position w hw).surjective ⟨p, by simpa using h₁⟩
  have hp : p = (∑ j : Fin i.val, (block' w (Fin.castLE i.isLt.le j)).length) + o.val := by
    have := congrArg Fin.val hx
    simp only [position, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply] at this
    exact this.symm
  have := getElem?_flatten_ofFn (block' w) i ⟨o.val, o.isLt⟩
  rw [← hp, List.getElem?_eq_getElem h₂, Option.some.injEq] at this
  rw [this, List.getElem_ofFn, ← hx, twistedWord_position]
  rfl

/-- The letters of the twisted word are a conjugate of the twisted letters of the word. -/
theorem mk_wordLetters_twistedWord (hw : IsReducedWord w) :
    IsConj (twistB (FreeGroup.mk (wordLetters w)))
      (FreeGroup.mk (wordLetters (twistedWord w hw))) := by
  let u : ℕ → Fin (k + 1) := fun j => Fin.ofNat (k + 1) j
  let c : ℕ → FreeGroup (Fin 2) := fun j => pairLetter (w (u j - 1)) (w (u j))
  have key : ∀ m : ℕ,
      FreeGroup.mk (((List.range m).map fun j => block' w (u j)).flatten.map dirLetter) =
        (c 0)⁻¹ * twistB (FreeGroup.mk ((List.range m).map fun j => dirLetter (w (u j)))) *
          c m := by
    intro m
    induction m with
    | zero => simp [← FreeGroup.one_eq_mk]
    | succ m ih =>
      have h₁ := hw (u m - 1)
      rw [sub_add_cancel] at h₁
      have e : u (m + 1) = u m + 1 := Fin.ext (by simp [u, Fin.val_add, Nat.add_mod])
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        ← FreeGroup.mul_mk, ih, _root_.map_mul]
      rw [block', mk_blockWord _ _ _ h₁ (hw (u m))]
      simp only [c, e, add_sub_cancel_right]
      group
  have hrange : ∀ {α : Type} (f : Fin (k + 1) → α),
      (List.range (k + 1)).map (fun j => f (u j)) = List.ofFn f := fun f =>
    List.ext_getElem (by simp) fun j h₁ h₂ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact congrArg f (Fin.ext (Nat.mod_eq_of_lt (by simpa using h₁)))
  have h := key (k + 1)
  rw [hrange (block' w), hrange (fun i => dirLetter (w i)), ← ofFn_twistedWord w hw,
    show c (k + 1) = c 0 by simp [c, u], List.map_ofFn] at h
  exact isConj_iff.2 ⟨(c 0)⁻¹, by rw [inv_inv]; exact h.symm⟩

end BorderedFloer.CurveTwist
