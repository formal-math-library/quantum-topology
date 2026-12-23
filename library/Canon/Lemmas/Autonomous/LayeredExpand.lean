/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPlaces

/-!
# Layered words of blocks

A word of crossings of blocks that is layered for depths of the blocks is, expanded to the
factors, layered for every depth of the factors that is constant on the blocks.  So a word on the
few blocks of a row has a decidable layering, however long the blocks are.

## Main results

* `Autonomous.isLayered_map`: depths read through labels.
* `Autonomous.isLayered_append`: one word after another.
* `Autonomous.braidList_expandWord`, `Autonomous.isLayered_expandWord`: words of blocks.
-/

universe w

namespace Autonomous

variable {L : Type w} {L' : Type*} {d : L → ℕ}

/-- A word is layered on labels as it is on what they stand for. -/
theorem isLayered_map (d : L' → ℕ) (f : L → L') : ∀ (w : List (ℕ × Bool)) (l : List L),
    IsLayered d w (l.map f) = IsLayered (fun x => d (f x)) w l
  | [], _ => rfl
  | s :: w, l => by
    simp only [IsLayered, swapAt_map, isLayered_map d f w, ← List.map_drop]
    rcases l.drop s.1 with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> rfl

/-- A word after a word is layered when both are. -/
theorem isLayered_append : ∀ (w w' : List (ℕ × Bool)) (l : List L),
    IsLayered d (w ++ w') l = (IsLayered d w l && IsLayered d w' (braidList w l))
  | [], _, _ => rfl
  | s :: w, w', l => by
    simp only [List.cons_append, IsLayered, isLayered_append w w', Bool.and_assoc, braidList]

/-- A word moved on by one place is layered behind one factor. -/
theorem isLayered_shiftWord (x : L) : ∀ (w : List (ℕ × Bool)) (l : List L),
    IsLayered d (shiftWord w) (x :: l) = IsLayered d w l
  | [], _ => rfl
  | s :: w, l => congrArg₂ (· && ·) rfl (isLayered_shiftWord x w (swapAt s.1 l))

/-- A word moved on by one place keeps the first factor. -/
theorem braidList_shiftWord (x : L) : ∀ (w : List (ℕ × Bool)) (l : List L),
    braidList (shiftWord w) (x :: l) = x :: braidList w l
  | [], _ => rfl
  | s :: w, l => braidList_shiftWord x w (swapAt s.1 l)

/-- A word moved on is layered behind some factors. -/
theorem isLayered_iterate_shiftWord : ∀ (X : List L) (w : List (ℕ × Bool)) (l : List L),
    IsLayered d (shiftWord^[X.length] w) (X ++ l) = IsLayered d w l
  | [], _, _ => rfl
  | x :: X, w, l => by
    rw [List.length_cons, Function.iterate_succ_apply', List.cons_append, isLayered_shiftWord,
      isLayered_iterate_shiftWord X w l]

/-- A word moved on keeps the factors in front. -/
theorem braidList_iterate_shiftWord : ∀ (X : List L) (w : List (ℕ × Bool)) (l : List L),
    braidList (shiftWord^[X.length] w) (X ++ l) = X ++ braidList w l
  | [], _, _ => rfl
  | x :: X, w, l => by
    rw [List.length_cons, Function.iterate_succ_apply', List.cons_append, braidList_shiftWord,
      braidList_iterate_shiftWord X w l]
    rfl

/-- A factor passing a run, at one side of all of them in depth. -/
theorem passWord_layered (p : Bool) (y : L) : ∀ a r : List L,
    braidList (passWord p a.length) (y :: (a ++ r)) = a ++ y :: r ∧
      ((∀ t ∈ a, d y ≠ d t ∧ p = decide (d y < d t)) →
        IsLayered d (passWord p a.length) (y :: (a ++ r)) = true)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | t :: a, r => by
    obtain ⟨h₁, h₂⟩ := passWord_layered p y a r
    have e₁ := braidList_shiftWord t (passWord p a.length) (y :: (a ++ r))
    have e₂ := isLayered_shiftWord (d := d) t (passWord p a.length) (y :: (a ++ r))
    refine ⟨?_, fun h => ?_⟩
    · show braidList (shiftWord (passWord p a.length)) (t :: y :: (a ++ r)) = _
      rw [e₁, h₁]
      rfl
    · show ((d y != d t && p == decide (d y < d t)) &&
        IsLayered d (shiftWord (passWord p a.length)) (t :: y :: (a ++ r))) = true
      rw [e₂, h₂ fun u hu => h u (List.mem_cons_of_mem _ hu)]
      obtain ⟨hne, hp⟩ := h t List.mem_cons_self
      simp [hne, hp]

/-- A block passing a block, at one side of it in depth. -/
theorem blockWord_layered (p : Bool) : ∀ A B R : List L,
    braidList (blockWord p A.length B.length) (A ++ (B ++ R)) = B ++ (A ++ R) ∧
      ((∀ y ∈ A, ∀ t ∈ B, d y ≠ d t ∧ p = decide (d y < d t)) →
        IsLayered d (blockWord p A.length B.length) (A ++ (B ++ R)) = true)
  | [], _, _ => ⟨rfl, fun _ => rfl⟩
  | y :: A, B, R => by
    obtain ⟨h₁, h₂⟩ := blockWord_layered p A B R
    have e₁ := braidList_shiftWord y (blockWord p A.length B.length) (A ++ (B ++ R))
    have e₂ := isLayered_shiftWord (d := d) y (blockWord p A.length B.length) (A ++ (B ++ R))
    obtain ⟨g₁, g₂⟩ := passWord_layered (d := d) p y B (A ++ R)
    refine ⟨?_, fun h => ?_⟩
    · show braidList (shiftWord _ ++ passWord p B.length) (y :: (A ++ (B ++ R))) = _
      rw [braidList_append, e₁, h₁, g₁]
      rfl
    · show IsLayered d (shiftWord _ ++ passWord p B.length) (y :: (A ++ (B ++ R))) = true
      rw [isLayered_append, e₁, e₂, h₁, h₂ fun u hu => h u (List.mem_cons_of_mem _ hu),
        g₂ (h y List.mem_cons_self)]
      rfl

variable {L₁ : Type*} (E : L₁ → List L)

/-- A crossing of blocks, expanded. -/
theorem braidList_expandCross (p : Bool) : ∀ (i : ℕ) (l : List L₁),
    braidList (expandCross E p i l) (flatMap' E l) = flatMap' E (swapAt i l)
  | 0, x :: y :: r => (blockWord_layered (d := fun _ => 0) p (E x) (E y) (flatMap' E r)).1
  | i + 1, x :: r => (braidList_iterate_shiftWord (E x) _ _).trans
      (congrArg (E x ++ ·) (braidList_expandCross p i r))
  | 0, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [] => rfl

/-- The row at the end of a word of blocks. -/
theorem braidList_expandWord : ∀ (w : List (ℕ × Bool)) (l : List L₁),
    braidList (expandWord E w l) (flatMap' E l) = flatMap' E (braidList w l)
  | [], _ => rfl
  | s :: w, l => by
    rw [expandWord, braidList_append, braidList_expandCross, braidList_expandWord w]
    rfl

variable (dB : L₁ → ℕ)

/-- A crossing of blocks of constant depth is layered. -/
theorem isLayered_expandCross (p : Bool) : ∀ (i : ℕ) (l : List L₁),
    IsLayered dB [(i, p)] l = true → (∀ x ∈ l, ∀ t ∈ E x, d t = dB x) →
      IsLayered d (expandCross E p i l) (flatMap' E l) = true
  | 0, x :: y :: r, h, hE => (blockWord_layered p (E x) (E y) (flatMap' E r)).2 fun u hu t ht => by
      rw [hE x (by simp) u hu, hE y (by simp) t ht]
      simpa [IsLayered] using h
  | i + 1, x :: r, h, hE => (isLayered_iterate_shiftWord (E x) _ _).trans
      (isLayered_expandCross p i r (by simpa [IsLayered] using h)
        fun z hz => hE z (List.mem_cons_of_mem x hz))
  | 0, [], h, _ => by simp [IsLayered] at h
  | 0, [_], h, _ => by simp [IsLayered] at h
  | _ + 1, [], h, _ => by simp [IsLayered] at h

/-- **A layered word of blocks of constant depth** is layered on the factors. -/
theorem isLayered_expandWord : ∀ (w : List (ℕ × Bool)) (l : List L₁),
    IsLayered dB w l = true → (∀ x ∈ l, ∀ t ∈ E x, d t = dB x) →
      IsLayered d (expandWord E w l) (flatMap' E l) = true
  | [], _, _, _ => rfl
  | s :: w, l, h, hE => by
    simp only [IsLayered, Bool.and_eq_true] at h
    rw [expandWord, isLayered_append, braidList_expandCross,
      isLayered_expandCross E dB s.2 s.1 l (by simp [IsLayered, h.1]) hE, Bool.true_and]
    exact isLayered_expandWord w _ h.2 fun x hx => hE x ((perm_swapAt s.1 l).mem_iff.1 hx)

end Autonomous
