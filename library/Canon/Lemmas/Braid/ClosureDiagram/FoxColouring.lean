import Canon.Diagram.FoxColouring
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.Burau.Rep

/-!
# Fox colourings of a closed braid diagram

A Fox colouring modulo `p` of the closure diagram of a braid word on `n` strands is determined by
the colours of the `n` strands at the top of the braid, and these form a vector of `(ℤ/p)ⁿ` that
the Burau matrix of the braid at `t = -1` fixes; every fixed vector arises in this way.

Going down the braid, the word cuts the diagram into levels: the level `k` lies above the letter
`k`, and the last level lies below all letters and is joined to the top level by the arcs of the
closure.  A colouring gives a colour to every strand position at every level, and at a crossing
the rule of Fox says that the colours above are the image of the colours below under the block
of the Burau matrix of the letter: the block with rows `(2, -1)`, `(1, 0)` for a generator and
its inverse for the inverse of a generator.  The strand positions at which no letter crosses are
the components without crossings, whose colours are free on both sides.

## Main definitions

* `Braid.levelColour`: the colours of the strand positions at a level, read from a colouring of
  the darts.
* `Braid.levelVec`: the vector at a level, computed from the vector at the bottom by the Burau
  matrices of the letters.
* `Braid.topColours`: the colours of the strands at the top of the braid.
* `Braid.foxOfFixed`: the Fox colouring with a given fixed vector at the top.

## Main statement

* `Braid.numFoxColourings_closureDiagram`: the number of Fox colourings modulo `p` of the closure
  diagram of a braid word is the number of vectors over `ℤ/p` fixed by the Burau matrix of the
  braid at `t = -1`.
-/

namespace Braid

open Matrix

variable {n : ℕ}

section Level

variable {A : Type*}

/-- Induction down the levels of a braid word of length `L`: a property of the levels that holds
from the level `L` on, and at a level `k < L` as soon as it holds at the level `k + 1`, holds at
every level. -/
theorem level_induction {L : ℕ} {P : ℕ → Prop} (hL : ∀ k, L ≤ k → P k)
    (hstep : ∀ k, k < L → P (k + 1) → P k) (k : ℕ) : P k := by
  induction h : L - k generalizing k with
  | zero => exact hL k (by omega)
  | succ d ih => exact hstep k (by omega) (ih (k + 1) (by omega))

/-- A family of vectors indexed by the levels of a braid word that does not change, at a strand
position, across the letters that do not cross there takes the same value at two levels between
which no letter crosses at the position. -/
theorem level_eq_of_not_touches {w : List (Fin (n - 1) × Bool)} {u : ℕ → Fin n → A}
    (hstep : ∀ (k : ℕ) (hk : k < w.length) (q : Fin n), ¬ Touches w q.val ⟨k, hk⟩ →
      u k q = u (k + 1) q)
    (hL : ∀ k, w.length ≤ k → u k = u (k + 1)) {q : Fin n} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m : Fin w.length, a ≤ m.val → m.val < b → ¬ Touches w q.val m) : u a q = u b q := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [ih fun m h1 h2 => h m h1 (by omega)]
    by_cases hb : b < w.length
    · exact hstep b hb q (h ⟨b, hb⟩ hab (Nat.lt_succ_self b))
    · rw [hL b (by omega)]

/-- The colours above the crossing of the letter `j`, at the two positions where it crosses, put
on top of the colours `u` of the strand positions below it. -/
def colourStep (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → A)
    (j : Fin w.length) (u : Fin n → A) : Fin n → A :=
  fun q => if Touches w q.val j then z (j, dartAt w j q.val false) else u q

/-- The colours of the `n` strand positions at the level `k` of a braid word, read from a
colouring `z` of the darts of its closure diagram: the colour at a position is the colour of the
dart above the first letter, from the letter `k` on, that crosses there, and the colour given by
`g` if there is no such letter. -/
def levelColour (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → A)
    (g : Fin n → A) (k : ℕ) : Fin n → A :=
  ((List.finRange w.length).drop k).foldr (colourStep w z) g

/-- Below the last letter the colours of the levels are those of `g`. -/
theorem levelColour_of_le (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → A)
    (g : Fin n → A) {k : ℕ} (hk : w.length ≤ k) : levelColour w z g k = g := by
  unfold levelColour
  rw [List.drop_of_length_le (by simpa using hk)]
  rfl

/-- The colours at the level of a letter are those at the next level with the colours above the
letter put on top. -/
theorem levelColour_eq_colourStep (w : List (Fin (n - 1) × Bool))
    (z : Fin w.length × ZMod 4 → A) (g : Fin n → A) {k : ℕ} (hk : k < w.length) :
    levelColour w z g k = colourStep w z ⟨k, hk⟩ (levelColour w z g (k + 1)) := by
  unfold levelColour
  rw [List.drop_eq_getElem_cons (by simpa using hk), List.foldr_cons, List.getElem_finRange]
  rfl

/-- At the level of a letter, the colour at a position where it crosses is the colour of the dart
above the crossing. -/
theorem levelColour_of_touches {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → A)
    (g : Fin n → A) {q : Fin n} {j : Fin w.length} (h : Touches w q.val j) :
    levelColour w z g j.val q = z (j, dartAt w j q.val false) := by
  rw [levelColour_eq_colourStep w z g j.isLt]
  exact if_pos h

/-- The colour at a position does not change across a letter that does not cross there. -/
theorem levelColour_succ {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → A)
    (g : Fin n → A) {q : Fin n} {k : ℕ} (hk : k < w.length) (h : ¬ Touches w q.val ⟨k, hk⟩) :
    levelColour w z g k q = levelColour w z g (k + 1) q := by
  rw [levelColour_eq_colourStep w z g hk]
  exact if_neg h

/-- The colour at a position is the same at two levels between which no letter crosses there. -/
theorem levelColour_eq_of_not_touches {w : List (Fin (n - 1) × Bool)}
    (z : Fin w.length × ZMod 4 → A) (g : Fin n → A) {q : Fin n} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m : Fin w.length, a ≤ m.val → m.val < b → ¬ Touches w q.val m) :
    levelColour w z g a q = levelColour w z g b q :=
  level_eq_of_not_touches (u := levelColour w z g) (fun _ hk _ hq => levelColour_succ z g hk hq)
    (fun k hk => by rw [levelColour_of_le w z g hk, levelColour_of_le w z g (by omega)]) hab h

/-- For a colouring of the darts that is constant along the arcs, and the colours of the top
level carried around the closure to the bottom, the colour at the level below a letter, at a
position where it crosses, is the colour of the dart below the crossing. -/
theorem levelColour_below {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → A}
    (hz : ∀ d, z (closureEdge w d) = z d) (g : Fin n → A) {q : Fin n} {j : Fin w.length}
    (hj : Touches w q.val j) :
    levelColour w z (levelColour w z g 0) (j.val + 1) q = z (j, dartAt w j q.val true) := by
  have hnext := isCyclicNext_nextLetterAt w hj
  rw [← hz (j, dartAt w j q.val true), closureEdge_below hj hnext]
  obtain ⟨hk, ⟨hjk, hbetween⟩ | ⟨hkj, hafter, hbefore⟩⟩ := hnext
  · rw [levelColour_eq_of_not_touches z _ (Nat.succ_le_of_lt hjk) fun m h1 h2 =>
      hbetween m h1 h2, levelColour_of_touches z _ hk]
  · rw [levelColour_eq_of_not_touches z _ (a := j.val + 1) (b := w.length) (by omega)
      fun m h1 _ => hafter m h1, levelColour_of_le w z _ le_rfl,
      levelColour_eq_of_not_touches z g (Nat.zero_le (nextLetterAt w q.val j).val)
        fun m _ h2 => hbefore m h2, levelColour_of_touches z g hk]

/-- Carrying the colours of the top level around the closure does not change the colours of the
top level. -/
theorem levelColour_levelColour_zero (w : List (Fin (n - 1) × Bool))
    (z : Fin w.length × ZMod 4 → A) (g : Fin n → A) :
    levelColour w z (levelColour w z g 0) 0 = levelColour w z g 0 := by
  funext q
  have key : ∀ k, (∀ m : Fin w.length, m.val < k → ¬ Touches w q.val m) →
      levelColour w z (levelColour w z g 0) k q = levelColour w z g k q := by
    intro k
    induction k using level_induction (L := w.length) with
    | hL k hk =>
      intro H
      rw [levelColour_of_le w z _ hk]
      exact levelColour_eq_of_not_touches z g (Nat.zero_le k) fun m _ h2 => H m h2
    | hstep k hk ih =>
      intro H
      by_cases hq : Touches w q.val ⟨k, hk⟩
      · rw [levelColour_of_touches z _ (j := ⟨k, hk⟩) hq,
          levelColour_of_touches z _ (j := ⟨k, hk⟩) hq]
      · rw [levelColour_succ z _ hk hq, levelColour_succ z _ hk hq]
        refine ih fun m hm => ?_
        by_cases hmk : m.val = k
        · have : m = ⟨k, hk⟩ := Fin.ext hmk
          rw [this]
          exact hq
        · exact H m (by omega)
  exact key 0 fun m hm => absurd hm (Nat.not_lt_zero _)

end Level

section Burau

variable {R : Type*} [CommRing R]

/-- The vector at the level `k` of a braid word that ends at the bottom with the vector `v`: the
product of the Burau matrices at `t = -1` of the letters from the letter `k` on, applied to
`v`. -/
def levelVec (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) (k : ℕ) : Fin n → R :=
  (((w.drop k).map fun a =>
    cond a.2 (Burau.gen (-1 : Rˣ) 1 a.1) (Burau.gen (-1 : Rˣ) 1 a.1)⁻¹).prod :
      (Matrix (Fin n) (Fin n) R)ˣ).val *ᵥ v

/-- The vector at the top level is the image of the bottom vector under the Burau matrix of the
braid at `t = -1`. -/
theorem levelVec_zero (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) :
    levelVec w v 0 =
      (Burau.rep (-1 : Rˣ) 1 n (BraidGroup.mk n (FreeGroup.mk w))).val *ᵥ v := by
  rw [Burau.rep_mk]
  rfl

/-- Below the last letter the vectors of the levels are the bottom vector. -/
theorem levelVec_of_le (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : w.length ≤ k) : levelVec w v k = v := by
  unfold levelVec
  rw [List.drop_of_length_le hk, List.map_nil, List.prod_nil, Units.val_one, one_mulVec]

/-- At a generator the vector above is the vector below with the block with rows `(2, -1)` and
`(1, 0)` applied at the two positions of the letter. -/
theorem levelVec_of_true (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = true) :
    levelVec w v k = Burau.blockFun (Burau.block (-1) 1) (w.get ⟨k, hk⟩).1
      (levelVec w v (k + 1)) := by
  have hb' : w[k].2 = true := hb
  unfold levelVec
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.prod_cons, Units.val_mul,
    ← mulVec_mulVec, hb', cond_true, Burau.gen_val, Burau.blockMat_mulVec, Units.val_neg,
    Units.val_one]
  rfl

/-- At the inverse of a generator the vector above is the vector below with the block with rows
`(0, 1)` and `(-1, 2)` applied at the two positions of the letter. -/
theorem levelVec_of_false (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = false) :
    levelVec w v k = Burau.blockFun (Burau.blockInv (-1) 1) (w.get ⟨k, hk⟩).1
      (levelVec w v (k + 1)) := by
  have hb' : w[k].2 = false := hb
  unfold levelVec
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.prod_cons, Units.val_mul,
    ← mulVec_mulVec, hb', cond_false, Burau.gen_inv_val, Burau.blockMat_mulVec]
  rfl

/-- The vector does not change, at a position, across a letter that does not cross there. -/
theorem levelVec_succ (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {q : Fin n} {k : ℕ}
    (hk : k < w.length) (h : ¬ Touches w q.val ⟨k, hk⟩) :
    levelVec w v k q = levelVec w v (k + 1) q := by
  have h1 : q ≠ Burau.lo (w.get ⟨k, hk⟩).1 := fun e => h (Or.inl (congrArg Fin.val e))
  have h2 : q ≠ Burau.hi (w.get ⟨k, hk⟩).1 := fun e => h (Or.inr (congrArg Fin.val e))
  cases hb : (w.get ⟨k, hk⟩).2
  · rw [levelVec_of_false w v hk hb, Burau.blockFun_of_ne _ _ _ h1 h2]
  · rw [levelVec_of_true w v hk hb, Burau.blockFun_of_ne _ _ _ h1 h2]

/-- The vector is the same, at a position, at two levels between which no letter crosses
there. -/
theorem levelVec_eq_of_not_touches (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {q : Fin n}
    {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m : Fin w.length, a ≤ m.val → m.val < b → ¬ Touches w q.val m) :
    levelVec w v a q = levelVec w v b q :=
  level_eq_of_not_touches (u := levelVec w v) (fun _ hk _ hq => levelVec_succ w v hk hq)
    (fun k hk => by rw [levelVec_of_le w v hk, levelVec_of_le w v (by omega)]) hab h

/-- Above a generator, the coordinate at its left position. -/
theorem levelVec_lo_of_true (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = true) :
    levelVec w v k (Burau.lo (w.get ⟨k, hk⟩).1) =
      2 * levelVec w v (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) -
        levelVec w v (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) := by
  rw [levelVec_of_true w v hk hb, Burau.blockFun_lo, Burau.block_apply_zero_zero,
    Burau.block_apply_zero_one]
  ring

/-- Above a generator, the coordinate at its right position. -/
theorem levelVec_hi_of_true (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = true) :
    levelVec w v k (Burau.hi (w.get ⟨k, hk⟩).1) =
      levelVec w v (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) := by
  rw [levelVec_of_true w v hk hb, Burau.blockFun_hi, Burau.block_apply_one_zero,
    Burau.block_apply_one_one]
  ring

/-- Above the inverse of a generator, the coordinate at its left position. -/
theorem levelVec_lo_of_false (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = false) :
    levelVec w v k (Burau.lo (w.get ⟨k, hk⟩).1) =
      levelVec w v (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) := by
  have e00 : Burau.blockInv (-1 : Rˣ) 1 0 0 = 0 := rfl
  have e01 : Burau.blockInv (-1 : Rˣ) 1 0 1 = (((1 : Rˣ)⁻¹ : Rˣ) : R) := rfl
  rw [levelVec_of_false w v hk hb, Burau.blockFun_lo, e00, e01, inv_one, Units.val_one]
  ring

/-- Above the inverse of a generator, the coordinate at its right position. -/
theorem levelVec_hi_of_false (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = false) :
    levelVec w v k (Burau.hi (w.get ⟨k, hk⟩).1) =
      2 * levelVec w v (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) -
        levelVec w v (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) := by
  have e10 : Burau.blockInv (-1 : Rˣ) 1 1 0 = (((-1 : Rˣ)⁻¹ : Rˣ) : R) := rfl
  have e11 : Burau.blockInv (-1 : Rˣ) 1 1 1 =
      1 - (((-1 : Rˣ)⁻¹ : Rˣ) : R) * (((1 : Rˣ)⁻¹ : Rˣ) : R) := rfl
  rw [levelVec_of_false w v hk hb, Burau.blockFun_hi, e10, e11, inv_one, inv_neg_one,
    Units.val_neg, Units.val_one]
  ring

end Burau

section Crossing

variable {R : Type*} [CommRing R]

/-- The rule of Fox at one crossing, for the colours `f` of its four darts and the sign `b` of
its letter: at a generator the darts `1` and `3` lie on the overcrossing strand, which keeps its
colour, and the colours of the darts `0` and `2` add up to twice that colour; at the inverse of
a generator the two strands change their parts. -/
theorem fox_rule_iff (f : ZMod 4 → R) (b : Bool) :
    ((∀ s, (decide (s = 1 ∨ s = 3) == b) = true → f (s + 2) = f s) ∧
        ∀ s, (decide (s = 1 ∨ s = 3) == b) = false → f s + f (s + 2) = 2 * f (s + 1)) ↔
      cond b (f 3 = f 1 ∧ f 0 + f 2 = 2 * f 1) (f 2 = f 0 ∧ f 1 + f 3 = 2 * f 2) := by
  have key : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have e0 : (0 : ZMod 4) + 2 = 2 := by decide
  have e1 : (1 : ZMod 4) + 2 = 3 := by decide
  have e2 : (2 : ZMod 4) + 2 = 0 := by decide
  have e3 : (3 : ZMod 4) + 2 = 1 := by decide
  have r0 : (0 : ZMod 4) + 1 = 1 := by decide
  have r1 : (1 : ZMod 4) + 1 = 2 := by decide
  have r2 : (2 : ZMod 4) + 1 = 3 := by decide
  have r3 : (3 : ZMod 4) + 1 = 0 := by decide
  cases b
  · constructor
    · rintro ⟨h1, h2⟩
      have a := h1 0 (by decide)
      have c := h2 1 (by decide)
      rw [e0] at a
      rw [e1, r1] at c
      exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · rcases key s with rfl | rfl | rfl | rfl
        · rw [e0]; exact a
        · exact absurd hs (by decide)
        · rw [e2]; exact a.symm
        · exact absurd hs (by decide)
      · rcases key s with rfl | rfl | rfl | rfl
        · exact absurd hs (by decide)
        · rw [e1, r1]; exact c
        · exact absurd hs (by decide)
        · rw [e3, r3]; linear_combination c + 2 * a
  · constructor
    · rintro ⟨h1, h2⟩
      have a := h1 1 (by decide)
      have c := h2 0 (by decide)
      rw [e1] at a
      rw [e0, r0] at c
      exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · rcases key s with rfl | rfl | rfl | rfl
        · exact absurd hs (by decide)
        · rw [e1]; exact a
        · exact absurd hs (by decide)
        · rw [e3]; exact a.symm
      · rcases key s with rfl | rfl | rfl | rfl
        · rw [e0, r0]; exact c
        · exact absurd hs (by decide)
        · rw [e2, r2]; linear_combination c - 2 * a
        · exact absurd hs (by decide)

end Crossing

section Darts

variable {R : Type*} [CommRing R] {w : List (Fin (n - 1) × Bool)}

/-- The dart below the crossing of a letter at its left position is the dart `3`. -/
theorem dartAt_lo_true (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    dartAt w j (Burau.lo (w.get j).1).val true = 3 := by
  simp [dartAt, Burau.lo_val]

/-- The dart above the crossing of a letter at its left position is the dart `2`. -/
theorem dartAt_lo_false (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    dartAt w j (Burau.lo (w.get j).1).val false = 2 := by
  simp [dartAt, Burau.lo_val]

/-- The dart below the crossing of a letter at its right position is the dart `0`. -/
theorem dartAt_hi_true (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    dartAt w j (Burau.hi (w.get j).1).val true = 0 := by
  simp [dartAt, Burau.hi_val]

/-- The dart above the crossing of a letter at its right position is the dart `1`. -/
theorem dartAt_hi_false (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    dartAt w j (Burau.hi (w.get j).1).val false = 1 := by
  simp [dartAt, Burau.hi_val]

/-- The level of a dart of the closure diagram: a dart above the crossing of the letter `j` lies
at the level `j`, a dart below it at the level `j + 1`. -/
def dartLevel (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℕ :=
  if d.2 = 0 ∨ d.2 = 3 then d.1.val + 1 else d.1.val

/-- The colouring of the darts of the closure diagram by the vectors of the levels: a dart
receives the coordinate, at its strand position, of the vector of its level. -/
def vecColour (w : List (Fin (n - 1) × Bool)) (v : Fin n → R) (d : Fin w.length × ZMod 4) : R :=
  levelVec w v (dartLevel w d) ⟨dartPosition w d, dartPosition_lt w d⟩

/-- The colour of a dart above a crossing. -/
theorem vecColour_above (v : Fin n → R) {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    vecColour w v (j, dartAt w j q.val false) = levelVec w v j.val q := by
  have hlow : ¬ (dartAt w j q.val false = 0 ∨ dartAt w j q.val false = 3) := by
    rw [dartAt_below_iff]
    simp
  have hpos : dartPosition w (j, dartAt w j q.val false) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) false
  unfold vecColour dartLevel
  rw [if_neg hlow]
  congr 1
  exact Fin.ext hpos

/-- The colour of a dart below a crossing. -/
theorem vecColour_below (v : Fin n → R) {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    vecColour w v (j, dartAt w j q.val true) = levelVec w v (j.val + 1) q := by
  have hlow : dartAt w j q.val true = 0 ∨ dartAt w j q.val true = 3 :=
    (dartAt_below_iff w j q.val true).2 rfl
  have hpos : dartPosition w (j, dartAt w j q.val true) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) true
  unfold vecColour dartLevel
  rw [if_pos hlow]
  congr 1
  exact Fin.ext hpos

/-- The colour of the dart `0` of a crossing. -/
theorem vecColour_zero (v : Fin n → R) (j : Fin w.length) :
    vecColour w v (j, 0) = levelVec w v (j.val + 1) (Burau.hi (w.get j).1) := by
  have h := vecColour_below v (q := Burau.hi (w.get j).1) (j := j) (Or.inr rfl)
  rwa [dartAt_hi_true] at h

/-- The colour of the dart `1` of a crossing. -/
theorem vecColour_one (v : Fin n → R) (j : Fin w.length) :
    vecColour w v (j, 1) = levelVec w v j.val (Burau.hi (w.get j).1) := by
  have h := vecColour_above v (q := Burau.hi (w.get j).1) (j := j) (Or.inr rfl)
  rwa [dartAt_hi_false] at h

/-- The colour of the dart `2` of a crossing. -/
theorem vecColour_two (v : Fin n → R) (j : Fin w.length) :
    vecColour w v (j, 2) = levelVec w v j.val (Burau.lo (w.get j).1) := by
  have h := vecColour_above v (q := Burau.lo (w.get j).1) (j := j) (Or.inl rfl)
  rwa [dartAt_lo_false] at h

/-- The colour of the dart `3` of a crossing. -/
theorem vecColour_three (v : Fin n → R) (j : Fin w.length) :
    vecColour w v (j, 3) = levelVec w v (j.val + 1) (Burau.lo (w.get j).1) := by
  have h := vecColour_below v (q := Burau.lo (w.get j).1) (j := j) (Or.inl rfl)
  rwa [dartAt_lo_true] at h

/-- The colouring by the vectors of the levels satisfies the rule of Fox at every crossing. -/
theorem vecColour_rule (v : Fin n → R) (j : Fin w.length) :
    cond (w.get j).2
      (vecColour w v (j, 3) = vecColour w v (j, 1) ∧
        vecColour w v (j, 0) + vecColour w v (j, 2) = 2 * vecColour w v (j, 1))
      (vecColour w v (j, 2) = vecColour w v (j, 0) ∧
        vecColour w v (j, 1) + vecColour w v (j, 3) = 2 * vecColour w v (j, 2)) := by
  rw [vecColour_zero, vecColour_one, vecColour_two, vecColour_three]
  cases hb : (w.get j).2
  · rw [cond_false, levelVec_lo_of_false w v j.isLt hb, levelVec_hi_of_false w v j.isLt hb]
    exact ⟨rfl, by ring⟩
  · rw [cond_true, levelVec_lo_of_true w v j.isLt hb, levelVec_hi_of_true w v j.isLt hb]
    exact ⟨rfl, by ring⟩

/-- When the Burau matrix of the braid fixes the bottom vector, the colouring by the vectors of
the levels is constant along the arcs of the closure diagram. -/
theorem vecColour_closureEdge {v : Fin n → R} (hv : levelVec w v 0 = v)
    (d : Fin w.length × ZMod 4) : vecColour w v (closureEdge w d) = vecColour w v d := by
  obtain ⟨r, j, k, hj, hnext, hd⟩ := exists_below_or_above w d
  have hr : r < n := lt_of_touches hj
  have key : vecColour w v (j, dartAt w j r true) = vecColour w v (k, dartAt w k r false) := by
    refine (vecColour_below v (q := ⟨r, hr⟩) hj).trans
      (Eq.trans ?_ (vecColour_above v (q := ⟨r, hr⟩) hnext.1).symm)
    obtain ⟨-, ⟨hjk, hbetween⟩ | ⟨hkj, hafter, hbefore⟩⟩ := hnext
    · exact levelVec_eq_of_not_touches w v (Nat.succ_le_of_lt hjk) fun m h1 h2 =>
        hbetween m h1 h2
    · rw [levelVec_eq_of_not_touches w v (a := j.val + 1) (b := w.length) (by omega)
        fun m h1 _ => hafter m h1, levelVec_of_le w v le_rfl]
      exact (congrFun hv _).symm.trans
        (levelVec_eq_of_not_touches w v (Nat.zero_le _) fun m _ h2 => hbefore m h2)
  rcases hd with rfl | rfl
  · rw [closureEdge_below hj hnext]
    exact key.symm
  · rw [closureEdge_above hj hnext]
    exact key

/-- For a colouring `z` of the darts of the closure diagram that is constant along the arcs and
satisfies the rule of Fox at every crossing, the colours of the levels, with the colours of the
top level carried around the closure, are the vectors of the levels: each is the image of the
next under the Burau matrix at `t = -1` of the letter between them. -/
theorem levelColour_eq_levelVec {z : Fin w.length × ZMod 4 → R}
    (hz : ∀ d, z (closureEdge w d) = z d)
    (hrule : ∀ j : Fin w.length, cond (w.get j).2
      (z (j, 3) = z (j, 1) ∧ z (j, 0) + z (j, 2) = 2 * z (j, 1))
      (z (j, 2) = z (j, 0) ∧ z (j, 1) + z (j, 3) = 2 * z (j, 2)))
    (g : Fin n → R) (k : ℕ) :
    levelColour w z (levelColour w z g 0) k = levelVec w (levelColour w z g 0) k := by
  induction k using level_induction (L := w.length) with
  | hL k hk => rw [levelColour_of_le _ _ _ hk, levelVec_of_le _ _ hk]
  | hstep k hk ih =>
    have hlo : Touches w (Burau.lo (w.get ⟨k, hk⟩).1).val ⟨k, hk⟩ := Or.inl rfl
    have hhi : Touches w (Burau.hi (w.get ⟨k, hk⟩).1).val ⟨k, hk⟩ := Or.inr rfl
    have b3 : levelVec w (levelColour w z g 0) (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 3) := by
      rw [← ih]
      exact (levelColour_below hz g (j := ⟨k, hk⟩) hlo).trans (by rw [dartAt_lo_true])
    have b0 : levelVec w (levelColour w z g 0) (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 0) := by
      rw [← ih]
      exact (levelColour_below hz g (j := ⟨k, hk⟩) hhi).trans (by rw [dartAt_hi_true])
    have a2 : levelColour w z (levelColour w z g 0) k (Burau.lo (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 2) :=
      (levelColour_of_touches z _ (j := ⟨k, hk⟩) hlo).trans (by rw [dartAt_lo_false])
    have a1 : levelColour w z (levelColour w z g 0) k (Burau.hi (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 1) :=
      (levelColour_of_touches z _ (j := ⟨k, hk⟩) hhi).trans (by rw [dartAt_hi_false])
    have hr := hrule ⟨k, hk⟩
    funext q
    by_cases h1 : q = Burau.lo (w.get ⟨k, hk⟩).1
    · rw [h1, a2]
      cases hb : (w.get ⟨k, hk⟩).2
      · rw [hb, cond_false] at hr
        rw [levelVec_lo_of_false w _ hk hb, b0]
        exact hr.1
      · rw [hb, cond_true] at hr
        rw [levelVec_lo_of_true w _ hk hb, b3, b0]
        linear_combination hr.2 - 2 * hr.1
    · by_cases h2 : q = Burau.hi (w.get ⟨k, hk⟩).1
      · rw [h2, a1]
        cases hb : (w.get ⟨k, hk⟩).2
        · rw [hb, cond_false] at hr
          rw [levelVec_hi_of_false w _ hk hb, b0, b3]
          linear_combination hr.2 + 2 * hr.1
        · rw [hb, cond_true] at hr
          rw [levelVec_hi_of_true w _ hk hb, b3]
          exact hr.1.symm
      · have hq : ¬ Touches w q.val ⟨k, hk⟩ := by
          rintro (h | h)
          · exact h1 (Fin.ext h)
          · exact h2 (Fin.ext h)
        rw [levelColour_succ _ _ hk hq, levelVec_succ w _ hk hq, ih]

end Darts

section Fox

variable {p : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The colours of the darts of a Fox colouring of the closure diagram, as a function of the
letters of the word and the four darts of their crossings. -/
def dartColours (c : (closureDiagram w).FoxColouring p) : Fin w.length × ZMod 4 → ZMod p :=
  c.dart

/-- A Fox colouring is constant along the arcs of the closure diagram. -/
theorem dartColours_closureEdge (c : (closureDiagram w).FoxColouring p)
    (d : Fin w.length × ZMod 4) : dartColours c (closureEdge w d) = dartColours c d :=
  c.dart_edge d

/-- The rule of Fox at the crossing of a letter, for a Fox colouring of the closure diagram. -/
theorem dartColours_rule (c : (closureDiagram w).FoxColouring p) (j : Fin w.length) :
    cond (w.get j).2
      (dartColours c (j, 3) = dartColours c (j, 1) ∧
        dartColours c (j, 0) + dartColours c (j, 2) = 2 * dartColours c (j, 1))
      (dartColours c (j, 2) = dartColours c (j, 0) ∧
        dartColours c (j, 1) + dartColours c (j, 3) = 2 * dartColours c (j, 2)) :=
  (fox_rule_iff (fun s => dartColours c (j, s)) (w.get j).2).1
    ⟨fun s hs => c.dart_opp (j, s) hs, fun s hs => c.dart_add (j, s) hs⟩

/-- The strand positions at which no letter crosses, numbered as the components without
crossings of the closure diagram. -/
noncomputable def loopEquiv (w : List (Fin (n - 1) × Bool)) :
    {q : Fin n // ∀ j, ¬ Touches w q.val j} ≃ Fin (closureDiagram w).loops :=
  Finite.equivFinOfCardEq (loops_closureDiagram_eq_natCard w).symm

open Classical in
/-- The colours of the components without crossings of a Fox colouring, at their strand
positions; zero at the positions at which a letter crosses. -/
noncomputable def loopVec (c : (closureDiagram w).FoxColouring p) (q : Fin n) : ZMod p :=
  if h : ∀ j, ¬ Touches w q.val j then c.loop (loopEquiv w ⟨q, h⟩) else 0

/-- The colours of the `n` strands at the top of the braid, for a Fox colouring of the closure
diagram: the colour of the dart above the first letter that crosses at a position, and the colour
of the component without crossings at a position where no letter crosses. -/
noncomputable def topColours (c : (closureDiagram w).FoxColouring p) : Fin n → ZMod p :=
  levelColour w (dartColours c) (loopVec c) 0

/-- The colours at the levels of a Fox colouring are the vectors of the levels that end with the
colours of the top of the braid. -/
theorem levelColour_topColours (c : (closureDiagram w).FoxColouring p) (k : ℕ) :
    levelColour w (dartColours c) (topColours c) k = levelVec w (topColours c) k :=
  levelColour_eq_levelVec (dartColours_closureEdge c) (dartColours_rule c) (loopVec c) k

/-- The Burau matrix of the braid at `t = -1` fixes the colours of the top of the braid. -/
theorem levelVec_zero_topColours (c : (closureDiagram w).FoxColouring p) :
    levelVec w (topColours c) 0 = topColours c := by
  rw [← levelColour_topColours c 0]
  exact levelColour_levelColour_zero w (dartColours c) (loopVec c)

/-- The Fox colouring of the closure diagram whose strands have the colours `v` at the top of the
braid, for a vector `v` fixed by the Burau matrix of the braid at `t = -1`. -/
noncomputable def foxOfFixed (v : Fin n → ZMod p) (hv : levelVec w v 0 = v) :
    (closureDiagram w).FoxColouring p where
  dart := vecColour w v
  loop i := v ((loopEquiv w).symm i).1
  dart_edge := vecColour_closureEdge hv
  dart_opp d hd := ((fox_rule_iff (fun s => vecColour w v (d.1, s)) (w.get d.1).2).2
    (vecColour_rule v d.1)).1 d.2 hd
  dart_add d hd := ((fox_rule_iff (fun s => vecColour w v (d.1, s)) (w.get d.1).2).2
    (vecColour_rule v d.1)).2 d.2 hd

/-- A Fox colouring of the closure diagram is determined by the colours at the top of the
braid. -/
theorem foxOfFixed_topColours (c : (closureDiagram w).FoxColouring p)
    (hv : levelVec w (topColours c) 0 = topColours c) : foxOfFixed (topColours c) hv = c := by
  apply Diagram.PD.FoxColouring.ext
  · funext d
    change vecColour w (topColours c) d = dartColours c d
    obtain ⟨j, q, b, hj, rfl⟩ := exists_eq_dartAt w d
    cases b
    · rw [vecColour_above _ hj, ← levelColour_topColours c j.val, levelColour_of_touches _ _ hj]
    · rw [vecColour_below _ hj, ← levelColour_topColours c (j.val + 1)]
      exact levelColour_below (dartColours_closureEdge c) (loopVec c) hj
  · funext i
    change topColours c ((loopEquiv w).symm i).1 = c.loop i
    have h := ((loopEquiv w).symm i).2
    unfold topColours
    rw [levelColour_eq_of_not_touches (dartColours c) (loopVec c) (Nat.zero_le w.length)
      fun m _ _ => h m, levelColour_of_le _ _ _ le_rfl]
    unfold loopVec
    rw [dif_pos h]
    congr 1
    exact (loopEquiv w).apply_symm_apply i

/-- The colours at the top of the braid of the Fox colouring made from a fixed vector are the
coordinates of the vector. -/
theorem topColours_foxOfFixed (v : Fin n → ZMod p) (hv : levelVec w v 0 = v) :
    topColours (foxOfFixed v hv) = v := by
  funext q
  have hd : dartColours (foxOfFixed v hv) = vecColour w v := rfl
  unfold topColours
  rw [hd]
  by_cases h : ∀ j, ¬ Touches w q.val j
  · rw [levelColour_eq_of_not_touches _ _ (Nat.zero_le w.length) fun m _ _ => h m,
      levelColour_of_le _ _ _ le_rfl]
    unfold loopVec
    rw [dif_pos h]
    change v ((loopEquiv w).symm (loopEquiv w ⟨q, h⟩)).1 = v q
    rw [Equiv.symm_apply_apply]
  · have key : ∀ k, (∃ m : Fin w.length, k ≤ m.val ∧ Touches w q.val m) →
        levelColour w (vecColour w v) (loopVec (foxOfFixed v hv)) k q = levelVec w v k q := by
      intro k
      induction k using level_induction (L := w.length) with
      | hL k hk =>
        rintro ⟨m, hm, -⟩
        exact absurd m.isLt (by omega)
      | hstep k hk ih =>
        rintro ⟨m, hm, hmq⟩
        by_cases hq : Touches w q.val ⟨k, hk⟩
        · rw [levelColour_of_touches _ _ (j := ⟨k, hk⟩) hq, vecColour_above v hq]
        · rw [levelColour_succ _ _ hk hq, levelVec_succ w v hk hq]
          refine ih ⟨m, ?_, hmq⟩
          by_contra hcon
          have hmk : m = ⟨k, hk⟩ := Fin.ext (show m.val = k by omega)
          exact hq (hmk ▸ hmq)
    obtain ⟨j, hj⟩ := not_forall_not.1 h
    exact (key 0 ⟨j, Nat.zero_le _, hj⟩).trans (congrFun hv q)

/-- The Fox colourings modulo `p` of the closure diagram of a braid word are the vectors of
`(ℤ/p)ⁿ` fixed by the Burau matrix of the braid at `t = -1`: the vector of a colouring lists the
colours of the `n` strands at the top of the braid. -/
theorem numFoxColourings_closureDiagram {n : ℕ} (p : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).numFoxColourings p =
      Burau.numFixed p (BraidGroup.mk n (FreeGroup.mk w)) := by
  unfold Diagram.PD.numFoxColourings Burau.numFixed
  exact Nat.card_congr
    { toFun := fun c => ⟨topColours c,
        (levelVec_zero w (topColours c)).symm.trans (levelVec_zero_topColours c)⟩
      invFun := fun v => foxOfFixed v.1 ((levelVec_zero w v.1).trans v.2)
      left_inv := fun c => foxOfFixed_topColours c _
      right_inv := fun v => Subtype.ext (topColours_foxOfFixed v.1 _) }

end Fox

end Braid
