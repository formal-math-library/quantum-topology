/-
The check that listed tables commute with the letters next to a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.BesideLetters
import Canon.Lemmas.BorderedKnot.Duality.DD.WordCheck

/-!
# Checking commutation next to a window

The condition that a matrix commutes with the letters next to a window is computed with the fast
forms of purity and of searches, so that the kernel can decide it for the listed tables.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DDWindow.checkCommutes`: the check for listed tables.

## Main results

* `BorderedKnot.DDWindow.commutesNear_wordTable`: the listed tables commute.
-/

namespace BorderedKnot.DDWindow

namespace Kernel

/-- Equality of generators. -/
noncomputable def beqGen (g h : Gen) : Bool :=
  cond (beqList beqBool g.top h.top) (cond (beqList beqBool g.bot h.bot)
    (beqList beqCorner g.corners h.corners) false) false

/-- The number of a generator, or the length of the list. -/
noncomputable def indexOf (g : Gen) (G : List Gen) : ℕ :=
  List.rec 0 (fun h _ r => cond (beqGen h g) 0 (r + 1)) G

/-- Whether a term times the letter next to the window survives. -/
noncomputable def survivesBeside (right : Bool) (w : ℕ) (upA upB : List Bool) (x : Bool)
    (g h : Gen) (d : Data) : Bool :=
  let d' := besideData right w d
  cond (pure (w + 1) (extendBits right true upA) (extendBits right x g.bot)
      (extendBits right (!x) h.bot) d'.wt d'.gens)
    (pure (w + 1) (extendBits right true upB) (extendBits right (!x) (complBits w g.top))
      (extendBits right x (complBits w h.top)) d'.wt' d'.gens') false

/-- The surviving products of the letter next to the window with the terms of a matrix. -/
noncomputable def nearRow (right : Bool) (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab)
    (i : ℕ) (x : Bool) : List (ℕ × Data) :=
  let e := edgeBit right w
  let g := genNum G i
  let g' := flipGen w e g
  append
    (cond (cond (beqBool (nth false g.top e) (!x)) (beqBool (nth false g.bot e) (!x)) false)
      (let a := indexOf g' G
      cond (Nat.blt a G.length)
        (filter (fun t => survivesBeside right w upA upB x g (genNum H t.1) t.2) (rowAt X a)) [])
      [])
    (bind (fun t : ℕ × Data =>
      let h' := genNum H t.1
      cond (cond (beqBool (nth false h'.top e) (!x)) (beqBool (nth false h'.bot e) (!x)) false)
        (let h := flipGen w e h'
        let j := indexOf h H
        cond (cond (Nat.blt j H.length) (cond (beqGen (flipGen w e h) h')
            (survivesBeside right w upA upB x g h t.2) false) false)
          [(j, t.2)] [])
        []) (rowAt X i))

/-- Whether a matrix commutes with the letters next to the window. -/
noncomputable def commutesNear (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) : Bool :=
  all (fun right => all (fun i => all (fun x =>
    List.rec true (fun _ _ _ => false) (reduceRow (nearRow right w upA upB G H X i x)))
      [false, true]) (numbers G.length 0)) [false, true]

theorem beqGen_iff (g h : Gen) : beqGen g h = true ↔ g = h := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨a', b', c'⟩ := h
  simp only [beqGen, Bool.cond_false_right, Bool.and_eq_true, beqList_iff beqBool_iff,
    beqList_iff beqCorner_iff, Gen.mk.injEq]
  tauto

theorem indexOf_eq (g : Gen) : ∀ G : List Gen, indexOf g G = G.idxOf g
  | [] => rfl
  | h :: G => by
    show cond (beqGen h g) 0 (indexOf g G + 1) = _
    rw [List.idxOf_cons, indexOf_eq g G,
      show beqGen h g = (h == g) from Bool.eq_iff_iff.2 ((beqGen_iff h g).trans beq_iff_eq.symm)]

theorem blt_indexOf (g : Gen) (G : List Gen) :
    Nat.blt (indexOf g G) G.length = decide (g ∈ G) := by
  rw [indexOf_eq, Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq, List.idxOf_lt_length_iff]

theorem survivesBeside_eq (right : Bool) (w : ℕ) (upA upB : List Bool) (x : Bool) (g h : Gen)
    (d : Data) : survivesBeside right w upA upB x g h d =
      DDWindow.survivesBeside right w upA upB x g h d := by
  simp only [survivesBeside, DDWindow.survivesBeside, ← isPure_eq_fast, complBits_eq,
    Bool.cond_false_right]

theorem nearRow_eq (right : Bool) (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab)
    (i : ℕ) (x : Bool) :
    nearRow right w upA upB G H X i x = DDWindow.nearRow right w upA upB G H X i x := by
  have hb : ∀ (b : List Bool) (e : ℕ), beqBool (nth false b e) (!x) = (bit b e == !x) :=
    fun b e => by rw [nth_eq, ← bit, Bool.eq_iff_iff, beqBool_iff, beq_iff_eq]
  have hg : ∀ g h : Gen, beqGen g h = decide (g = h) := fun g h =>
    Bool.eq_iff_iff.2 ((beqGen_iff g h).trans decide_eq_true_iff.symm)
  simp only [nearRow, DDWindow.nearRow, append_eq, bind_eq, filter_eq, genNum_eq, rowAt_eq, hb, hg,
    blt_indexOf, survivesBeside_eq, Bool.cond_false_right]
  refine congrArg₂ (· ++ ·) ?_ (List.flatMap_congr fun t _ => ?_)
  · rw [indexOf_eq]
    cases bit (DDWindow.genNum G i).top (edgeBit right w) == !x <;>
      cases bit (DDWindow.genNum G i).bot (edgeBit right w) == !x <;> simp
  · rw [indexOf_eq]
    cases bit (DDWindow.genNum H t.1).top (edgeBit right w) == !x <;>
      cases bit (DDWindow.genNum H t.1).bot (edgeBit right w) == !x <;> simp [and_assoc]

theorem commutesNear_eq (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) :
    commutesNear w upA upB G H X = DDWindow.commutesNear w upA upB G H X := by
  have he : ∀ l : List (ℕ × Data), (List.rec true (fun _ _ _ => false) l : Bool) = l.isEmpty :=
    fun l => by cases l <;> rfl
  simp only [commutesNear, DDWindow.commutesNear, all_eq, numbers_zero, nearRow_eq, reduceRow_eq,
    he]

end Kernel

/-- Commutation of a listed table with the letters next to the window, checked fast. -/
noncomputable def checkCommutes (w : ℕ) (up : List Bool) (st sG sH : List Cross)
    (L : List Entry) : Bool :=
  Kernel.commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w sG) (gensOf w sH)
    (Kernel.selectTab w (upBelowAll w st up) (up.map fun b => !b) (gensOf w sG) (gensOf w sH) L)

variable {w : ℕ} {up : List Bool} {st sG sH : List Cross} {L : List Entry}

/-- A listed table that passes the check commutes. -/
theorem commutesNear_wordTable (h : checkCommutes w up st sG sH L = true) :
    commutesNear w (upBelowAll w st up) (up.map fun b => !b) (gensOf w sG) (gensOf w sH)
      (wordTable w up st sG sH L) = true := by
  rwa [checkCommutes, Kernel.commutesNear_eq, Kernel.selectTab_eq] at h

/-- Commutation of the five listed tables of two words, checked fast. -/
noncomputable def checkAllCommute (w : ℕ) (up : List Bool) (st st' : List Cross)
    (f a b c e : List Entry) : Bool :=
  checkCommutes w up st st st' f && checkCommutes w up st st st a &&
    checkCommutes w up st st st' b && checkCommutes w up st st' st c &&
      checkCommutes w up st st' st' e

end BorderedKnot.DDWindow
