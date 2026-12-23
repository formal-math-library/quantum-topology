/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.ImmersedFamily
import Canon.Lemmas.Tangle.WordStack

/-!
# Tangles in the strip and their pictures

A picture in the strip is the projection of a tangle in general position.  Its crossings, minima and
maxima, read upwards, are the pieces of a diagram in rows.  When the picture moves by isotopies of
the strip and the second and third Reidemeister moves, that is, when its strands stay immersed, the
diagram keeps its class in `Diagram.StripTangle`.

## Main definitions

* `Diagram.StripTangle.IsPicture`: a tangle whose projection is drawn by a diagram in rows.

## Main results

* `Diagram.StripTangle.exists_isPicture`: every diagram has a picture.
* `Diagram.StripTangle.mk_eq_mk_of_isProjImmersed`: moving pictures show one tangle.
-/

open Autonomous.WordCat (Slab)
open Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle (exists_slabs pictureRows pictureRows_append pictureRows_wider
  pictures rowPictures wider)
open Set TangleB

namespace Diagram

namespace Sliced

variable {m n : ℕ} {w : List (List Elementary)}

/-- The pieces of a row may be drawn one after the other. -/
theorem regularEq_row (s : List Elementary) :
    RegularEq (simpleEnds s false) (simpleEnds s true) [s] (pictureRows (rowPictures s)) := by
  induction s with
  | nil => exact regularEq_strands 0
  | cons e s ih =>
    have h : RegularEq (simpleEnds (e :: s) false) (simpleEnds (e :: s) true) [e :: s]
        (([e] ++ .replicate (simpleEnds s true) .id) ::
          pictureRows ((rowPictures s).map (wider (e.ends false) 0))) := by
      refine RegularEq.trans (by simpa [pad_zero_zero] using regularEq_split 0 0 [e] s) ?_
      exact ih.inside [[e] ++ .replicate (simpleEnds s true) .id] [] (e.ends false) 0
        (by simp [pad, simpleEnds]) (by simp [pictureRows_wider])
        (isSliced_row (by simp [simpleEnds, Elementary.ends])
          (by simp [simpleEnds, Elementary.ends]))
        (by simp [IsSliced, simpleEnds])
    rw [show rowPictures (e :: s) = _ ++ _ from rfl, pictureRows_append]
    cases e with
    | id =>
      refine h.trans ((regularEq_strands (simpleEnds s true + 1)).inside [] _ 0 0 ?_ rfl ?_ ?_)
      · simp [pad, List.replicate_succ]
      · simp [IsSliced, simpleEnds, Elementary.ends, Nat.add_comm]
      · convert h.right.2 using 1
        simp [simpleEnds, Elementary.ends, Nat.add_comm]
    | _ => exact h

/-- The pieces of a diagram in rows may be drawn one after the other. -/
theorem regularEq_pictureRows (h : IsSliced w m n) :
    RegularEq m n w (pictureRows (pictures w)) := by
  induction w generalizing n with
  | nil => exact .refl h
  | cons s w ih =>
    obtain ⟨rfl, h⟩ := h
    rw [show pictures (s :: w) = pictures w ++ rowPictures s by simp [pictures], pictureRows_append]
    exact (ih h).stack (regularEq_row s)

end Sliced

namespace StripTangle

variable {a c n : ℕ} {w w' : List (List Elementary)}

/-- The projection of the tangle `T` is a picture in the strip, with `n` end points on each line, of
the diagram in rows `w`: the crossings, minima and maxima of the projection have different heights,
and read upwards, with the numbers of strands on their sides, they are the pieces of `w` one after
the other, in each row from the right to the left. -/
def IsPicture (n : ℕ) (w : List (List Elementary)) (T : TangleB a c) : Prop :=
  (T.botWord.length = n ∧ T.topWord.length = n) ∧
    ∃ W, T.IsMorseWord W ∧ W.map slabPicture = pictures w

/-- Every diagram with `n` end points on each line has a picture. -/
theorem exists_isPicture (h : IsSliced w n n) : ∃ (a c : ℕ) (T : TangleB a c), IsPicture n w T := by
  obtain ⟨u, v, W, hW, e, hu, hv⟩ := exists_slabs h
  obtain ⟨a, c, T, -, -, ⟨rfl, rfl⟩, hT⟩ := exists_isMorseWord_of_isPath W hW
  exact ⟨a, c, T.toTangleB, ⟨hu, hv⟩, W, hT, e⟩

/-- **Pictures that move by isotopies of the strip and the second and third Reidemeister moves**
show one tangle in the strip.  The picture is the projection of a tangle in space, and its strands
stay immersed while it moves: the first Reidemeister move would pass a cusp. -/
theorem mk_eq_mk_of_isProjImmersed {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {η ζ : ℝ} (hcol : IsCollared F η ζ)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsProjImmersed) (hw : IsSliced w n n) (hw' : IsSliced w' n n)
    (h : IsPicture n w (F 0)) (h' : IsPicture n w' (F 1)) : mk w hw = mk w' hw' := by
  obtain ⟨⟨hb, ht⟩, W, hW, e⟩ := h
  obtain ⟨-, W', hW', e'⟩ := h'
  have key := regularEq_of_isProjImmersed hF hE hcol hi hW hW'
  rw [hb, ht, slabRows, slabRows, e, e'] at key
  exact Quotient.sound ((regularEq_pictureRows hw).trans
    (key.trans (regularEq_pictureRows hw').symm)).2.2

end StripTangle

end Diagram
