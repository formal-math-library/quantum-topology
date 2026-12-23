/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.Diagram.StripTangle.CapMoves
import Canon.Lemmas.Diagram.StripTangle.Pictures

/-!
# Tangles in the strip are moving pictures

Two diagrams in rows show one tangle in the strip exactly when they are joined by pictures that move
by isotopies of the strip and by the second and third Reidemeister moves.

## Main definitions

* `Diagram.StripTangle.IsMotion`: a picture of one diagram moves to a picture of another.

## Main results

* `Diagram.StripTangle.mk_eq_mk_iff_isMotion`: the diagrams of one tangle in the strip.
* `Diagram.StripTangle.mul_eq_mk_iff_isMotion`: the diagrams of a product.
-/

open Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle
open Set TangleB

namespace Diagram.StripTangle

variable {m n : ℕ} {w w' L R : List (List Elementary)}

/-- A diagram does not have to move. -/
theorem PicturesMove.refl (h : IsSliced w m n) :
    PicturesMove m n (pictures w) (pictures w) := by
  obtain ⟨a, c, T, hv, hT⟩ := exists_shows h
  refine ⟨a, c, T, T, hv, rfl, rfl, ⟨∅, fun _ x => x, isCompact_empty, empty_subset _,
    IsotopyExtension.IsAmbientIsotopyRel.refl _, fun _ _ _ => rfl, ?_, fun u q hq => ?_⟩, hT, hT⟩
  · have : (pushPair fun x => x) = id := funext fun q => by simp [pushPair]
    rw [this, image_id]
  · simpa [pushPair] using isProjImmersed_iff_forall_orientedCarrier.1 hT.isProjImmersed q hq

/-- The two sides of a move are pictures that move to each other. -/
theorem PicturesMove.of_isLocalRegularMove (h : IsLocalRegularMove L R) : ∃ a b, L ≠ [] ∧
    IsSliced L a b ∧ IsSliced R a b ∧ PicturesMove a b (pictures L) (pictures R) := by
  have key {L R : List (List Elementary)} {a b : ℕ} (h : PicturesMove a b (pictures L) (pictures R))
      (hL : L ≠ [] := by decide) (hL' : IsSliced L a b := by decide)
      (hR' : IsSliced R a b := by decide) : ∃ a b, L ≠ [] ∧ IsSliced L a b ∧ IsSliced R a b ∧
        PicturesMove a b (pictures L) (pictures R) := ⟨a, b, hL, hL', hR', h⟩
  obtain h | ⟨s, s', rfl, rfl | rfl⟩ := h
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact key (a := 0) (b := 0) (.refl (w := []) rfl)
    · exact key (picturesMove_second true)
    · exact key (picturesMove_second false)
    · exact key picturesMove_third
    · exact key picturesMove_zigzagRight
    · exact key picturesMove_zigzagLeft
    · exact key (picturesMove_cap true)
    · exact key (picturesMove_cap false)
  · refine ⟨_, _, List.cons_ne_nil _ _, isSliced_row rfl rfl, isSliced_two ?_ ?_ ?_, ?_⟩
    any_goals simp [simpleEnds_append_row, simpleEnds_replicate_id]; done
    have e : pictures [s ++ s'] = pictures [s ++ .replicate (simpleEnds s' true) .id,
        .replicate (simpleEnds s false) .id ++ s'] := by
      simp [pictures, rowPictures_append, rowPictures_replicate, simpleEnds_replicate_id]
    exact e ▸ .refl (isSliced_row rfl rfl)
  · refine ⟨_, _, List.cons_ne_nil _ _, isSliced_row rfl rfl, isSliced_two ?_ ?_ ?_, ?_⟩
    any_goals simp [simpleEnds_append_row, simpleEnds_replicate_id]; done
    obtain ⟨_, _, S, hv, hS⟩ := exists_shows (w := [s]) (isSliced_row rfl rfl)
    obtain ⟨_, _, S', hv', hS'⟩ := exists_shows (w := [s']) (isSliced_row rfl rfl)
    have := PicturesMove.exchange hv hv' hS hS'
    simpa [pictures, rowPictures_append, rowPictures_replicate, simpleEnds_replicate_id,
      simpleEnds_append_row] using this

/-- Some picture of the diagram `w` **moves to a picture of `w'`** by isotopies of the strip and by
the second and third Reidemeister moves: the pictures are the projections of tangles, and these
belong to a family, with fixed ends at rest near the two lines, whose projections stay immersed.  A
first move would pass a cusp. -/
def IsMotion (n : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (a c : ℕ) (F : ℝ → TangleB a c) (η ζ : ℝ), IsSmoothFamily F ∧ HasFixedEnds F ∧
    IsCollared F η ζ ∧ (∀ u ∈ Icc (0 : ℝ) 1, (F u).IsProjImmersed) ∧ IsPicture n w (F 0) ∧
      IsPicture n w' (F 1)

/-- Pictures that move to each other belong to a family. -/
theorem PicturesMove.isMotion (h : PicturesMove n n (pictures w) (pictures w')) :
    IsMotion n w w' := by
  obtain ⟨a, c, S, S', hv, hw, hh, hm, h, h'⟩ := h
  obtain ⟨F, η, ζ, hF, hE, hcol, hi, h0, h1⟩ := hm.exists_family hv subset_rfl
  exact ⟨a, c, F, η, ζ, hF, hE, hcol, fun u _ => (hi u).1,
    h.congr (hi 0).2.1.symm (hi 0).2.2.symm h0.symm,
    h'.congr (hw.trans (hi 1).2.1.symm) (hh.trans (hi 1).2.2.symm) h1.symm⟩

/-- **Each move of diagrams in rows is drawn by moving pictures.** -/
theorem isMotion_of_isRegularMove (h : IsRegularMove w w') (hw : IsSliced w n n) :
    IsMotion n w w' := by
  obtain ⟨u, v, L, R, l, r, h, rfl, rfl⟩ := h
  obtain ⟨a, b, hL, hL', -, h⟩ := PicturesMove.of_isLocalRegularMove h
  obtain ⟨hu, hv⟩ := TangleEval.isSliced_split hL hL' hw
  refine PicturesMove.isMotion ?_
  simpa [pictures_append, pictures_map_pad] using h.inside hu hv

/-- **Two diagrams show one tangle in the strip exactly when moving pictures join them.** -/
theorem mk_eq_mk_iff_isMotion (hw : IsSliced w n n) (hw' : IsSliced w' n n) :
    mk w hw = mk w' hw' ↔ Relation.EqvGen
      (fun D E : {w // IsSliced w n n} => IsMotion n D.1 E.1) ⟨w, hw⟩ ⟨w', hw'⟩ := by
  refine ⟨fun h => Relation.EqvGen.mono (r := fun D E : {w // IsSliced w n n} =>
    IsRegularMove D.1 E.1) (fun D _ h => isMotion_of_isRegularMove h D.2) _ _ (Quotient.exact h),
      fun h => ?_⟩
  suffices H : ∀ D E : {w // IsSliced w n n}, Relation.EqvGen (fun D E => IsMotion n D.1 E.1) D E →
      mk D.1 D.2 = mk E.1 E.2 from H _ _ h
  intro D E h
  induction h with
  | rel D E h =>
    obtain ⟨a, c, F, η, ζ, hF, hE, hcol, hi, h, h'⟩ := h
    exact mk_eq_mk_of_isProjImmersed hF hE hcol hi D.2 E.2 h h'
  | refl D => rfl
  | symm D E _ ih => exact ih.symm
  | trans D E F _ _ ih ih' => exact ih.trans ih'

/-- **The products of `Diagram.StripTangle.instMonoid`**: the tangle of the diagram `w` is the
product of the tangles of `u` and `v` exactly when moving pictures join the diagram `u` on top of
`v` to `w`.  The pictures move by isotopies of the strip and by the second and third Reidemeister
moves. -/
theorem mul_eq_mk_iff_isMotion {u v : List (List Elementary)} (hu : IsSliced u n n)
    (hv : IsSliced v n n) (hw : IsSliced w n n) :
    mk u hu * mk v hv = mk w hw ↔ Relation.EqvGen
      (fun D E : {w // IsSliced w n n} => IsMotion n D.1 E.1) ⟨u ++ v, isSliced_stack hu hv⟩
        ⟨w, hw⟩ :=
  mk_eq_mk_iff_isMotion (isSliced_stack hu hv) hw

end Diagram.StripTangle
