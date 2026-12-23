/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Squashed
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingGerm
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingLegs

/-!
# The corners of the legs and the order of the strands

The side leg of a triangle towards a side of the picture leaves its coupon at the top where it
climbs and never turns; the legs at the strand are the two others.  The places of the strands
follow the order of the sweep, and the neighbours in a layer are the nearest triangles of the
layer on the two sides.

## Main results

* `FurtherProofs.Orbifold.rayPlace_lt_iff`: the places follow the order of the sweep.
* `FurtherProofs.Orbifold.exists_neighbour`: the neighbour of a triangle in its layer.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath PageStrand)

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} {g : ℕ} (T : C) (sl : Fin g → C)

/-! ### The four legs -/

/-- The four legs are different. -/
theorem leg_ne (x : RegionIndex g) :
    oldLeg x ≠ freshLeg x ∧ (∀ out, outLeg x out ≠ oldLeg x ∧ outLeg x out ≠ freshLeg x) ∧
      outLeg x false ≠ outLeg x true := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;>
    simp [oldLeg, freshLeg, outLeg, sideLeg, oldPosition, freshPosition, liftPosition, poleIdx,
      leftIdx, rightIdx, regionAbove]

/-- A corner names a leg. -/
theorem legCorner_injective (x : RegionIndex g) (c : Bool) :
    Function.Injective (legCorner x c) := by
  intro j j' h
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;> revert h <;> fin_cases j <;>
    fin_cases j' <;> simp [legCorner, layerPositive, DualModel.isUpper, isRight]

/-- Every corner is one of a leg. -/
theorem exists_legCorner (x : RegionIndex g) (c : Bool) (k : Bool × Bool) :
    ∃ j, legCorner x c j = k := by
  obtain ⟨k₁, k₂⟩ := k
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;> cases k₁ <;> cases k₂ <;>
    simp [legCorner, layerPositive, DualModel.isUpper, isRight, Fin.exists_fin_succ]

/-- **The corners of the side legs**: upper where they climb, never turned, and on their side or
across from it beside a leg that turns. -/
theorem outLeg_corner (x : RegionIndex g) (c out : Bool) :
    (legCorner x c (outLeg x out)).1 = (out == c) ∧
      cornerBent T sl c x (legCorner x c (outLeg x out)) = false ∧
      ((legCorner x c (outLeg x out)).2 = out ∨
        cornerBent T sl c x ((legCorner x c (outLeg x out)).1, out) = true) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;> cases out <;>
    simp [cornerBent, turnBent, legCorner, outLeg, sideLeg, liftPosition, poleIdx, leftIdx,
      rightIdx, regionAbove, layerPositive, DualModel.isUpper, isRight, regionFactor, regionEmb,
      regionTri, pageFactor, SurgeryHQFT.OpenBook.Stages.rowTable,
      SurgeryHQFT.OpenBook.Stages.rowClockwise]

/-- **The corners of the legs at the strand**: the old one ends towards the middle, the fresh one
away from it, and both end as the word of the strand says. -/
theorem vertical_corner (x : RegionIndex g) (c : Bool) :
    ((legCorner x c (oldLeg x)).1 == cornerBent T sl c x (legCorner x c (oldLeg x))) = c ∧
      ((legCorner x c (freshLeg x)).1 == cornerBent T sl c x (legCorner x c (freshLeg x))) = (!c) ∧
      ∀ j, j = oldLeg x ∨ j = freshLeg x → regionFactor T sl (.inl x) =
        (T, !cornerBent T sl c x (legCorner x c j)) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;>
    simp [cornerBent, turnBent, legCorner, oldLeg, freshLeg, oldPosition, freshPosition, poleIdx,
      regionAbove, layerPositive, DualModel.isUpper, isRight, regionFactor, regionEmb, regionTri,
      pageFactor, SurgeryHQFT.OpenBook.Stages.rowTable,
      SurgeryHQFT.OpenBook.Stages.rowClockwise]

/-- **How the corners pair**: of a side leg and a leg at the strand on two sides either the latter
keeps out of the times of the former or the side leg is on its own side; and a leg that turns has
on its side the side leg towards the other. -/
theorem corner_pairs (x : RegionIndex g) (c : Bool) :
    (∀ out, (legCorner x c (outLeg x out)).2 ≠ out →
      (legCorner x c (if out then freshLeg x else oldLeg x)).2 =
        (legCorner x c (outLeg x out)).2) ∧
    ∀ j, j = oldLeg x ∨ j = freshLeg x → cornerBent T sl c x (legCorner x c j) = true →
      legCorner x c (outLeg x (!(legCorner x c j).2)) =
        (!(legCorner x c j).1, (legCorner x c j).2) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases c <;>
    simp [cornerBent, turnBent, legCorner, oldLeg, freshLeg, outLeg, sideLeg, oldPosition,
      freshPosition, liftPosition, poleIdx, leftIdx, rightIdx, regionAbove, layerPositive,
      DualModel.isUpper, isRight, regionFactor, regionEmb, regionTri, pageFactor,
      SurgeryHQFT.OpenBook.Stages.rowTable, SurgeryHQFT.OpenBook.Stages.rowClockwise]

/-! ### The order across -/

variable {T sl}

/-- A strand later in the order is farther across. -/
theorem rayPlace_lt {m m' : Fin (regionOrder g).length} (h : m < m') :
    rayPlace (regionOrder g)[m] < rayPlace (regionOrder g)[m'] :=
  List.pairwise_iff_getElem.1 pairwise_rayPlace m m' m.2 m'.2 h

/-- The place in the order of a strand of a region. -/
def orderKey : RegionStrand g → ℕ
  | .inl (.inr (k, false)) => 5 * k
  | .inl (.inr (k, true)) => 5 * k + 1
  | .inl (.inl (k, true)) => 5 * k + 2
  | .inr k => 5 * k + 3
  | .inl (.inl (k, false)) => 5 * k + 4

/-- The keys increase along the order. -/
theorem pairwise_orderKey :
    (regionOrder g).Pairwise fun s s' => orderKey s < orderKey s' := by
  have key : ∀ l : List (Fin g), l.Pairwise (· < ·) →
      (l.flatMap fun k => regionSlot k ++ regionGap k.succ).Pairwise
        fun s s' => orderKey s < orderKey s' := by
    intro l hl
    refine List.pairwise_flatMap.2 ⟨fun k _ => ?_, hl.imp fun {k k'} hk => ?_⟩
    · simp [orderKey]
      omega
    · intro s hs s' hs'
      have hk' : (k : ℕ) < k' := hk
      simp at hs hs'
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases hs' with rfl | rfl | rfl | rfl | rfl <;> simp [orderKey] <;> omega
  rw [regionOrder]
  refine List.pairwise_append.2 ⟨by simp [orderKey], key _ (List.pairwise_lt_finRange g), ?_⟩
  intro s hs s' hs'
  simp at hs hs'
  obtain ⟨k, hs'⟩ := hs'
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [orderKey, Fin.val_zero, Fin.val_succ] <;> omega

/-- The places and the keys order the strands alike. -/
theorem rayPlace_lt_iff {s s' : RegionStrand g} :
    rayPlace s < rayPlace s' ↔ orderKey s < orderKey s' := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 (mem_regionOrder s)
  obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.1 (mem_regionOrder s')
  have hp := List.pairwise_iff_getElem.1 (pairwise_rayPlace (g := g))
  have hk := List.pairwise_iff_getElem.1 (pairwise_orderKey (g := g))
  rcases lt_trichotomy m m' with h | rfl | h
  · exact iff_of_true (hp m m' hm hm' h) (hk m m' hm hm' h)
  · simp
  · exact iff_of_false (hp m' m hm' hm h).le.not_gt (hk m' m hm' hm h).le.not_gt

/-- A triangle at the rim is the outermost one of its layer on that side. -/
theorem rim_outermost {x : RegionIndex g} {out : Bool} (h : IsRim x out) :
    ∀ x' : RegionIndex g, layerOf x' = layerOf x →
      outward out * (rayPlace (.inl x') - rayPlace (.inl x)) ≤ 0 := by
  have sgn : ∀ s s' : RegionStrand g,
      (0 < outward out * (rayPlace s - rayPlace s') ↔
        bif out then orderKey s' < orderKey s else orderKey s < orderKey s') := fun s s' => by
    cases out <;> simp [outward, rayPlace_lt_iff]
  have hlayer : ∀ x x' : RegionIndex g,
      layerOf x' = layerOf x → regionAbove x' = regionAbove x := fun x x' h => by
    revert h
    unfold layerOf
    cases regionAbove x <;> cases regionAbove x' <;> simp
  intro x' hx'
  have hb := hlayer x x' hx'
  refine not_lt.1 fun hpos => ?_
  rw [sgn] at hpos
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> rcases x' with ⟨k', b'⟩ | ⟨k', b'⟩ <;>
    simp only [regionAbove] at hb <;> subst hb <;> cases b' <;> cases out <;>
    simp [IsRim, regionAcross, regionAbove, poleIdx, leftIdx, rightIdx, orderKey] at h hpos ⊢ <;>
    first
      | omega
      | (subst h; simp at hpos)

/-- **The neighbour of a triangle in its layer** on a side, where it is not at the rim, is the
nearest one of the layer there. -/
theorem exists_neighbour {x : RegionIndex g} {out : Bool} (h : ¬ IsRim x out) :
    ∃ x' l, regionAcross x
        (bif out == x.isLeft then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
          some (x', l) ∧ layerOf x' = layerOf x ∧ ¬ IsRim x' (!out) ∧
      0 < outward out * (rayPlace (.inl x') - rayPlace (.inl x)) ∧
      ∀ x'' : RegionIndex g, layerOf x'' = layerOf x →
        outward out * (rayPlace (.inl x'') - rayPlace (.inl x)) ≤ 0 ∨
          0 ≤ outward out * (rayPlace (.inl x'') - rayPlace (.inl x')) := by
  have sgn : ∀ s s' : RegionStrand g,
      (0 < outward out * (rayPlace s - rayPlace s') ↔
        bif out then orderKey s' < orderKey s else orderKey s < orderKey s') := fun s s' => by
    cases out <;> simp [outward, rayPlace_lt_iff]
  have hlayer : ∀ x x' : RegionIndex g,
      layerOf x' = layerOf x → regionAbove x' = regionAbove x := fun x x' h => by
    revert h
    unfold layerOf
    cases regionAbove x <;> cases regionAbove x' <;> simp
  rw [IsRim, ← ne_eq, Option.ne_none_iff_exists'] at h
  obtain ⟨⟨x', l⟩, hx'⟩ := h
  refine ⟨x', l, hx', ?_⟩
  have hform : (∃ k b, x = .inl (k, b) ∧ x' = .inr (bif out then k.succ else k.castSucc, b)) ∨
      ∃ (k : Fin (g + 1)) (b : Bool) (k' : Fin g), x = .inr (k, b) ∧ x' = .inl (k', b) ∧
        (k : ℕ) = bif out then (k' : ℕ) else k' + 1 := by
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases out <;>
      simp [regionAcross, regionAbove, poleIdx, leftIdx, rightIdx] at hx' <;>
      first
        | (obtain ⟨rfl, -⟩ := hx'; exact .inl ⟨k, _, rfl, rfl⟩)
        | (obtain ⟨⟨hk, rfl⟩, -⟩ := hx'
           exact .inr ⟨k, _, _, rfl, rfl, by
             have : 0 < g := by omega
             simp only [cond_true, cond_false] <;> omega⟩)
  have h₁ : layerOf x' = layerOf x := by
    rcases hform with ⟨k, b, rfl, rfl⟩ | ⟨k, b, k', rfl, rfl, -⟩ <;>
      simp [layerOf, regionAbove]
  refine ⟨h₁, ?_, ?_, fun x'' hx'' => ?_⟩
  · rcases hform with ⟨k, b, rfl, rfl⟩ | ⟨k, b, k', rfl, rfl, hk⟩ <;> cases b <;> cases out <;>
      simp [IsRim, regionAcross, regionAbove, poleIdx, leftIdx, rightIdx]
  · rw [sgn]
    rcases hform with ⟨k, b, rfl, rfl⟩ | ⟨k, b, k', rfl, rfl, hk⟩ <;> cases b <;> cases out <;>
      simp only [orderKey, cond_true, cond_false, Fin.val_succ, Fin.val_castSucc] at * <;> omega
  · by_contra hn
    push Not at hn
    obtain ⟨h₂, h₃⟩ := hn
    rw [sgn] at h₂
    replace h₃ : 0 < outward out * (rayPlace (.inl x') - rayPlace (.inl x'')) := by linarith
    rw [sgn] at h₃
    have hb := hlayer x x'' hx''
    rcases hform with ⟨k, b, rfl, rfl⟩ | ⟨k, b, k', rfl, rfl, hk⟩ <;>
      rcases x'' with ⟨k'', b''⟩ | ⟨k'', b''⟩ <;> simp only [regionAbove] at hb <;> subst hb <;>
      cases b'' <;> cases out <;>
      simp only [orderKey, cond_true, cond_false, Fin.val_succ, Fin.val_castSucc] at * <;>
      omega

end FurtherProofs.Orbifold

end
