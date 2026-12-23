/-
The parts of the word of a plat.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.IdentityWord
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames

/-!
# The parts of a plat

The word of a plat is its curls, cups to the right, crossings and caps from the left, and each of
these parts is that of two families of arcs side by side.

## Main definitions

* `FiniteTypeFoundations.twistsWord`: the curls on the left legs of a row of pairs.

## Main results

* `FiniteTypeFoundations.platSlabs_eq_parts`, `twistsWord_add`, `leftCapSlabs_add`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The curls `ts` on the left legs of a row of pairs. -/
def twistsWord (f : ℕ) (ts : Fin f → ℤ) : List (Slab RibbonCat.sig) :=
  (List.finRange f).flatMap fun a : Fin f =>
    twistSlabs (ts a) true ((pairSigns f).take (2 * a)) ((pairSigns f).drop (2 * a + 1))

/-- The word of a plat in its parts. -/
theorem platSlabs_eq_parts (ts : Fin f → ℤ) (w : List (ℕ × Bool)) :
    platSlabs g f ts w = twistsWord f ts ++ (cupSlabs g).map (Slab.addLeft (pairSigns f)) ++
      crossingSlabs w (pairSigns (f + g)) ++
      (leftCapSlabs f).map (Slab.addRight (pairSigns g)) := by
  simp only [platSlabs, twistsWord, cupSlabs, leftCapSlabs, List.map_map]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl ?_) rfl) ?_
  · exact List.map_congr_left fun i _ => by simp [Slab.addLeft, ← pairSigns_add]
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp [Slab.addRight, ← pairSigns_add, show f + g - (i + 1) = f - (i + 1) + g by omega]

/-- The signs before and after a left leg. -/
private theorem pairSigns_eq_take_drop {a b : ℕ} (h : a < b) :
    pairSigns b = (pairSigns b).take (2 * a) ++ true :: (pairSigns b).drop (2 * a + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a + (1 + r) := ⟨b - a - 1, by omega⟩
  simp [pairSigns_add, List.drop_append, length_pairSigns,
    show pairSigns 1 = [true, false] from rfl]

/-- The curls of a row keep the signs of the pairs. -/
theorem isPath_twistsWord (ts : Fin f → ℤ) :
    IsPath (pairSigns f) (twistsWord f ts) (pairSigns f) := by
  suffices ∀ l : List (Fin f), IsPath (pairSigns f) (l.flatMap fun a : Fin f =>
      twistSlabs (ts a) true ((pairSigns f).take (2 * a)) ((pairSigns f).drop (2 * a + 1)))
      (pairSigns f) from this _
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := isPath_twistSlabs (ts a) true ((pairSigns f).take (2 * a.val))
      ((pairSigns f).drop (2 * a.val + 1))
    rw [← pairSigns_eq_take_drop a.isLt] at h
    exact h.append ih

/-- The curls of two rows side by side. -/
theorem twistsWord_add (a b : ℕ) (ts : Fin (a + b) → ℤ) :
    twistsWord (a + b) ts =
      (twistsWord a fun i => ts (Fin.castAdd b i)).map (Slab.addRight (pairSigns b)) ++
        (twistsWord b fun i => ts (Fin.natAdd a i)).map (Slab.addLeft (pairSigns a)) := by
  simp only [twistsWord, CylinderLie.flatMap_finRange_add, List.map_flatMap,
    twistSlabs_map_addRight, twistSlabs_map_addLeft]
  refine congrArg₂ _ (List.flatMap_congr fun i _ => ?_) (List.flatMap_congr fun i _ => ?_)
  · have := i.isLt
    simp [pairSigns_add, List.take_append, List.drop_append, length_pairSigns,
      show 2 * i.val - 2 * a = 0 by omega, show 2 * i.val + 1 - 2 * a = 0 by omega]
  · simp [pairSigns_add, List.take_append, List.drop_append, length_pairSigns, Nat.mul_add,
      show 2 * a + 2 * i.val - 2 * a = 2 * i.val by omega,
      show 2 * a + 2 * i.val + 1 - 2 * a = 2 * i.val + 1 by omega,
      List.take_of_length_le (show (pairSigns a).length ≤ 2 * a + 2 * i.val by
        simp [length_pairSigns]),
      List.drop_eq_nil_of_le (show (pairSigns a).length ≤ 2 * a + 2 * i.val + 1 by
        simp [length_pairSigns]; omega)]

/-- A row without curls. -/
theorem twistsWord_zero (f : ℕ) : twistsWord f (fun _ => 0) = [] :=
  List.flatMap_eq_nil_iff.2 fun _ _ => rfl

/-- Caps that close two rows from the left. -/
theorem leftCapSlabs_add (a b : ℕ) :
    leftCapSlabs (a + b) =
      (leftCapSlabs a).map (Slab.addRight (pairSigns b)) ++ leftCapSlabs b := by
  simp only [leftCapSlabs, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i _ => ?_)
  · rw [List.mem_range] at hi
    simp [Slab.addRight, ← pairSigns_add, show a + b - (i + 1) = a - (i + 1) + b by omega]
  · simp [show a + b - (a + i + 1) = b - (i + 1) by omega]

end FiniteTypeFoundations

end
