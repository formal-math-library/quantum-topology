/-
The word of three hooks of which the first is on a band of two strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Incidences

/-!
# A hook on a band of two strands

Three arcs from below hook a band of two strands and two further strands; the morphism is a word
of slabs.

## Main definitions

* `FiniteTypeFoundations.bandHookSlabs`: the word.

## Main results

* `FiniteTypeFoundations.hooks_band`: the hooks are the word.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The first arc hooks two strands which are reversed with two others. -/
def bandHookSlabs (l r : List Bool) : List (Slab RibbonCat.sig) :=
  upwardCrossings 4 (l ++ pairSigns 3) r
      [(2, true), (1, true), (2, true), (0, true), (1, true)] ++
    hookBandSlabs (l ++ [true, false, true, false]) ([true, true, true] ++ r) ++
    RibbonCat.braidSlabs (l ++ [true, false]) [true, false] [true] ([true, true, true] ++ r) ++
    hookBandSlabs (l ++ [true, false, true]) ([true, true] ++ r) ++
    RibbonCat.braidSlabs l [true, false] [true, true] ([true, true] ++ r) ++
    [⟨l ++ [true, true, true], .box (false, false, true), [true] ++ r⟩,
      ⟨l ++ [true, true, true, true], .box (false, false, true), r⟩,
      ⟨l ++ [true, true, true, true], .box (false, true, false), r⟩,
      ⟨l ++ [true, true, true], .box (false, true, false), [true] ++ r⟩,
      ⟨l ++ [true, true], .cap false, [true, true] ++ r⟩] ++
    upwardCrossings 4 l r [(1, false), (2, false), (0, false), (1, false), (2, false)]

theorem isPath_bandHookSlabs :
    IsPath (pairSigns 3 ++ [true, true, true, true]) (bandHookSlabs [] [])
      [true, true, true, true] := by
  repeat' first | rfl | constructor

/-- The inverse of a crossing of a band of two strands over one. -/
theorem braiding_inv_band (s t u : Bool) :
    (β_ (pt s ⊗ pt t) (pt u)).inv = (α_ _ _ _).inv ≫ (X s u).inv ▷ pt t ≫ (α_ _ _ _).hom ≫
      pt s ◁ (X t u).inv ≫ (α_ _ _ _).inv := by
  rw [BraidedCategory.braiding_tensor_left_inv, braiding_pt_pt, braiding_pt_pt]

/-- **The hooks on a band and two strands are the word.** -/
theorem hooks_band :
    hooks (pt true ⊗ pt true) (pt true) (pt true) = ofWord _ isPath_bandHookSlabs := by
  simp only [hooks, hookSlot, reverseBands, reverseBandsInv, hookBands, hookBand, clasp,
    BraidedCategory.braiding_tensor_right_inv (pt true ⊗ pt true), braiding_inv_pt_tensor,
    braiding_inv_band, braiding_pt_pt]
  rfl

end FiniteTypeFoundations

end
