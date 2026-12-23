import Canon.Lemmas.Tangle.Ribbon.CableTurns

/-!
# A circle twisted with a cable

An endomorphism of a word in the presented ribbon category: a cable of the strands of the word
and of the left half of an unknot gets full twists. Removing the unknot by surgery removes the
twists.

## Main definitions

* `TangleB.RibbonCat.twistedCircle`: the cable with an unknot, twisted.

## Main results

* `FiniteTypeFoundations.ofWord_circle_words`: its word.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleB

namespace RibbonCat

/-- An unknot is born to the right of the strands of the word `w`, the cable of these strands and
of its left half, which runs upwards, gets `n` full twists, and it dies. -/
def twistedCircle (n : ℤ) (w : List Bool) : ofList w ⟶ ofList w :=
  (ρ_ (ofList w)).inv ≫ ofList w ◁ cup false ≫ (α_ (ofList w) (pt false) (pt true)).inv ≫
    (show ofList w ⊗ pt false ⟶ ofList w ⊗ pt false from
      (twistWordAut (w ++ [false]) ^ n).hom) ▷ pt true ≫
    (α_ (ofList w) (pt false) (pt true)).hom ≫ ofList w ◁ cap' false ≫ (ρ_ (ofList w)).hom

end RibbonCat

end TangleB

namespace FiniteTypeFoundations

open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)
open TangleB.RibbonCat (ofWord twistWordAut twistedCircle)

/-- The word of a maximum, a twist beside one strand and a minimum. -/
theorem ofWord_circle_words {n : ℤ} (w : List Bool) {W : List (Slab RibbonCat.sig)}
    (h : IsPath (w ++ [false]) W (w ++ [false]))
    (hW : ofWord W h = (twistWordAut (w ++ [false]) ^ n).hom) :
    ∃ h' : IsPath w ([⟨w, Gen.cup (S := RibbonCat.sig) false, []⟩] ++
        (W.map (Slab.addRight [true]) ++ [⟨w, Gen.cap (S := RibbonCat.sig) true, []⟩])) w,
      ofWord _ h' = twistedCircle n w := by
  have hwb : w ++ [false] ++ [true] = w ++ [false, true] := by simp
  have h1 : IsPath (S := RibbonCat.sig) w [⟨w, Gen.cup (S := RibbonCat.sig) false, []⟩]
      (w ++ [false, true]) := ⟨(List.append_nil w).symm, rfl⟩
  have h2 : IsPath (S := RibbonCat.sig) (w ++ [false, true])
      [⟨w, Gen.cap (S := RibbonCat.sig) true, []⟩] w := ⟨rfl, List.append_nil w⟩
  have hm : IsPath (S := RibbonCat.sig) (w ++ [false, true]) (W.map (Slab.addRight [true]))
      (w ++ [false, true]) := hwb ▸ IsPath.addRight [true] h
  refine ⟨h1.append (hm.append h2), ?_⟩
  rw [RibbonCat.ofWord_append h1 (hm.append h2), RibbonCat.ofWord_append hm h2]
  unfold twistedCircle
  rw [← hW]
  refine congrArg TangleB.RibbonCat.proj.map (Autonomous.WordCat.homMk_congr ?_)
  simp [Autonomous.WordCat.Word.comp, Autonomous.WordCat.Word.whiskerLeft,
    Autonomous.WordCat.Word.whiskerRight, Autonomous.WordCat.Word.gen,
    Autonomous.WordCat.Word.ofEq, Slab.addLeft]
  exact ⟨rfl, fun _ _ => rfl, rfl⟩

end FiniteTypeFoundations

end
