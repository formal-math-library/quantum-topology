/-
Braids inserted in slots of words, and the classes of words.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue

/-!
# Slots of words

A word of slabs presents a class when a framed tangle with standard ends which presents it is
drawn by a diagram with the same morphism in the ribbon category.  A slot is a level of a word; a
word of crossings at positions is inserted there.

## Main definitions

* `FiniteTypeFoundations.crossingSlab`, `FiniteTypeFoundations.crossingSlabs`,
  `FiniteTypeFoundations.insertAt`, `FiniteTypeFoundations.PresentsWord`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The slab of a crossing of the strands at the positions `i` and `i + 1` of a sign word. -/
def crossingSlab (i : ℕ) (p : Bool) (M : List Bool) : Slab RibbonCat.sig :=
  ⟨M.take i, .box (p, M.getD i false, M.getD (i + 1) false), M.drop (i + 2)⟩

/-- The slabs of a word of crossings at positions on a sign word, from the bottom up. -/
def crossingSlabs : List (ℕ × Bool) → List Bool → List (Slab RibbonCat.sig)
  | [], _ => []
  | c :: w, M => crossingSlab c.1 c.2 M :: crossingSlabs w (swapAt c.1 M)

/-- Crossings in succession are one word after the other. -/
theorem crossingSlabs_append (w w' : List (ℕ × Bool)) (M : List Bool) :
    crossingSlabs (w ++ w') M = crossingSlabs w M ++ crossingSlabs w' (permuteBy w M) := by
  induction w generalizing M with
  | nil => rfl
  | cons c w ih => exact congrArg (crossingSlab c.1 c.2 M :: ·) (ih _)

/-- The word of slabs with the crossings `x` inserted at the sign word `M` of a slot. -/
def insertAt (W₁ : List (Slab RibbonCat.sig)) (M : List Bool) (x : List (ℕ × Bool))
    (W₂ : List (Slab RibbonCat.sig)) : List (Slab RibbonCat.sig) :=
  W₁ ++ crossingSlabs x M ++ W₂

/-- Nothing inserted is the word itself. -/
theorem insertAt_nil {W₁ W₂ : List (Slab RibbonCat.sig)} {M : List Bool} :
    insertAt W₁ M [] W₂ = W₁ ++ W₂ := by
  simp [insertAt, crossingSlabs]

/-- A word of slabs from `v` to `w` presents a class: a framed tangle with standard ends which
presents it has a diagram from `v` with the same morphism. -/
def PresentsWord (v w : List Bool) (W : List (Slab RibbonCat.sig)) (x : CobordismClass g f) :
    Prop :=
  ∃ (c : ℕ) (S : FramedTangleB (g + f) c) (D : QTangleDecomposition (ArcIndex g f ⊕ Fin c)),
    HasStandardEnds S ∧
    D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))) S ∧ IsPresentedClass S x ∧
    boundarySigns D.bottom = v ∧ ∃ (hD : IsPath v D.slabWord w) (hW : IsPath v W w),
      RibbonCat.ofWord D.slabWord hD = RibbonCat.ofWord W hW

end FiniteTypeFoundations

end
