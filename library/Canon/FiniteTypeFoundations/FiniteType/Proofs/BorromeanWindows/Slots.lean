/-
Slots between rows of cups and caps in which windows are inserted.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.BraidElements

/-!
# Slots on the left legs of arcs

The left legs of `N` arcs are gathered on the left, so windows can be put on them, and scattered
again.

## Main definitions

* `FiniteTypeFoundations.gatherSlabs`, `openingSlabs`, `closingSlabs`: the rows around the slots.
* `FiniteTypeFoundations.ThreeStrands.window`: the window on three strands.

## Main results

* `FiniteTypeFoundations.ThreeStrands.upHom_squareWindow`, `FiniteTypeFoundations.hookedSlot_comp`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The left legs of `N` arcs moved to the left, each over the right legs which it passes. -/
def gatherSlabs (N : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range N).flatMap fun k => (List.range k).map fun i =>
    ⟨List.replicate k true ++ List.replicate (k - 1 - i) false, .box (true, false, true),
      List.replicate (i + 1) false ++ pairSigns (N - 1 - k)⟩

/-- `N` cups whose left legs are gathered on the left. -/
def openingSlabs (N : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range N).map (fun i => ⟨pairSigns i, .cup true, []⟩) ++ gatherSlabs N

/-- The left legs scattered again. -/
def closingSlabs (N : ℕ) : List (Slab RibbonCat.sig) :=
  (gatherSlabs N).reverse.map fun S => ⟨S.left, .box (false, true, false), S.right⟩

namespace ThreeStrands

/-- The left-normed commutator of the double crossings of neighbours, as a morphism. -/
abbrev window : strands ⟶ strands :=
  borromean true true (pt true) (pt true) (pt true)

theorem upHom_squareWindow : upHom (squareWindow left right) = window := by
  simp only [window, borromean, clasp, Pivotal.monodromy, Bool.not_true, braiding_pt_pt]
  rfl

end ThreeStrands

/-- A hooked slot followed by a morphism. -/
theorem hookedSlot_comp {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {A P Q L R Z W W' : C} (H : A ⊗ P ⟶ Q) (f : Z ⟶ (L ⊗ P) ⊗ R) (g : (L ⊗ Q) ⊗ R ⟶ W)
    (g' : W ⟶ W') : hookedSlot H f g ≫ g' = hookedSlot H f (g ≫ g') := by
  simp only [hookedSlot, monoidalComp, Category.assoc]

end FiniteTypeFoundations

end
