/-
The slabs of a row of clasps as a morphism.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordStack
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Insertion

/-!
# Rows of clasps as morphisms

The slabs of a row of clasps give the morphism of the arcs clasped one by one.

## Main results

* `FiniteTypeFoundations.ofWord_claspSlabs`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings (claspArcs claspArcs_eq)

noncomputable section

namespace FiniteTypeFoundations

/-- The slabs of one clasp. -/
theorem isPath_claspSlabs_one : IsPath [true, false] (claspSlabs 1) [true, false] := by
  repeat' first | rfl | constructor

/-- The morphism of one clasp. -/
theorem ofWord_claspSlabs_one :
    ofWord _ isPath_claspSlabs_one = claspArcs (cup true) (cap' true) := by
  simp only [claspArcs_eq, Pivotal.monodromy, braiding_pt_pt]
  rfl

/-- The slabs of a row of clasps go from the pairs to themselves. -/
theorem isPath_claspSlabs : ∀ n, IsPath (pairSigns n) (claspSlabs n) (pairSigns n)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.add_comm n 1, claspSlabs_add, pairSigns_add]
    exact ((isPath_claspSlabs n).addLeft _).append (isPath_claspSlabs_one.addRight _)

/-- **The slabs of a row of clasps give the row of clasped arcs.** -/
theorem ofWord_claspSlabs :
    ∀ n (h : IsPath (pairSigns n) (claspSlabs n) (pairSigns n)), ofWord _ h = claspLine n
  | 0, _ => rfl
  | n + 1, h => by
    have p₁ := (isPath_claspSlabs n).addLeft ([true, false] : List Bool)
    have p₂ := isPath_claspSlabs_one.addRight (pairSigns n)
    have e : claspSlabs (n + 1) = (claspSlabs n).map (Slab.addLeft [true, false]) ++
        (claspSlabs 1).map (Slab.addRight (pairSigns n)) := by
      rw [Nat.add_comm, claspSlabs_add]
      rfl
    refine (ofWord_congr e h (p₁.append p₂)).trans ?_
    refine (ofWord_append p₁ p₂).trans ?_
    rw [ofWord_map_addLeft _ (isPath_claspSlabs n) p₁,
      ofWord_map_addRight _ isPath_claspSlabs_one p₂, ofWord_claspSlabs n, ofWord_claspSlabs_one]
    exact (tensorHom_def' _ _).symm

end FiniteTypeFoundations

end
