/-
Families of pinned edges of loops as families of arrows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ReadPaths

/-!
# Families of arrows at an object

A family of pinned edges of the cells of a space, each of which is the edge of a loop at an
object, lifts along the inclusion of the arrows at that object.

## Main results

* `FusionFieldTheory.Handles.exists_rowsArrows`: **the family of arrows.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (pt isMarked_cells pairPins objMark)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {x : X.Obj}

/-- The edge of a loop at an object lies among the arrows there. -/
theorem edge_mem_range_pairPins (f : pt hX x ⟶ pt hX x) :
    f.edge ∈ Set.range (((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  refine Dualizable.mem_range_pairPins X f.edge (funext fun v : Fin 2 => ?_)
  have h₀ := marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (1 : Fin 2)) f.edge 0
  have h₁ := marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (0 : Fin 2)) f.edge 0
  fin_cases v
  · exact h₀.symm.trans f.start_eq
  · exact h₁.symm.trans f.end_eq

/-- **A family of pinned edges of loops at an object is a family of arrows there.** -/
theorem exists_rowsArrows {K : SSet.{0}}
    (γ : K ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (hγ : ∀ v : K _⦋0⦌, ∃ f : pt hX x ⟶ pt hX x, f.edge = γ.app (op ⦋0⦌) v) :
    ∃ σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))),
      σ ≫ objLevel _ ≫ (pairPins X x x).app (op ⦋0⦌) = γ := by
  have hp := Dualizable.isComponentInclusion_pairPins X x x (op ⦋0⦌)
  obtain ⟨L, hL⟩ := hp.exists_lift γ fun v => by
    obtain ⟨f, hf⟩ := hγ v
    exact hf ▸ edge_mem_range_pairPins f
  exact ⟨L ≫ inv (objLevel (X.homSpace x x)),
    (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans hL)⟩

end FusionFieldTheory.Handles
