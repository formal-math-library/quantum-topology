import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Adjoints for 1-morphisms and the bicategory of the pinned cells

A complete n-fold Segal space admits adjoints for 1-morphisms exactly when in the bicategory of
its pinned space of 1- and 2-morphisms every 1-morphism has a left and a right adjoint: every
1-morphism is, with constant paths at its ends, an edge between marks.

## Main results

* `CobordismLurie.RecursiveAdjoints.admitsAdjoints_one_iff_marked`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismLurie.RecursiveAdjoints

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Adjoints for 1-morphisms of a complete space are adjoints in the bicategory of its pinned
cells. -/
theorem admitsAdjoints_one_iff_marked (hX : IsCompleteNFoldSegal X)
    (hr : ∀ a, IsSegalSpace ((X.cells 1).obj a))
    (hc : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)) :
    AdmitsAdjoints 1 X ↔
      ∀ (a b : MarkedBicat (isMarked_pinned hr hc)) (f : a ⟶ b),
        (∃ g : b ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : b ⟶ a, Nonempty (f ⊣ g) := by
  refine ⟨fun h a b f =>
    ⟨(HomotopyBicategory.exists_isAdjointPair_cells_left_iff (hr := hr) (hc := hc) hX f).1 (h _).1,
      (HomotopyBicategory.exists_isAdjointPair_cells_right_iff (hr := hr) (hc := hc) hX f).1
        (h _).2⟩,
    fun h e => ?_⟩
  have H := h _ _ (valueArr hr hc e rfl rfl)
  have he : mapPoint (pinnedι (X.cells 1)) (valueArr hr hc e rfl rfl).edge = e :=
    mapPoint_pinnedι_pinAt e
  have L := (HomotopyBicategory.exists_isAdjointPair_cells_left_iff (hr := hr) (hc := hc) hX
    (valueArr hr hc e rfl rfl)).2 H.1
  have R := (HomotopyBicategory.exists_isAdjointPair_cells_right_iff (hr := hr) (hc := hc) hX
    (valueArr hr hc e rfl rfl)).2 H.2
  rw [he] at L R
  exact ⟨L, R⟩

end CobordismLurie.RecursiveAdjoints
