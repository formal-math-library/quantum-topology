import Canon.HigherCat.Adjoints.Proofs.AdjunctionComponents
import Canon.HigherCat.Adjoints.Proofs.EveryDimension

/-!
# Adjoint pairs of morphisms of every dimension

In a complete n-fold Segal space two `(k + 1)`-morphisms form an adjoint pair
(`HigherCat.AdmitsAdjoints.IsAdjointPair`) exactly when they are joined by paths to the
`(k + 1)`-morphisms beneath two adjoint 1-morphisms `f ⊣ g` of the homotopy 2-category of the space
of morphisms of a tower of `k` parallel pairs.

## Main results

* `HigherCat.isAdjointPair_cells_iff_exists_adjunction`
-/

universe u

open CategoryTheory CobordismLurie HigherCat.Bridge HigherCat.AdmitsAdjoints
open CobordismLow.DimensionTwo.DualPart

namespace HigherCat

variable {n : ℕ}

section HomotopyBicategory

open HomotopyBicategory

variable {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Two adjoint 1-morphisms of the homotopy 2-category lie over an adjoint pair. -/
theorem isAdjointPair_edge_of_adjunction {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    IsAdjointPair (X.cells 1) (edge f) (edge g) := by
  rw [← mapPoint_pinnedι_cellsComparison hX f, ← mapPoint_pinnedι_cellsComparison hX g]
  exact isAdjointPair_of_adjunction (hrows := isSegalSpace_cellsOne_row hX)
    (hcols := isSegalSpace_cellsOne_column hX)
    ((cellsComparison hX).pseudofunctor.mapAdjunction adj)

/-- A right adjoint of the 1-morphism beneath `f` is joined by a path to the one beneath a right
adjoint of `f` in the homotopy 2-category. -/
theorem exists_adjunction_of_isAdjointPair_edge (hX : IsCompleteNFoldSegal X)
    {a b : HomotopyBicategory X hX.1} {f : a ⟶ b} {r : levelPoint (X.cells 1) 1}
    (h : IsAdjointPair (X.cells 1) (edge f) r) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g) ∧
      SSet.π₀.mk (edge g) = SSet.π₀.mk r := by
  obtain ⟨g, ⟨adj⟩⟩ := (exists_rightAdjoint_iff_isAdjointPair hX.1 hX f).2 ⟨r, h⟩
  have hr := isCompleteSegalSpace_cells_row hX (Nat.one_lt_succ_succ n)
  obtain ⟨z, hz, el, er⟩ := (isAdjointPair_iff_exists_π₀ hr).1 h
  obtain ⟨w, hw, el', er'⟩ := (isAdjointPair_iff_exists_π₀ hr).1
    (isAdjointPair_edge_of_adjunction adj)
  exact ⟨g, ⟨adj⟩, er'.symm.trans ((IsMarked.π₀_levelMap_eq _ (π₀_eq_of_isAdjunctionCell_left hr
    (isSegalSpace_cellsOne_column hX.1) hw hz (el'.trans el.symm))).trans er)⟩

end HomotopyBicategory

namespace ParallelTower

/-- A 4-simplex of `(k + 1)`-morphisms of `X` that presents an adjunction is joined by a path to
the one beneath such a 4-simplex of the space of morphisms of a tower of `k` pairs. -/
theorem exists_isAdjunctionCell : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + 2 + k)} →
    IsCompleteNFoldSegal X → {z : levelPoint (X.cells (k + 1)) 4} →
    IsAdjunctionCell (X.cells (k + 1)) z →
      ∃ (S : ParallelTower k X) (w : levelPoint (S.homSpace.cells 1) 4),
        IsAdjunctionCell (S.homSpace.cells 1) w ∧
          SSet.π₀.mk (mapPoint S.cells w) = SSet.π₀.mk z
  | 0, _, _, z, hz => ⟨PUnit.unit, z, hz, rfl⟩
  | k + 1, _, hX, _, hz =>
    let ⟨a, b, _, hw, e⟩ := (isAdjunctionCell_iff_exists_homSpace hX k.succ_pos
      (show k + 1 < n + 2 + k by omega)).1 hz
    let ⟨S, v, hv, e'⟩ := exists_isAdjunctionCell
      (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) hw
    ⟨⟨a, b, S⟩, v, hv, (π₀_mapPoint_eq (arrowCells _ a b k.succ_pos) e').trans e⟩

end ParallelTower

variable {k : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2 + k)}

/-- **Adjoint pairs are adjunctions of homotopy 2-categories.** Two `(k + 1)`-morphisms `l` and `r`
of a complete `(n + 2 + k)`-fold Segal space form an adjoint pair, given by a 4-simplex with unit,
counit and triangle identities, if and only if they are joined by paths to the `(k + 1)`-morphisms
beneath two 1-morphisms `f` and `g` with `f ⊣ g` in the homotopy 2-category of the space of
morphisms of some tower of `k` pairs of parallel morphisms. -/
theorem isAdjointPair_cells_iff_exists_adjunction (hX : IsCompleteNFoldSegal X)
    {l r : levelPoint (X.cells (k + 1)) 1} :
    IsAdjointPair (X.cells (k + 1)) l r ↔
      ∃ (S : ParallelTower k X)
        (a b : HomotopyBicategory S.homSpace (S.isCompleteNFoldSegal_homSpace hX).1)
        (f : a ⟶ b) (g : b ⟶ a), Nonempty (Bicategory.Adjunction f g) ∧
          SSet.π₀.mk (S.morphism f) = SSet.π₀.mk l ∧
          SSet.π₀.mk (S.morphism g) = SSet.π₀.mk r := by
  have hr := isCompleteSegalSpace_cells_row hX (show k + 1 < n + 2 + k by omega)
  refine (isAdjointPair_iff_exists_π₀ hr).trans ⟨fun ⟨z, hz, el, er⟩ => ?_,
    fun ⟨S, a, b, f, g, ⟨adj⟩, el, er⟩ => ?_⟩
  · obtain ⟨S, w, hw, e⟩ := ParallelTower.exists_isAdjunctionCell hX hz
    have hS := S.isCompleteNFoldSegal_homSpace hX
    obtain ⟨a, b, f, hf⟩ :=
      HomotopyBicategory.exists_edge_eq hS.1 (edgeOf (S.homSpace.cells 1) w 1 2)
    obtain ⟨g, adj, hg⟩ := exists_adjunction_of_isAdjointPair_edge hS (f := f)
      (r := edgeOf (S.homSpace.cells 1) w 2 3)
      ((isAdjointPair_iff_exists_π₀ (isCompleteSegalSpace_cells_row hS (Nat.one_lt_succ_succ n))).2
        ⟨w, hw, congrArg SSet.π₀.mk hf.symm, rfl⟩)
    have key : ∀ i j, SSet.π₀.mk (mapPoint S.cells (edgeOf (S.homSpace.cells 1) w i j)) =
        SSet.π₀.mk (edgeOf (X.cells (k + 1)) z i j) := fun i j =>
      (congrArg SSet.π₀.mk (edgeOf_map S.cells w i j)).symm.trans (IsMarked.π₀_levelMap_eq _ e)
    exact ⟨S, a, b, f, g, adj, (congrArg SSet.π₀.mk (congrArg (mapPoint S.cells) hf)).trans
      ((key 1 2).trans el), (π₀_mapPoint_eq S.cells hg).trans ((key 2 3).trans er)⟩
  · obtain ⟨w, hw, el', er'⟩ := (isAdjointPair_iff_exists_π₀ hr).1
      (CobordismLow.DualLink.isAdjointPair_map S.cells (isAdjointPair_edge_of_adjunction adj))
    exact ⟨w, hw, el'.trans el, er'.trans er⟩

end HigherCat
