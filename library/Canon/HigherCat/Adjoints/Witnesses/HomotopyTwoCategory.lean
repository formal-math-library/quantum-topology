import Canon.HigherCat.Adjoints.Proofs.EveryDimension

/-!
# Adjoints are those of the homotopy 2-categories

Lurie takes the adjoints of the 1-morphisms of an `(∞, n)`-category in its homotopy 2-category, and
those of the `(k + 1)`-morphisms in the homotopy 2-categories of its `(∞, n - k)`-categories of
morphisms.  `HigherCat.AdmitsAdjoints` asks for the same, in every dimension.

## Main results

* `HigherCat.admitsAdjoints_iff_adjoints_homotopyBicategory`: adjoints for `(k + 1)`-morphisms.
* `HigherCat.exists_biequivalence_homotopyBicategory`: the homotopy 2-category is biequivalent to
  the bicategory of the cells of 1-morphisms and 2-morphisms with fixed ends.
-/

universe u

open CategoryTheory Simplicial Opposite CobordismLurie HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace HigherCat

variable {n : ℕ}

/-- **`AdmitsAdjoints` is Lurie's condition.**  A complete `(n + 2 + k)`-fold Segal space `X` admits
adjoints for `(k + 1)`-morphisms exactly when, in the homotopy 2-category of each of its spaces of
morphisms between two parallel `k`-morphisms, every 1-morphism has a left and a right adjoint.  For
`k = 0` the only such space is `X` itself. -/
theorem admitsAdjoints_iff_adjoints_homotopyBicategory {k : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + 2 + k)} (hX : IsCompleteNFoldSegal X) :
    AdmitsAdjoints (k + 1) X ↔ ∀ (S : ParallelTower k X)
      (a b : HomotopyBicategory S.homSpace (S.isCompleteNFoldSegal_homSpace hX).1) (f : a ⟶ b),
      (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
        ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  obtain ⟨h, hs⟩ := homotopyBicategory_adjoints_iff_isAdjointPair_cells hX
  refine ⟨fun H S a b f => ⟨(h S a b f).1.2 (H _).1, (h S a b f).2.2 (H _).2⟩, fun H x => ?_⟩
  obtain ⟨S, a, b, f, rfl⟩ := hs x
  exact ⟨(h S a b f).1.1 (H S a b f).1, (h S a b f).2.1 (H S a b f).2⟩

/-- **The homotopy 2-category, in the cells.**  For an `(n + 2)`-fold Segal space `X` a
pseudofunctor from the homotopy 2-category of `X` to the bicategory of its cells of 1-morphisms and
2-morphisms with fixed ends is an equivalence on every category of morphisms and surjective on
objects, so a biequivalence, and the 1-morphism of `X` beneath each 1-morphism stays the same. -/
theorem exists_biequivalence_homotopyBicategory {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) :
    ∃ F : Pseudofunctor (HomotopyBicategory X hX)
        (MarkedBicat (HomotopyBicategory.isMarked_pinnedCells hX)),
      (∀ a b, (F.mapFunctor a b).IsEquivalence) ∧ Function.Surjective F.obj ∧
      ∀ {a b : HomotopyBicategory X hX} (f : a ⟶ b),
        mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge (F.map f)) = HomotopyBicategory.edge f :=
  have := HomotopyBicategory.isEquivalence_hom_cellsComparison hX
  ⟨(HomotopyBicategory.cellsComparison hX).pseudofunctor, fun _ _ => inferInstance,
    HomotopyBicategory.surjective_obj_cellsComparison hX,
    fun f => HomotopyBicategory.mapPoint_pinnedι_cellsComparison hX f⟩

end HigherCat
