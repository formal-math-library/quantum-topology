import Canon.CobordismLurie.HomotopyBicategory.Statements
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeSurjective

/-!
# Proof: adjunctions in a 2-fold Segal space are those of its homotopy 2-category

The homotopy 2-category is compared with the homotopy bicategory of the pinned space of the cells
of 1- and 2-morphisms, in which adjunctions are 4-simplices with two triangle identities.

## Main results

* `CobordismLurie.homotopyBicategory_adjoints_iff_isAdjointPair_proved`
-/

universe u

open CategoryTheory HigherCat

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace CobordismLurie

/-- A 1-morphism of a complete 2-fold Segal space has a left, respectively right, adjoint in the
homotopy 2-category exactly when it has one given by a 4-simplex, and every 1-morphism is covered.

Route: the result is stated in the source as a definition and is not proved there. The homotopy
2-category maps by a pseudofunctor, an equivalence on every category of morphisms, to the
bicategory of the pinned cells (`HomotopyBicategory.cellsComparison`,
`HomotopyBicategory.isEquivalence_hom_cellsComparison`); there adjunctions are the 4-simplices
with unit, counit and triangle identities, up to changing the counit
(`HomotopyBicategory.exists_isAdjointPair_left_iff`,
`HomotopyBicategory.exists_isAdjointPair_right_iff`), and the transfer along the pseudofunctor is
`HomotopyBicategory.MarkedComparison.exists_isAdjointPair_left_of_π₀_iff` with its mirror
`HomotopyBicategory.MarkedComparison.exists_isAdjointPair_right_of_π₀_iff`; completeness turns
invertible 2-morphisms into paths. Every 1-morphism is an edge of the homotopy 2-category by
`HomotopyBicategory.exists_edge_eq`. -/
theorem homotopyBicategory_adjoints_iff_isAdjointPair_proved (X : NUpleSimplicialSpace.{u} 2)
    (hX : IsCompleteNFoldSegal X) :
    (∀ (a b : HomotopyBicategory X (isNFoldSegal_of_complete hX)) (f : a ⟶ b),
      ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
          HasLeftAdjointCell X (HomotopyBicategory.edge f)) ∧
        ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
          HasRightAdjointCell X (HomotopyBicategory.edge f))) ∧
      ∀ x : OneMorphism X,
        ∃ (a b : HomotopyBicategory X (isNFoldSegal_of_complete hX)) (f : a ⟶ b),
          HomotopyBicategory.edge f = x :=
  ⟨fun _ _ f => ⟨HomotopyBicategory.exists_leftAdjoint_iff_isAdjointPair _ hX f,
      HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair _ hX f⟩,
    HomotopyBicategory.exists_edge_eq _⟩

end CobordismLurie
