import Canon.CobordismLurie.HomotopyBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions in a 2-fold Segal space and in its homotopy 2-category
-/

universe u

open CategoryTheory HigherCat

namespace CobordismLurie

/-- **Adjunctions in a complete 2-fold Segal space are those of its homotopy 2-category.** Let
`X` be a complete 2-fold Segal space. A 1-morphism of `h₂ X` has a left adjoint in the bicategory
`h₂ X` if and only if the 1-morphism of `X` underlying it has one given by a 4-simplex with unit,
counit and triangle identities; likewise for right adjoints. Every 1-morphism of `X` underlies a
1-morphism of `h₂ X`, so all of them are covered.

Catalogue: qt-thm-w-step-homotopy-2-category

See more: lurie-classification-tft-cobordism-hypothesis p.41 -/
theorem homotopyBicategory_adjoints_iff_isAdjointPair (X : NUpleSimplicialSpace.{u} 2)
    (hX : IsCompleteNFoldSegal X) :
    (∀ (a b : HomotopyBicategory X (isNFoldSegal_of_complete hX)) (f : a ⟶ b),
      ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
          HasLeftAdjointCell X (HomotopyBicategory.edge f)) ∧
        ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
          HasRightAdjointCell X (HomotopyBicategory.edge f))) ∧
      ∀ x : OneMorphism X,
        ∃ (a b : HomotopyBicategory X (isNFoldSegal_of_complete hX)) (f : a ⟶ b),
          HomotopyBicategory.edge f = x :=
  sorry

end CobordismLurie
