import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Coherence

/-!
# The monoidal 2-category `End_C(M)`

Linear module 2-functors from a module 2-category to itself form a monoidal 2-category under
composition.

## Main definitions

* `HigherFusion.LinearModuleEnd.monoidal`: `End_C(M)` as a monoidal 2-category.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The monoidal 2-category `End_C(M)` of linear module 2-functors from the module 2-category
`M` to itself, module transformations and module modifications: the tensor product is
composition, the unit is the identity 2-functor, and the associator and unitors have identity
components.

Convention: the tensor product is composition in diagrammatic order, `F ⊗ G` being `F` followed by `G`, which is the monoidal opposite of the order `F ∘ G`.
See more: Décoppet, The Morita theory of fusion 2-categories, §5.3
See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
noncomputable def monoidal : MonoidalBicategory (LinearModuleEnd k A) where
  toTensorAssociator := tensorAssociator k A
  pentagonator := pentagonator k A
  associahedron := pentagonator_associahedron k A
  tensorUnit := tensorUnit k A
  twoUnitors := twoUnitors k A
  unitPrism₂ := unitPrism₂ k A
  unitPrism₃ := unitPrism₃ k A

end HigherFusion.LinearModuleEnd
