import Canon.CategoryTheory.Enriched.Basic
import Canon.CategoryTheory.Enriched.Basic.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Fin.Basic

open CategoryTheory MonoidalCategory

namespace HT.Witnesses.CategoryTheory.Enriched.Basic

/-- Model: the free `Set`-category on the walking composable pair `0 → 1 → 2` (the poset
`Fin 3`): hom-sets `∐_{C(a,b)} *`, composition reindexing summands (Riehl, Example 3.3.4). -/
noncomputable def freeTypeFinThree : FreeEnrichedCategory (Type) (Fin 3) :=
  EnrichedBasicSanity.freeType (Fin 3)

/-- Model: the tensor product of abelian groups `A ⊗ B` is `Ab`-bilinear for the action of `Ab`
on itself, with lineators the associator and the symmetry-twisted associator (Riehl, p. 120). -/
noncomputable def tensorAbBilinear :
    (curriedTensor (ModuleCat.{0} ℤ)).Bilinear (ModuleCat.{0} ℤ) :=
  EnrichedBasicSanity.symmetricTensorBilinear (ModuleCat.{0} ℤ)

section Equivalence

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The `Set`-functor from the point to the codiscrete category on `Bool`, picking `true`. -/
def pointToCodiscreteBool :
    EnrichedFunctor (Type) (Discrete PUnit.{1}) (Codiscrete Bool) where
  obj _ := ⟨true⟩
  map _ _ := ↾fun _ => ()
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Model: the point is `Set`-equivalent to the codiscrete category on two objects (both objects
are uniquely isomorphic, all hom-sets are singletons) (Riehl, Definition 3.5.13). -/
theorem pointToCodiscreteBool_isEquivalence : pointToCodiscreteBool.IsEquivalence where
  essSurj _ := ⟨⟨PUnit.unit⟩, ⟨
    { hom := ↾fun _ => ()
      inv := ↾fun _ => ()
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩
  fullyFaithful a b := by
    rw [isIso_iff_bijective]
    refine ⟨fun f g _ => ?_, fun _ => ⟨eqToHom (Subsingleton.elim a b), rfl⟩⟩
    change (a ⟶ b) at f g
    exact Subsingleton.elim f g

end Equivalence

end HT.Witnesses.CategoryTheory.Enriched.Basic
