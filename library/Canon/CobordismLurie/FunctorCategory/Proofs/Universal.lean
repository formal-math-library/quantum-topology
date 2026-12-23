import Canon.CobordismLurie.FunctorCategory.Proofs.Core
import Canon.CobordismLurie.FunctorCategory.Statements

/-!
# The universal property of the functor category

## Main results

* `CobordismLurie.symmMonoidalFun_universalProperty_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits HigherCat
open StandardForms.AnySize (restrictionZigzag)

namespace CobordismLurie

/-- The universal property of the functor category.

Route: the source states the property without proof. The functor category is complete because in a
single direction its levels are transformations out of products with simplices
(`Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun`). The transformations out of the
products with representables form an injectively fibrant diagram, so the forward map is an
adjunction (`FunctorCategory.isWeakEquivalence_restrictAlongSimplices_of_kan`); that diagram is
complete in every direction
(`FunctorCategory.isCompleteSegalSpace_direction_uncollapsedFun`), and its core is the functor
category (`FunctorCategory.exists_isWeakEquivalence_comp_coreι`), by the coherent Yoneda lemma for
the walking cells (`FunctorCategory.isWeakEquivalence_evalCell`). The backward map is a weak
equivalence because maps out of an n-fold Segal space land in the core
(`FunctorCategory.isWeakEquivalence_toUncollapsedMaps_of_isNFoldSegal`). -/
theorem symmMonoidalFun_universalProperty_proved (n : ℕ) (_hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (_hA : ∀ m : SegalGamma, ∃ S : NUpleSimplicialSpace.{u} n,
      IsNFoldSegal S ∧ CobordismProgram.AreWeaklyEquivalent (A.obj m) S) :
    IsCompleteNFoldSegal (symmMonoidalFun A C) ∧
      ∀ E : NUpleSimplicialSpace.{u} n, IsNFoldSegal E →
        IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inl) ∧
          IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inr) :=
  ⟨Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hC.2, fun _ hE =>
    ⟨FunctorCategory.isWeakEquivalence_restrictAlongSimplices_of_kan
      fun d => (hC.2 d.1).2.1 d.2.unop,
      FunctorCategory.isWeakEquivalence_toUncollapsedMaps_of_isNFoldSegal A hC.2 hE⟩⟩

/-- The universal property for categories in the smallest universe. -/
example (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hA : ∀ m : SegalGamma, ∃ S : NUpleSimplicialSpace.{0} n,
      IsNFoldSegal S ∧ CobordismProgram.AreWeaklyEquivalent (A.obj m) S) :
    IsCompleteNFoldSegal (symmMonoidalFun A C) ∧
      ∀ E : NUpleSimplicialSpace.{0} n, IsNFoldSegal E →
        IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inl) ∧
          IsWeakEquivalence ((restrictionZigzag A C E).map WalkingCospan.Hom.inr) :=
  symmMonoidalFun_universalProperty_proved.{0} n hn C hC A hA

end CobordismLurie
