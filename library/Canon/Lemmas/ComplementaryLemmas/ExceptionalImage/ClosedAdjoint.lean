import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.Products
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Restriction
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-!
# Exceptional inverse images on closed subspaces

The direct image along a closed embedding preserves colimits, so it has a right adjoint. If the
exceptional inverse image along `f` exists, so does the one along the restriction of `f` to a closed
subspace.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_pushforward_of_isClosedEmbedding`
* `ComplementaryLemmas.nonempty_exceptionalInverseImage_of_isClosedEmbedding`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R]

section Adjoint

variable {X Y : TopCat.{u}} {i : X ⟶ Y} (hi : IsClosedEmbedding i)

include hi

open scoped Classical in
/-- The direct image along a closed embedding preserves colimits. -/
theorem preservesColimits_pushforward_of_isClosedEmbedding :
    PreservesColimits (pushforward (ModuleCat.{u} R) i) where
  preservesColimitsOfShape {J _} :=
    { preservesColimit {D} := by
        suffices IsIso (colimit.post D (pushforward (ModuleCat.{u} R) i)) from
          preservesColimit_of_isIso_post _ _
        refine isIso_of_moduleStalk _ fun y ↦ ?_
        have : (moduleStalk R y).IsLeftAdjoint := (stalkSkyscraperSheafAdjunction y).isLeftAdjoint
        by_cases hy : y ∈ Set.range i
        · obtain ⟨x, rfl⟩ := hy
          have : (moduleStalk R x).IsLeftAdjoint :=
            (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
          have : PreservesColimitsOfShape J (pushforward (ModuleCat.{u} R) i ⋙
              moduleStalk R (i x)) :=
            preservesColimitsOfShape_of_natIso (pushforwardStalkIso hi.toIsEmbedding x).symm
          have h := colimit.post_post D (pushforward (ModuleCat.{u} R) i) (moduleStalk R (i x))
          have : IsIso (colimit.post (D ⋙ pushforward (ModuleCat.{u} R) i) (moduleStalk R (i x)) ≫
              (moduleStalk R (i x)).map (colimit.post D (pushforward (ModuleCat.{u} R) i))) := by
            rw [h]
            infer_instance
          exact IsIso.of_isIso_comp_left (colimit.post _ _) _
        · have h₁ : IsZero ((moduleStalk R y).obj
              (colimit (D ⋙ pushforward (ModuleCat.{u} R) i))) :=
            ((isColimitOfPreserves (moduleStalk R y) (colimit.isColimit _)).isZero_pt
              (Functor.isZero _ fun j ↦ isZero_pushforward_stalk hi hy (D.obj j)))
          exact ⟨0, h₁.eq_of_src _ _, (isZero_pushforward_stalk hi hy _).eq_of_src _ _⟩ }

/-- The direct image along a closed embedding has a right adjoint. -/
theorem isLeftAdjoint_pushforward_of_isClosedEmbedding :
    (pushforward (ModuleCat.{u} R) i).IsLeftAdjoint :=
  have := preservesColimits_pushforward_of_isClosedEmbedding (R := R) hi
  isLeftAdjoint_of_preservesColimits_of_isSeparating
    (isSeparator_separator (X.Sheaf (ModuleCat.{u} R))) _

end Adjoint

variable {X Y Z : TopCat.{u}} {i : Z ⟶ X} (hi : IsClosedEmbedding i) {f : X ⟶ Y}
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Z.Sheaf (ModuleCat.{u} R))]

include hi in
/-- If the exceptional inverse image along `f` exists, so does the one along the restriction of `f`
to a closed subspace. -/
theorem nonempty_exceptionalInverseImage_of_isClosedEmbedding (E : ExceptionalInverseImage R f) :
    Nonempty (ExceptionalInverseImage R (i ≫ f)) := by
  have := pushforward_preservesFiniteColimits (R := R) hi
  have := isLeftAdjoint_pushforward_of_isClosedEmbedding (R := R) hi
  have := isLeftAdjoint_Qh_of_isGrothendieckAbelian.{w, u} (A := X.Sheaf (ModuleCat.{u} R))
  let adj := Adjunction.ofIsLeftAdjoint (pushforward (ModuleCat.{u} R) i)
  have := adj.right_adjoint_additive
  exact ⟨{
    lowerShriek := (pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek
    α := restrictComparison hi E
    isRightDerivedFunctor := isRightDerivedFunctor_restrictComparison hi E
    functor := E.functor ⋙ DerivedCategory.kInjectiveDerived _
    adj := adj.mapDerivedCategory.comp E.adj }⟩

end ComplementaryLemmas
