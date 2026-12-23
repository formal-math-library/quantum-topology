import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.ClosedAdjoint
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.UnitBall

/-!
# Duality for families of compact subspaces of a Euclidean space

Let `Z` be a closed subspace of the product of `Y` with the unit ball of a Euclidean space. The
derived direct image along the projection from `Z` to `Y` has a right adjoint.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_directImagePlus_comp_fibreProj`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open DerivedCategory MicrolocalSheaf.Transform FurtherNotions.VanishingExt

noncomputable section

namespace ComplementaryLemmas

variable (R : Type u) [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]

/-- The derived direct image along a closed embedding has a right adjoint. -/
theorem isLeftAdjoint_directImagePlus_of_isClosedEmbedding {X Y : TopCat.{u}} {i : X ⟶ Y}
    (hi : IsClosedEmbedding i) : (directImagePlus R i).IsLeftAdjoint := by
  have := isLeftAdjoint_pushforward_of_isClosedEmbedding (R := R) hi
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  let adj := Adjunction.ofIsLeftAdjoint (pushforward (ModuleCat.{u} R) i)
  have := adj.right_adjoint_additive
  exact (adj.derivedPlus.ofNatIsoLeft (Functor.rightDerivedPlusIsoOfExact _).symm).isLeftAdjoint

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y Z : TopCat.{u}} [T2Space Y]

/-- The derived direct image along the projection from a closed subspace of the product with the
unit ball has a right adjoint. -/
theorem isLeftAdjoint_directImagePlus_comp_fibreProj {i : Z ⟶ base E Y} (hi : IsClosedEmbedding i)
    (h : ∀ z, ‖(i z).1‖ ≤ 1) : (directImagePlus R (i ≫ fibreProj E Y)).IsLeftAdjoint := by
  obtain ⟨adj⟩ := nonempty_ballAdjunction R E Y
  let C := (closedRegion (0 : C(Y × E × E, ℝ))).preimage (fibreMap E (fibreZero E Y)).hom.continuous
  have hC : Set.range i ⊆ C := by
    rintro _ ⟨z, rfl⟩
    change ‖(i z).1‖ ^ 2 ≤ 1 + 0
    nlinarith [norm_nonneg (i z).1, h z]
  have h₁ := isLeftAdjoint_directImagePlus_of_isClosedEmbedding R hi
  have h₂ := adj.isLeftAdjoint
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) i) :=
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  have (K : DPlus R Z) : IsIso ((Functor.whiskerLeft (directImagePlus R i)
      (cutClosedPlusMap R C)).app K) := isIso_cutClosedPlusMap C fun x hx ↦
    (isZero_mapDerived_obj (moduleStalk R x) (fun G ↦ isZero_pushforward_stalk hi
      (fun h ↦ hx (hC h)) G) K.obj).of_iso ((stalkPlus R x).mapIso
        ((Functor.rightDerivedPlusIsoOfExact (pushforward (ModuleCat.{u} R) i)).app K))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (directImagePlus R i)
    (cutClosedPlusMap R C))
  exact Functor.isLeftAdjoint_of_iso (F := directImagePlus R i ⋙ cutClosedPlus R C ⋙
    directImagePlus R (fibreProj E Y)) (Functor.isoWhiskerRight (asIso (Functor.whiskerLeft
      (directImagePlus R i) (cutClosedPlusMap R C))).symm (directImagePlus R (fibreProj E Y)) ≪≫
        (directImageCompIso R i (fibreProj E Y)).symm)

end ComplementaryLemmas
