import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.BoundedBelow
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Proper
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Restriction
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities

/-!
# Direct images with proper supports on compact pieces

On complexes with support in a closed subspace that is proper over the target, the derived direct
image with proper supports is the derived direct image. So on a compact piece of a space the
cohomology with compact supports is the cohomology.

## Main results

* `ComplementaryLemmas.lowerShriekPushforwardIso`
* `ComplementaryLemmas.cutLowerShriekIso`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open DerivedCategory

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]

/-- Let `i` be a closed embedding, such that `f ∘ i` is proper. On complexes with support in the
subspace the derived direct image with proper supports is the derived direct image. -/
def lowerShriekPushforwardIso {i : Z ⟶ X} (hi : IsClosedEmbedding i) {f : X ⟶ Y}
    (E : ExceptionalInverseImage R f)
    (h : ∀ K : Set Y, IsCompact K → IsCompact ((i ≫ f) ⁻¹' K))
    [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)] :
    directImagePlus R (i ≫ f) ⋙ Plus.ι ≅
      Plus.ι ⋙ (pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek :=
  rightDerivedPlusιIso
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex (properPushforwardIsoPushforward h).inv
      (ComplexShape.up ℤ)) DerivedCategory.Q ≫ restrictComparison hi E)
    fun K _ ↦ by
      have := isIso_restrictComparison_app hi E K
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso (DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex (properPushforwardIsoPushforward (R := R) h).symm
          (ComplexShape.up ℤ)).hom.app K)))) this

/-- On complexes with support in a closed subset that is proper over the target, the derived direct
image with proper supports is the derived direct image. -/
def cutLowerShriekIso {f : X ⟶ Y} (E : ExceptionalInverseImage R f) (C : Closeds X)
    (h : ∀ K : Set Y, IsCompact K → IsCompact ((closedIncl C ≫ f) ⁻¹' K)) :
    cutClosedPlus R C ⋙ Plus.ι ⋙ E.lowerShriek ≅
      cutClosedPlus R C ⋙ directImagePlus R f ⋙ Plus.ι :=
  have := pushforward_preservesFiniteColimits (R := R) (isClosedEmbedding_closedIncl C)
  have : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) (closedIncl C)) :=
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (closedIncl C)).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  Functor.isoWhiskerRight (cutClosedPlusIso R C ≪≫
      Functor.isoWhiskerLeft _ (Functor.rightDerivedPlusIsoOfExact _)) (Plus.ι ⋙ E.lowerShriek) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (closedIncl C))
      ((lowerShriekPushforwardIso (isClosedEmbedding_closedIncl C) E h).symm ≪≫
        Functor.isoWhiskerRight (directImageCompIso R (closedIncl C) f) Plus.ι) ≪≫
    Functor.isoWhiskerRight (cutClosedPlusIso R C).symm (directImagePlus R f ⋙ Plus.ι)

end ComplementaryLemmas
