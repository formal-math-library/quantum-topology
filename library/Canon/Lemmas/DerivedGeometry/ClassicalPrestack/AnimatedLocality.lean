import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleLocalSurjection
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictedDescent
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Étale local surjections over animated algebras

Derived stacks do not distinguish the source and the target of a fully faithful, étale locally
surjective morphism of prestacks in groupoids on ordinary algebras, given that the discrete
embedding takes the Čech conerves of étale coverings to augmented Čech conerves.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_animatedPointsMap`
* `DerivedGeometry.ClassicalPrestack.isUniversalMapTo_animatedPointsMap_comp`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
    ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
      animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
        IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) [F.toFunctor.Full] [F.toFunctor.Faithful]
  (hF : ∀ y : Y.obj, ∃ (x : X.obj) (m : y ⟶ F.obj x),
    (Y.p.map m).hom.toRingHom.Etale ∧ (Y.p.map m).hom.toRingHom.FaithfullyFlat)

include hconerve hF

/-- **Derived stacks are local along fully faithful étale local surjections.** -/
theorem isLocalAlong_animatedPointsMap {W : Over (animatedAlgebras k)} (hW : IsDerivedStack W) :
    IsLocalAlong (animatedPointsMap F) W :=
  (IsLocalOver.iff_of_eq _).1 ((IsLocalOver.pullback_iff _ _ _).1
    (isLocalOver_pointsMap F hF (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom _) hW.1)
      (hasClassicalEtaleDescent_restriction hW hconerve)))

/-- **They keep the universal map to derived stacks.** -/
theorem isUniversalMapTo_animatedPointsMap_comp {Z : Over (animatedAlgebras k)}
    {η : Y.animatedPoints ⟶ Z} (hη : IsUniversalMapTo IsDerivedStack η) :
    IsUniversalMapTo IsDerivedStack (animatedPointsMap F ≫ η) :=
  ⟨hη.1, hη.2.1, fun W hW hP => IsLocalAlong.comp
    (isLocalAlong_animatedPointsMap hconerve F hF hP) (hη.2.2 W hW hP)⟩

end DerivedGeometry.ClassicalPrestack
