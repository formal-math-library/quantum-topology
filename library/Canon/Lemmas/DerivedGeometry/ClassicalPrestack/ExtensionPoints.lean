import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.SectionsOfUniversal

/-!
# The extension of the points of a prestack, over ordinary algebras

A map from the points of a prestack in groupoids to a left fibration over animated algebras along
which all left fibrations are local is the left Kan extension of the points.  As the discrete
embedding is fully faithful, the extension restricts to the points over ordinary algebras.

## Main results

* `SSet.isEquivalenceOver_of_isLocalAlong`: a map of left fibrations along which all left
  fibrations are local is an equivalence over the base.
* `DerivedGeometry.ClassicalPrestack.isEquivalenceOver_extensionPoints`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B]

/-- A map of left fibrations along which all left fibrations are local is an equivalence over the
base. -/
theorem isEquivalenceOver_of_isLocalAlong {T U : Over B} (hT : leftFibrations T.hom)
    (hU : leftFibrations U.hom) (η : T ⟶ U)
    (h : ∀ W : Over B, leftFibrations W.hom → IsLocalAlong η W) :
    IsEquivalenceOver T.hom U.hom η.left := by
  obtain ⟨g, hg⟩ := (h T hT).exists_comp_areNaturallyEquivalentOver hT (𝟙 T)
  have := hU.innerFibration
  refine ⟨Over.w η, g.left, Over.w g,
    CatTransfer.areNaturallyEquivalentOver_symm hT.isCoCartesianFibration hg,
    (h U hU).areNaturallyEquivalentOver hU (f := g ≫ η) (f' := 𝟙 U) ?_⟩
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (r := U.hom) η.left (Over.w η) hg
  rw [Over.comp_left, Over.id_left, Category.id_comp, Category.assoc] at h'
  rw [Category.comp_id]
  exact h'

end SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The comparison of the points with the restriction of an extension to ordinary algebras. -/
abbrev toExtensionPoints {D : Over (animatedAlgebras k : SSet.{u + 1})}
    (i : X.animatedPoints ⟶ D) : X.points ⟶
      pullback D.hom (animatedAlgebras.ofAlgebraFunctor k) :=
  pullback.lift i.left X.pointsProjection (Over.w i)

open animatedAlgebras in
/-- The restriction of a left fibration to ordinary algebras maps by an equivalence to its part
over the discrete ones. -/
theorem exists_isEquivalence_toDiscretePreimage {D : Over (animatedAlgebras k : SSet.{u + 1})}
    (hD : leftFibrations D.hom) :
    ∃ m : pullback D.hom (ofAlgebraFunctor k) ⟶ ((discretePart k).preimage D.hom : SSet.{u + 1}),
      m ≫ ((discretePart k).preimage D.hom).ι = pullback.fst D.hom (ofAlgebraFunctor k) ∧
      m ≫ (discretePart k).fromPreimage D.hom =
        pullback.snd D.hom (ofAlgebraFunctor k) ≫ ofAlgebraToDiscrete k ∧
      InfinityCat.IsEquivalence m := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  have hV : leftFibrations ((discretePart k).fromPreimage D.hom) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (LeftLocalization.isPullback_fromPreimage D.hom (discretePart k)) hD
  have hB := LeftLocalization.isPullback_fromPreimage D.hom (discretePart k)
  have hoA : ofAlgebraToDiscrete k ≫ (discretePart k).ι = ofAlgebraFunctor k :=
    SSet.Subcomplex.lift_ι (ofAlgebraFunctor k) (range_ofAlgebraFunctor_le k)
  obtain ⟨m, hm₁, hm₂⟩ := hB.exists_lift (pullback.fst D.hom (ofAlgebraFunctor k))
    (pullback.snd D.hom (ofAlgebraFunctor k) ≫ ofAlgebraToDiscrete k)
    (pullback.condition.trans (((congrArg (pullback.snd D.hom (ofAlgebraFunctor k) ≫ ·)
      hoA).symm).trans (Category.assoc _ _ _).symm))
  have sqm : IsPullback m (pullback.snd D.hom (ofAlgebraFunctor k))
      ((discretePart k).fromPreimage D.hom) (ofAlgebraToDiscrete k) := by
    refine IsPullback.of_right ?_ hm₂ hB
    rw [hm₁, hoA]
    exact IsPullback.of_hasPullback D.hom (ofAlgebraFunctor k)
  have ho := isEquivalence_ofAlgebraToDiscrete k
  obtain ⟨-, -, g, -, hg⟩ := id ho
  exact ⟨m, hm₁, hm₂,
    ((leftFibrations.isCoCartesianFibration hV).exists_isEquivalence_lift_of_isPullback
      sqm ho hg.symm).1⟩

open animatedAlgebras in
/-- A map into a left fibration along which all left fibrations are local stays so over the
discrete algebras. -/
theorem isLocalAlong_lift_discretePreimage {T : SSet.{u + 1}}
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : leftFibrations D.hom) (f : T ⟶ D.left)
    (p : T ⟶ (discretePart k : SSet.{u + 1}))
    (f₀ : T ⟶ ((discretePart k).preimage D.hom : SSet.{u + 1}))
    (hf₀ : f₀ ≫ ((discretePart k).preimage D.hom).ι = f)
    (hp : f₀ ≫ (discretePart k).fromPreimage D.hom = p)
    (hi : ∀ W : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations W.hom →
      IsLocalOver W f D.hom)
    {G : Over (discretePart k : SSet.{u + 1})} (hG : leftFibrations G.hom) :
    IsLocalAlong (Over.homMk f₀ hp : Over.mk p ⟶ Over.mk ((discretePart k).fromPreimage D.hom))
      G := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  have w : f ≫ D.hom = p ≫ (discretePart k).ι := by
    rw [← hf₀, ← hp, Category.assoc, Category.assoc]
    exact congrArg (f₀ ≫ ·) (LeftLocalization.isPullback_fromPreimage D.hom (discretePart k)).w
  exact IsLocalAlong.preimage (discretePart k) (reflection k) (reflectionHomotopy k)
    lift_zero_reflectionHomotopy lift_one_reflectionHomotopy whiskerLeft_ι_reflectionHomotopy
    isInvertibleEdge_reflection_track hD
    (η := (Over.homMk f w : (Over.map (discretePart k).ι).obj (Over.mk p) ⟶ D)) _ hf₀ hG
    ((IsLocalOver.iff_of_eq w).1 (hi _ (MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback G.hom (reflection k)) hG)))

open animatedAlgebras in
/-- **The extension of the points restricts to the points over ordinary algebras.** -/
theorem isEquivalenceOver_extensionPoints {D : Over (animatedAlgebras k : SSet.{u + 1})}
    (hD : leftFibrations D.hom) (i : X.animatedPoints ⟶ D)
    (hi : ∀ W : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations W.hom →
      IsLocalAlong i W) :
    IsEquivalenceOver X.pointsProjection (pullback.snd D.hom (ofAlgebraFunctor k))
      (X.toExtensionPoints i) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  obtain ⟨m, hm₁, hm₂, hm⟩ := exists_isEquivalence_toDiscretePreimage hD
  have hr : X.toExtensionPoints i ≫ pullback.snd D.hom (ofAlgebraFunctor k) =
      X.pointsProjection := pullback.lift_snd _ _ _
  have hi' : ∀ W : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations W.hom →
      IsLocalOver W i.left D.hom :=
    fun W hW => (IsLocalOver.iff_of_eq (Over.w i)).2 (hi W hW)
  refine SSet.isEquivalenceOver_of_isLocalAlong (T := Over.mk X.pointsProjection)
    (U := Over.mk (pullback.snd D.hom (ofAlgebraFunctor k))) X.leftFibrations_pointsProjection
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback D.hom (ofAlgebraFunctor k)) hD)
    (Over.homMk (X.toExtensionPoints i) hr) fun W hW => ?_
  refine (IsLocalOver.iff_of_eq hr).1 (isLocalAlong_of_isEquivalence_base
    (isEquivalence_ofAlgebraToDiscrete k) (pullback.snd D.hom (ofAlgebraFunctor k))
    (X.toExtensionPoints i) (fun G hG => ?_) hW)
  have hcomp : (X.toExtensionPoints i ≫ m) ≫ ((discretePart k).preimage D.hom).ι = i.left :=
    (Category.assoc _ _ _).trans ((congrArg (X.toExtensionPoints i ≫ ·) hm₁).trans
      (pullback.lift_fst _ _ _))
  have hp : (X.toExtensionPoints i ≫ m) ≫ (discretePart k).fromPreimage D.hom =
      X.toExtensionPoints i ≫ pullback.snd D.hom (ofAlgebraFunctor k) ≫ ofAlgebraToDiscrete k :=
    (Category.assoc _ _ _).trans (congrArg (X.toExtensionPoints i ≫ ·) hm₂)
  have h := isLocalAlong_lift_discretePreimage hD i.left _ _ hcomp hp hi' hG
  let b : Over.mk (pullback.snd D.hom (ofAlgebraFunctor k) ≫ ofAlgebraToDiscrete k) ⟶
      Over.mk ((discretePart k).fromPreimage D.hom) := Over.homMk m hm₂
  exact IsLocalAlong.of_comp_right (isLocalAlong_of_isEquivalence b hm hG) h

end DerivedGeometry.ClassicalPrestack

end
