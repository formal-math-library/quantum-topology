import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# The square of a derived stack

The pairs of points of a derived stack over one algebra form a derived stack, the target of its
diagonal.
-/

universe u

open CategoryTheory Limits SSet DerivedGeometry InfinityCat.LeftLocalization

namespace ComplementaryLemmas.DerivedArtin

/-- **The square of a derived stack** is a derived stack. -/
theorem isDerivedStack_pairs {k : Type u} [CommRing k] {Y : Over (animatedAlgebras k)}
    (hY : IsDerivedStack Y) : IsDerivedStack (Over.mk (pullback.snd Y.hom Y.hom ≫ Y.hom)) := by
  have hP : leftFibrations (pullback.snd Y.hom Y.hom ≫ Y.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hY.1) hY.1
  refine (isDerivedStack_iff hP).2 fun c => isLocalAlong_of_restricts hP ?_
  have hc := (isLocalAlong_iff_restricts c.inclusion hY.1).1 ((isDerivedStack_iff hY.1).1 hY c)
  have hD := Restricts.pullback (Over.homMk Y.hom (Category.comp_id _) : Y ⟶ Over.mk (𝟙 _))
    hY.1 hY.1 (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) Y.hom hc
    (restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 _)))
    (by change Restricts _ (Over.mk (Y.hom ≫ 𝟙 _)); rw [Category.comp_id]; exact hc)
  change Restricts _ (Over.mk (pullback.snd Y.hom Y.hom ≫ Y.hom ≫ 𝟙 _)) at hD
  rwa [Category.comp_id] at hD

end ComplementaryLemmas.DerivedArtin
