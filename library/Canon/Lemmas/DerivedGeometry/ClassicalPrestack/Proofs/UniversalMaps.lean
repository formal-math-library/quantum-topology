import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.AnimatedLocality
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# Derived stacks of equivalent prestacks and of products

A prestack in groupoids on ordinary algebras has a derived stack, the target of the universal map to
derived stacks.  Equivalent prestacks have the same derived stack, and the derived stack of a
product is the product of the derived stacks.

## Main results

* `DerivedGeometry.ClassicalPrestack.isUniversalMapTo_toPrestackMap_comp`
* `DerivedGeometry.ClassicalPrestack.isUniversalMapTo_prodLift`
-/

universe u

open CategoryTheory Limits SSet InfinityCat LanglandsTheory.BunPicard

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

section

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {Z : Prestack k}

/-- Universal maps to derived stacks out of the extension of a prestack and out of its points. -/
theorem isUniversalMapTo_toPrestackUnit_comp_iff {β : X.toPrestack ⟶ Z} :
    IsUniversalMapTo IsDerivedStack (X.toPrestackUnit ≫ β.hom) ↔
      IsUniversalMapTo IsDerivedStack β.hom :=
  ⟨fun h => ⟨h.1, h.2.1, fun W hW hW' =>
    IsLocalAlong.of_comp_left (X.isLocalAlong_toPrestackUnit hW) (h.2.2 W hW hW')⟩,
  fun h => ⟨h.1, h.2.1, fun W hW hW' =>
    (X.isLocalAlong_toPrestackUnit hW).comp (h.2.2 W hW hW')⟩⟩

end

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {Z Z' : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Equivalent prestacks have the same derived stack.** -/
theorem isUniversalMapTo_toPrestackMap_comp (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    [F.toFunctor.Full] [F.toFunctor.Faithful] (hF : ReachesPoints F) {β : Y.toPrestack ⟶ Z}
    (hβ : IsUniversalMapTo IsDerivedStack β.hom) :
    IsUniversalMapTo IsDerivedStack (toPrestackMap F ≫ β).hom := by
  refine isUniversalMapTo_toPrestackUnit_comp_iff.1 ?_
  have h : X.toPrestackUnit ≫ (toPrestackMap F ≫ β).hom =
      animatedPointsMap F ≫ Y.toPrestackUnit ≫ β.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.hom) (toPrestackUnit_naturality F)).trans
      (Category.assoc _ _ _))
  rw [h]
  refine isUniversalMapTo_animatedPointsMap_comp
    SatakeTheory.DerivedFoundations.exists_isAugmentedCechConerve_conerveDiagram F (fun y => ?_)
      (isUniversalMapTo_toPrestackUnit_comp_iff.2 hβ)
  obtain ⟨x, φ, hφ⟩ := hF y
  have := isIso_of_isHomLift_id Y φ (R := Y.p.obj y)
  have h := ConcreteCategory.bijective_of_isIso (Y.p.map (inv φ))
  exact ⟨x, inv φ, RingHom.Etale.of_bijective h, RingHom.FaithfullyFlat.of_bijective h⟩

/-- **The derived stack of a product** is the product of the derived stacks. -/
theorem isUniversalMapTo_prodLift {β : X.toPrestack ⟶ Z}
    (hβ : IsUniversalMapTo IsDerivedStack β.hom) {γ : Y.toPrestack ⟶ Z'}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) :
    IsUniversalMapTo IsDerivedStack (Prestack.prod.lift
      (toPrestackMap (fiberProductFst X.toFinal Y.toFinal) ≫ β)
      (toPrestackMap (fiberProductSnd X.toFinal Y.toFinal) ≫ γ)).hom := by
  have hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hs : IsDerivedStack (Prestack.prod Z Z').obj := isDerivedStack_prod hβ.2.1 hγ.2.1
  refine isUniversalMapTo_toPrestackUnit_comp_iff.1 ⟨hs.1, hs, fun W hW hW' => ?_⟩
  refine isLocalAlong_pairs_of_isUniversalMapTo (T := (X.prod Y).animatedPoints) X hE
    (fun _ => inferInstance) (LanglandsTheory.isPullback_pointsMap_prod X Y).flip
    (isUniversalMapTo_toPrestackUnit_comp_iff.2 hβ) (isUniversalMapTo_toPrestackUnit_comp_iff.2 hγ)
    hW (fun V hV => isDerivedStack_mappingFibration_of_isEquivalence hE hV hW') _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact congrArg (CommaMorphism.left ∘ (· ≫ β.hom)) (toPrestackUnit_naturality _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact congrArg (CommaMorphism.left ∘ (· ≫ γ.hom)) (toPrestackUnit_naturality _)

end DerivedGeometry.ClassicalPrestack

end
