import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteProducts
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ReflectedAlgebra
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.InfinityCat.LocalOverEquivalent
import Canon.Lemmas.InfinityCat.LocalOverPullback

/-!
# The discrete part of a derived stack is continuous

Extended along the reflection onto discrete animated algebras, the part of a derived stack over
discrete animated algebras is again a derived stack: discretisation carries descent cones to
descent cones.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_reflection_discretisation`.
* `DerivedGeometry.isDerivedStack_pullback_discretePart`.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The reflection onto discrete algebras is the discrete algebra of the components. -/
theorem areNaturallyEquivalent_reflection_discretisation :
    AreNaturallyEquivalent (reflection k ≫ (discretePart k).ι)
      (piZero k ≫ ofAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have h₀ := (discreteToAlgebras_ofAlgebraToDiscrete k).comp_left (reflection k)
  rw [Category.comp_id] at h₀
  have h₁ := h₀.comp_right (discretePart k).ι
  rw [Category.assoc, Category.assoc, ofAlgebraToDiscrete, Subcomplex.lift_ι] at h₁
  have h₂ := (areNaturallyEquivalent_reflectedAlgebra k).comp_right (ofAlgebraFunctor k)
  rw [reflectedAlgebra, Category.assoc] at h₂
  exact h₁.symm.trans h₂

/-- **The discrete part of a derived stack gives back a derived stack along the reflection.** -/
theorem isDerivedStack_pullback_discretePart [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {W : Over (animatedAlgebras k)}
    (hW : IsDerivedStack W) :
    IsDerivedStack ((Over.pullback (reflection k)).obj
      (Over.mk ((discretePart k).fromPreimage W.hom))) := by
  have := animatedAlgebras.quasicategory k
  have hA : leftFibrations (Over.mk ((discretePart k).fromPreimage W.hom)).hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (LeftLocalization.isPullback_fromPreimage W.hom (discretePart k)) hW.1
  let G : Over (discretePart k : SSet.{u + 1}) := Over.mk ((discretePart k).fromPreimage W.hom)
  have key : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y) (w : Y ⟶ animatedAlgebras k),
      IsLocalOver W f (w ≫ piZero k ≫ ofAlgebraFunctor k) →
        IsLocalOver (Over.mk (pullback.snd G.hom (reflection k))) f w := fun {X Y} f w h => by
    have h₁ : IsLocalOver W f (w ≫ reflection k ≫ (discretePart k).ι) :=
      (IsLocalOver.iff_of_areNaturallyEquivalent hW.1 f
        (areNaturallyEquivalent_reflection_discretisation.comp_left w)).2 h
    rw [← Category.assoc] at h₁
    exact (IsLocalOver.pullback_iff (reflection k) f w).2
      ((IsLocalOver.iff_of_isPullback (V := W) (V' := G)
        (t := ((discretePart k).preimage W.hom).ι) (r := (discretePart k).ι)
        (LeftLocalization.isPullback_fromPreimage W.hom (discretePart k)) f
        (w ≫ reflection k)).2 h₁)
  refine ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ (reflection k)) hA, fun n F hF => ?_,
    fun A B f he hf X hX => ?_⟩
  · exact key _ F (hW.2.1 n _ (isProductDiagram_piZero_ofAlgebra hF))
  · refine key _ X ?_
    obtain ⟨G, hG⟩ := exists_conerveDiagram_eq (X ≫ piZero k)
    obtain ⟨he', hf', hX'⟩ :=
      (isEtaleConerve_piZero he hf hX hG).isAugmentedCechConerve_ofAlgebra hT
    have h := hW.2.2 _ _ _ he' hf' _ hX'
    rw [← Category.assoc, ← hG]
    exact h

end DerivedGeometry

end
