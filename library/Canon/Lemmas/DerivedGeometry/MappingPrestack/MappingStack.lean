import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.MappingPrestack.AlgebraCoproduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationConerve

/-!
# Mapping prestacks into derived stacks

Maps into a derived stack form a derived stack when coproduct with a fixed animated algebra keeps
finite product diagrams and étale faithfully flat maps.

## Main result

* `DerivedGeometry.isDerivedStack_mappingFibration`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Maps into a derived stack form a derived stack**, given that the endomorphisms formed by
coproducts with a fixed algebra keep product diagrams and étale faithfully flat maps. -/
theorem isDerivedStack_mappingFibration [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {Z W : Over (animatedAlgebras k)}
    (hZ : leftFibrations Z.hom) (hW : IsDerivedStack W)
    (hsum : ∀ (s : (animatedAlgebras k) _⦋0⦌)
      (τ : animatedAlgebras k ⟶ pointTriples s (Over.mk (𝟙 (animatedAlgebras k)))),
      τ ≫ pointTriples.base s (Over.mk (𝟙 _)) = 𝟙 _ →
      (∀ a, IsInitialOver (pointTriples.base s (Over.mk (𝟙 _))) (τ.app _ a)) →
      (∀ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k), IsProductDiagram F →
        IsProductDiagram (F ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))) ∧
      ∀ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge → animatedAlgebras.IsFaithfullyFlat f.edge →
          animatedAlgebras.IsEtale (f.map (τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))).edge ∧
            animatedAlgebras.IsFaithfullyFlat
              (f.map (τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))).edge) :
    IsDerivedStack (mappingFibration Z W) := by
  obtain ⟨-, hS, -⟩ := id hE
  have hM : leftFibrations (mappingFibration Z W).hom := mappingFibration.leftFibrations_hom hW.1
  have hlocal : ∀ {K K' : Over (animatedAlgebras k)} (g : K ⟶ K') [Mono g.left],
      (∀ (s : (animatedAlgebras k) _⦋0⦌)
        (τ : animatedAlgebras k ⟶ pointTriples s (Over.mk (𝟙 (animatedAlgebras k)))),
        τ ≫ pointTriples.base s (Over.mk (𝟙 _)) = 𝟙 _ →
        (∀ a, IsInitialOver (pointTriples.base s (Over.mk (𝟙 _))) (τ.app _ a)) →
        IsLocalAlong (Over.homMk g.left rfl :
          Over.mk (g.left ≫ K'.hom ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 _))) ⟶
            Over.mk (K'.hom ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 _)))) W) →
      IsLocalAlong g (mappingFibration Z W) := fun g _ h ↦ by
    refine (isLocalAlong_iff_restricts g hM).2 (restricts_mappingFibration_of_sections hZ g hW.1
      (exists_isStronglyInitial_underObjects_sliceEnd hE) fun s τ hτ hinit ↦ ?_)
    exact (isLocalAlong_iff_restricts _ hW.1).1 (h s τ hτ hinit)
  refine ⟨hM, fun n F hF ↦ hlocal _ fun s τ hτ hinit ↦ ?_,
    fun A B f hf hf' X hX ↦ hlocal _ fun s τ hτ hinit ↦ ?_⟩
  · exact hW.2.1 n _ ((hsum s τ hτ hinit).1 n F hF)
  · obtain ⟨h₁, h₂⟩ := (hsum s τ hτ hinit).2 A B f hf hf'
    exact hW.2.2 _ _ _ h₁ h₂ _ (pointTriples.isAugmentedCechConerve_comp s τ hτ hinit f hX)

end DerivedGeometry
