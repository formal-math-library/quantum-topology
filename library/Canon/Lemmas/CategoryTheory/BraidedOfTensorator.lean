/-
Coherent tensorators that respect braidings.
-/
import Canon.Lemmas.CategoryTheory.MonoidalOfTensorator
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided functors from tensorators

## Main result

* `AdditionalLemmas.nonempty_braided_of_essSurj`: an essentially surjective functor with a coherent
  tensorator that respects the braidings is braided.
-/

open CategoryTheory MonoidalCategory

namespace AdditionalLemmas

variable {A B : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* B]
  [MonoidalCategory B] [BraidedCategory B] (F : A ⥤ B)

/-- **An essentially surjective functor with a coherent tensorator that respects the braidings is
braided.** -/
theorem nonempty_braided_of_essSurj [F.EssSurj]
    (μ : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (natL : ∀ {x x' : A} (f : x ⟶ x') (y : A),
      F.map f ▷ F.obj y ≫ (μ x' y).hom = (μ x y).hom ≫ F.map (f ▷ y))
    (natR : ∀ (x : A) {y y' : A} (f : y ⟶ y'),
      F.obj x ◁ F.map f ≫ (μ x y').hom = (μ x y).hom ≫ F.map (x ◁ f))
    (assoc : ∀ x y z, (μ x y).hom ▷ F.obj z ≫ (μ (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
      (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x (y ⊗ z)).hom)
    (braid : ∀ x y, (μ x y).hom ≫ F.map (β_ x y).hom =
      (β_ (F.obj x) (F.obj y)).hom ≫ (μ y x).hom) : Nonempty F.Braided := by
  let u := F.objPreimage (𝟙_ B)
  let e : F.obj u ≅ 𝟙_ B := F.objObjPreimageIso _
  let i : 𝟙_ B ≅ F.obj (𝟙_ A) := e.symm ≪≫ F.mapIso (ρ_ u).symm ≪≫ (μ u (𝟙_ A)).symm ≪≫
    whiskerRightIso e _ ≪≫ λ_ _
  obtain ⟨h, hμ⟩ := F.exists_coreMonoidal_of_tensorator μ natL natR assoc i
  subst hμ
  exact ⟨{ __ := h.toMonoidal, braided := braid }⟩

end AdditionalLemmas
