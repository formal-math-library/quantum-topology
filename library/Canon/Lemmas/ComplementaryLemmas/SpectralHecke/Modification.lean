import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.PointComplement
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.RepresentationTheory.GeometricLanglands.LocSys.RestrictedVariation

/-!
# Modifications of local systems at a point

Two families of local systems on `X` whose restrictions to `X - x` are homotopic give a map to the
spectral Hecke stack at `x`, and every map comes from such families.

## Main results

* `ComplementaryLemmas.SpectralHecke.exists_identity`: the identity modification.
* `ComplementaryLemmas.SpectralHecke.exists_modification`
* `ComplementaryLemmas.SpectralHecke.areNaturallyEquivalentOver_restriction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet
open DerivedGeometry LanglandsStatement InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpectralHecke

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {Z : Prestack k}

/-- The identity modification. -/
theorem exists_identity : ∃ δ : localSystems X Z ⟶ spectralHeckeStackAt x Z,
    δ ≫ spectralHeckeLeft x Z = 𝟙 _ ∧ δ ≫ spectralHeckeRight x Z = 𝟙 _ := by
  obtain ⟨h₁, h₂, -⟩ := pathFibreProduct.lift_projections (f := restriction x Z)
    (g := restriction x Z) (𝟙 (localSystems X Z).obj) (𝟙 _) rfl
  exact ⟨ObjectProperty.homMk (pathFibreProduct.lift (𝟙 _) (𝟙 _) rfl),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₁),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₂)⟩

/-- Two families of local systems with homotopic restrictions to `X - x` form a modification. -/
theorem exists_modification {T : Prestack k} {F₁ F₂ : T ⟶ localSystems X Z}
    (h : AreNaturallyEquivalentOver (localSystems (complement x) Z).obj.hom
      (F₁.hom ≫ restriction x Z).left (F₂.hom ≫ restriction x Z).left) :
    ∃ φ : T ⟶ spectralHeckeStackAt x Z,
      φ ≫ spectralHeckeLeft x Z = F₁ ∧ φ ≫ spectralHeckeRight x Z = F₂ := by
  obtain ⟨-, β, h₁, h₂, hβ, -⟩ := h
  have hβ' := hβ.trans (congrArg (fst _ _ ≫ ·) (Over.w _))
  exact ⟨ObjectProperty.homMk (pathFibreProduct.ofPath F₁.hom F₂.hom β hβ' h₁ h₂),
    ObjectProperty.hom_ext _ (pathFibreProduct.ofPath_fst F₁.hom F₂.hom β hβ' h₁ h₂),
    ObjectProperty.hom_ext _ (pathFibreProduct.ofPath_snd F₁.hom F₂.hom β hβ' h₁ h₂)⟩

/-- The restrictions to `X - x` of the two local systems of a modification are homotopic. -/
theorem areNaturallyEquivalentOver_restriction :
    AreNaturallyEquivalentOver (localSystems (complement x) Z).obj.hom
      ((spectralHeckeLeft x Z).hom ≫ restriction x Z).left
      ((spectralHeckeRight x Z).hom ≫ restriction x Z).left := by
  have := animatedAlgebras.quasicategory k
  exact areNaturallyEquivalentOver_of_overHomotopy (T := (spectralHeckeStackAt x Z).obj)
    (localSystems _ Z).property (pathFibreProduct.homotopy (restriction x Z) (restriction x Z))
    (pathFibreProduct.ι₀_homotopy _ _) (pathFibreProduct.ι₁_homotopy _ _)
    (pathFibreProduct.homotopy_hom _ _)

end ComplementaryLemmas.SpectralHecke

end
