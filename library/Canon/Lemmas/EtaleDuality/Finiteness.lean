import Canon.Lemmas.Algebra.Homology.DerivedCategory.FiniteImage
import Canon.Lemmas.EtaleDuality.Constructible

/-!
# Finiteness of direct images from duality

Let `f : X ⟶ Y` be a morphism of schemes whose derived direct image is left adjoint to a shifted
inverse image. Then the direct image of a constructible complex is constructible.

## Main results

* `EtaleDuality.EtaleComplex.IsConstructible.of_injective`: the statement for one complex.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}}

/-- **Finiteness from duality**: a complex `M` on `Y` is constructible if the morphisms from `M` to
the complexes `N` embed into the morphisms from a constructible complex on `X` to the shifted
inverse images of `N`. -/
theorem IsConstructible.of_injective {f : X ⟶ Y} {K : EtaleComplex κ X} {M : EtaleComplex κ Y}
    {d : ℤ} {η : K ⟶ ((pull κ f).obj M)⟦d⟧} (hK : IsConstructible K)
    (hη : ∀ N, Function.Injective fun φ : M ⟶ N ↦ η ≫ (shiftFunctor _ d).map ((pull κ f).map φ))
    (hX : (isNoetherianObject (C := EtaleSheaf κ X)).IsSeparating)
    (hY : (isNoetherianObject (C := EtaleSheaf κ Y)).IsSeparating) : IsConstructible M := by
  let R := pull κ f ⋙ shiftFunctor _ d
  let e (n : ℤ) : Plus.singleFunctor _ n ⋙ R ≅ EtaleSheaf.pull κ f ⋙ Plus.singleFunctor _ (n - d) :=
    Functor.isoWhiskerRight (pullSingleIso κ f n) (shiftFunctor _ d) ≪≫
      Functor.isoWhiskerLeft (EtaleSheaf.pull κ f)
        ((Plus.singleFunctors _).shiftIso d (n - d) n (by lia))
  have hR (N : EtaleComplex κ Y) : Function.Injective fun φ : M ⟶ N ↦ η ≫ R.map φ := hη N
  refine ⟨?_, fun n ↦ ?_⟩
  · obtain ⟨⟨b, hb⟩, -⟩ := hK
    exact ⟨b + d, (plus_isLE_iff _ _).2 fun n hn ↦
      Plus.isZero_homology_of_injective.{u} hR (e n) (b := b) (by lia)⟩
  · exact Plus.isNoetherianObject_homology_of_injective.{u} hR (e n) hY
      (hK.prop fun F hF ↦ Plus.mapsToFiniteSums_single hX hF)

end EtaleDuality.EtaleComplex
