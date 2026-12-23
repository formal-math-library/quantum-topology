import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.InfinityCat.Localization
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement

/-!
# Localisations of chain complexes recognised on the derived infinity-category

A map out of the nerve of chain complexes of a Grothendieck abelian category that inverts the
quasi-isomorphisms extends to the derived infinity-category, and if the extension is an
equivalence the map is a localisation.

## Main results

* `InfinityCat.exists_extension_derivedInfinityCategory`.
-/

universe w v u

open CategoryTheory Simplicial SSet

noncomputable section

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

open CobordismGeneral.Localisation in
/-- A map `L` out of the nerve of chain complexes that inverts quasi-isomorphisms extends along
the map from the fibrant complexes to the derived infinity-category; if the extension is an
equivalence, `L` is a localisation at the quasi-isomorphisms. -/
theorem exists_extension_derivedInfinityCategory {C : SSet.{max u v}} [Quasicategory C]
    (L : nerve (ChainComplex A ℤ) ⟶ C)
    (hL : ∀ e, nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.down ℤ)) e →
      C.IsInvertibleEdge (L.app _ e)) :
    ∃ E : derivedInfinityCategory A ⟶ C,
      AreNaturallyEquivalent (derivedOfFibrant A ≫ E) (nerveMap (IsFibrantComplex A).ι ≫ L) ∧
      (IsEquivalence E → IsLocalization L
        {e | QuasiIso (show ComposableArrows (ChainComplex A ℤ) 1 from e).hom}) := by
  let T := HomologicalComplex.quasiIso A (ComplexShape.down ℤ)
  have hS : ∀ e, nerveEdges (T.inverseImage (IsFibrantComplex A).ι) e →
      C.IsInvertibleEdge ((nerveMap (IsFibrantComplex A).ι ≫ L).app _ e) :=
    fun e he => hL _ he
  obtain ⟨E, hE⟩ := exists_extension (isLocalizationAt_derivedOfFibrant A) ‹Quasicategory C›
    (nerveMap (IsFibrantComplex A).ι ≫ L) hS
  refine ⟨E, areNaturallyEquivalent_of_natEquiv hE, fun he => ?_⟩
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have hr : ∀ ⦃X Y : ChainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso f →
      QuasiIso (R.map f).hom := fun X Y f _ ↦ by
    have := (hη X).2
    have := (hη Y).2
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact quasiIso_of_comp_left (η.app X) _
  let β : 𝟭 (IsFibrantComplex A).FullSubcategory ⟶ (IsFibrantComplex A).ι ⋙ R :=
    { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
  have hloc : IsLocalizationAt (nerveEdges T) (nerveMap R ≫ derivedOfFibrant A) :=
    isLocalizationAt_nerveMap_comp_of_deformation (isLocalizationAt_derivedOfFibrant A) R
      (IsFibrantComplex A).ι hr (fun _ _ _ h ↦ h) η (fun M ↦ (hη M).2) β (fun X ↦ (hη X.obj).2)
  have h : NatEquiv (nerveMap R ≫ derivedOfFibrant A ≫ E) L := by
    refine natEquiv_trans (natEquiv_comp_left _ hE) ?_
    have h₁ := natEquiv_symm (natEquiv_nerveMap_comp_of_app (loc := L) hL η fun X => (hη X).2)
    have h₂ : nerveMap (R ⋙ (IsFibrantComplex A).ι) ≫ L =
        nerveMap R ≫ nerveMap (IsFibrantComplex A).ι ≫ L := rfl
    have h₃ : nerveMap (𝟭 (ChainComplex A ℤ)) ≫ L = L := rfl
    rwa [h₂, h₃] at h₁
  have hcomp := isLocalizationAt_comp_of_isEquivalence hloc he
  rw [Category.assoc] at hcomp
  exact isLocalization_of_isLocalizationAt_mem
    (isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory C› hcomp h)

end InfinityCat
