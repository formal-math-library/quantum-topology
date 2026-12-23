import Canon.DerivedGeometry.Representation.DerivedCategory
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Nerve
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# The homotopy category of the derived category of representations

The homotopy category of an infinity-category that is the derived category of comodules is the
derived category of the abelian category of comodules, by the map from complexes.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isLocalization`;
* `DerivedGeometry.IsDerivedRepresentationCategory.exists_equivalence_derivedCategory`.
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

open ComoduleTuple SSet.Truncated

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The map from complexes to the derived category gives a functor to its homotopy category that
is a localisation at the quasi-isomorphisms. -/
theorem exists_isLocalization (h : IsDerivedRepresentationCategory k H p l)
    (l₀ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}))
    (h₀ : l₀ ≫ (underlying p).ι = (underlying (ComoduleTuple.proj k H)).ι ≫ l) :
    ∃ G : Point k H ⥤ ((truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory,
      (∀ {X Y : Point k H} (f : X ⟶ Y), Arrow.mk (G.map f) = Arrow.mk (HomotopyCategory.homMk
        ((nerve.edgeMk f).map ((underlyingIso k H).hom ≫ l₀)).toTruncated)) ∧
      G.IsLocalization ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H)
        (ComplexShape.up ℤ)).inverseImage (toCochainFunctor k H)) := by
  obtain ⟨l₁, h₁, hl⟩ := h
  obtain rfl : l₁ = l₀ := (cancel_mono (underlying p).ι).1 (h₁.trans h₀.symm)
  have : Quasicategory (underlying p : SSet.{u + 1}) := hl.1
  have : Quasicategory (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  have hL : IsLocalizationAt (fun e => ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H)
      (ComplexShape.up ℤ)).inverseImage (toCochainFunctor k H))
        (e : ComposableArrows (Point k H) 1).hom) ((underlyingIso k H).hom ≫ l₁) :=
    isLocalizationAt_iso_comp (underlyingIso k H) (fun e => mem_quasiIsoEdges_iff e)
      (isLocalizationAt_mem_of_isLocalization hl)
  obtain ⟨η, -, hmap, -⟩ := exists_functor_homotopyCategory hL
  exact ⟨functorOfMap (((underlyingIso k H).hom ≫ l₁) ≫ η), hmap,
    CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt _ _ hL _ hmap⟩

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]

/-- The homotopy category of the derived category of representations is the derived category of
comodules, compatibly with the maps from complexes. -/
theorem exists_equivalence_derivedCategory (h : IsDerivedRepresentationCategory k H p l)
    (l₀ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}))
    (h₀ : l₀ ≫ (underlying p).ι = (underlying (ComoduleTuple.proj k H)).ι ≫ l) :
    ∃ (G : Point k H ⥤ ((truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory)
      (e : ((truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory ≌
        DerivedCategory (Comod.{u, u, u} k H)),
      (∀ {X Y : Point k H} (f : X ⟶ Y), Arrow.mk (G.map f) = Arrow.mk (HomotopyCategory.homMk
        ((nerve.edgeMk f).map ((underlyingIso k H).hom ≫ l₀)).toTruncated)) ∧
      Nonempty (G ⋙ e.functor ≅ toCochainFunctor k H ⋙ DerivedCategory.Q) := by
  obtain ⟨G, hG, hloc⟩ := h.exists_isLocalization l₀ h₀
  let W := HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)
  let E := (toCochainFunctor k H).asEquivalence
  have : (toCochainFunctor k H ⋙ DerivedCategory.Q).IsLocalization
      (W.inverseImage (toCochainFunctor k H)) :=
    Functor.IsLocalization.of_equivalence_source DerivedCategory.Q W _ _ E.symm
      (fun X Y f hf => MorphismProperty.le_isoClosure _ _
        ((W.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso E.counitIso).app
          (Arrow.mk f))).2 hf))
      (fun X Y f hf => Localization.inverts DerivedCategory.Q W _ hf)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _)
  exact ⟨G, Localization.uniq G (toCochainFunctor k H ⋙ DerivedCategory.Q)
      (W.inverseImage (toCochainFunctor k H)), hG, ⟨Localization.compUniqFunctor _ _ _⟩⟩

end DerivedGeometry.IsDerivedRepresentationCategory
