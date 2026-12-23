import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Morphisms of derived categories under an exact left adjoint

Let `F` be an exact functor of abelian categories with a right adjoint `G`, and let `F N ⟶ I` be a
K-injective resolution. If its adjunct `N ⟶ G I` is a quasi-isomorphism, then `F` is bijective on
the morphisms to `N` of the derived categories.

## Main results

* `CategoryTheory.Adjunction.map_bijective_of_resolution`
-/

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory

/-- Isomorphic functors are bijective on the same morphisms. -/
theorem Functor.map_bijective_of_natIso {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] {F G : C ⥤ D} (e : F ≅ G) {X Y : C}
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) : Function.Bijective (G.map : (X ⟶ Y) → _) := by
  refine ⟨fun f g hfg => h.1 ?_, fun φ => ?_⟩
  · rw [← cancel_mono (e.hom.app Y), e.hom.naturality, e.hom.naturality, hfg]
  · obtain ⟨f, hf⟩ := h.2 (e.hom.app X ≫ φ ≫ e.inv.app Y)
    exact ⟨f, by rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, hf]; simp⟩

namespace Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- Let the adjunct `N ⟶ G I` of a K-injective resolution of `F N` be a quasi-isomorphism. Then
the exact functor `F` is bijective on morphisms to `N` of the derived category. -/
theorem map_bijective_of_resolution (adj : F ⊣ G) {N : CochainComplex C ℤ}
    {I : CochainComplex D ℤ} [I.IsKInjective]
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj N ⟶ I) [QuasiIso φ]
    (hφ : QuasiIso (adj.mapComplexes.unit.app N ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) (X : DerivedCategory C) :
    Function.Bijective (F.mapDerivedCategory.map : (X ⟶ DerivedCategory.Q.obj N) → _) := by
  let ψ := untransposeComplexHom adj φ
  have hψ : ψ = adj.mapComplexes.unit.app N ≫ (G.mapHomologicalComplex _).map φ :=
    HomologicalComplex.hom_ext _ _ fun n => adj.homEquiv_unit _ _ _
  have : QuasiIso ψ := hψ ▸ hφ
  have h := map_derivedCounitAt adj ψ
  rw [transpose_untranspose] at h
  have : IsIso (derivedCounitAt adj I) := by
    have : IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map ψ) ≫ derivedCounitAt adj I) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.mapDerivedCategory.map (DerivedCategory.Q.map ψ)) _
  refine F.mapDerivedCategory.map_bijective_of_iso (Iso.refl X)
    (asIso (DerivedCategory.Q.map ψ)).symm ?_
  have hb := bijective_map_comp_derivedCounitAt adj I X
  refine ⟨fun f g hfg => hb.1 (congrArg (· ≫ derivedCounitAt adj I) hfg), fun φ => ?_⟩
  obtain ⟨f, hf⟩ := hb.2 (φ ≫ derivedCounitAt adj I)
  exact ⟨f, (cancel_mono _).1 hf⟩

end Adjunction

end CategoryTheory
