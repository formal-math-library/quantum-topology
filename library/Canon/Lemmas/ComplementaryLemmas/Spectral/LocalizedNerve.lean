import Canon.AlgebraicTopology.Quasicategory.LocalizedNerve
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SegalOfLocalization

/-!
# Functors on the infinity-category of a category with equivalences

Every object of the infinity-category obtained from a category `C` by inverting a class `W` is
equivalent to an object of `C`. A functor from `C` to an ordinary category that takes `W` to
isomorphisms extends to it. So two objects of `C` that become equivalent have isomorphic images.

## Main results

* `ComplementaryLemmas.exists_extension_localizedNerve`: functors that invert `W` extend.
* `ComplementaryLemmas.nonempty_iso_of_localizedNerve`: equivalent objects have isomorphic images.
* `ComplementaryLemmas.exists_isInvertibleEdge_localizedNerve`: every object comes from `C`.
* `ComplementaryLemmas.isLocalization_nerveMap_of_natEquiv`: a functor with a section is a localisation if
  the composite with the section is the identity up to morphisms which the functor inverts.
-/

universe v u

open CategoryTheory CartesianMonoidalCategory InfinityCat Simplicial SSet
open CobordismGeneral.Localisation (areNaturallyEquivalent_of_natEquiv exists_extension)

namespace ComplementaryLemmas

variable {C D : Type v} [Category.{v} C] [Category.{v} D] {W : MorphismProperty C}

/-- A morphism in `W` becomes an equivalence. -/
theorem isInvertibleEdge_toLocalizedNerve {X Y : C} (f : X ⟶ Y) (hf : W f) :
    IsInvertibleEdge ((nerve.edgeMk f).map (toLocalizedNerve W)) := by
  have h := isLocalization_toLocalizedNerve W
  have := h.1
  exact isInvertibleEdge_of_edge_eq
    (f := Edge.mk' ((toLocalizedNerve W).app _ (nerve.edgeMk f).edge)) rfl
      ((invertsEdge_iff _ _).2
        ((isLocalizationAt_mem_of_isLocalization h).1 (nerve.edgeMk f).edge hf))

/-- A functor to an ordinary category that takes `W` to isomorphisms extends. -/
theorem exists_extension_localizedNerve (G : C ⥤ D) (hG : W.IsInvertedBy G) :
    ∃ F : localizedNerve W ⟶ nerve D,
      AreNaturallyEquivalent (toLocalizedNerve W ≫ F) (nerveMap G) := by
  have h := isLocalization_toLocalizedNerve W
  have := h.1
  obtain ⟨F, hF⟩ := exists_extension (isLocalizationAt_mem_of_isLocalization h)
    (E := nerve D) inferInstance (nerveMap G) fun e he => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have : IsIso (G.map f) := hG f he
      refine (invertsEdge_iff (nerveMap G) _).1 ?_
      exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (G.map f))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
        (isInvertibleEdge_edgeMk_of_isIso (G.map f))
  exact ⟨F, areNaturallyEquivalent_of_natEquiv hF⟩

/-- Objects that become equivalent have isomorphic images under a functor that takes `W` to
isomorphisms. -/
theorem nonempty_iso_of_localizedNerve (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C}
    {e : Edge ((toLocalizedNerve W).app _ (nerveEquiv.symm X))
      ((toLocalizedNerve W).app _ (nerveEquiv.symm Y))} (he : IsInvertibleEdge e) :
    Nonempty (G.obj X ≅ G.obj Y) := by
  obtain ⟨F, H, h₀, h₁, hH⟩ := exists_extension_localizedNerve G hG
  have hi (Z : C) : IsIso (nerve.homEquiv (componentEdge H h₀ h₁ (nerveEquiv.symm Z))) := by
    refine (isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq ?_ (hH (nerveEquiv.symm Z)))
    exact component_eq_app_σ H (nerveEquiv.symm Z)
  have he' := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map F)
  exact ⟨(@asIso _ _ _ _ _ (hi X)).symm ≪≫ @asIso _ _ _ _ _ he' ≪≫ @asIso _ _ _ _ _ (hi Y)⟩

/-- Every object is equivalent to one of `C`. -/
theorem exists_isInvertibleEdge_localizedNerve (x : (localizedNerve W) _⦋0⦌) :
    ∃ (X : C) (e : Edge ((toLocalizedNerve W).app _ (nerveEquiv.symm X)) x),
      IsInvertibleEdge e := by
  have h := isLocalization_toLocalizedNerve W
  have := h.1
  obtain ⟨a, ⟨α⟩⟩ :=
    exists_vertexIso_of_isLocalizationAt (isLocalizationAt_mem_of_isLocalization h) x
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq α.hom
  exact ⟨X, e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ α.isIso_hom)⟩

open CobordismGeneral.Localisation in
/-- A functor with a section is the localisation at the morphisms which it inverts, if every map
that inverts them also identifies the composite with the section with the identity. -/
theorem isLocalization_nerveMap_of_natEquiv {A B : Type u} [Category.{v} A] [Category.{v} B]
    (F : A ⥤ B) (G : B ⥤ A) (ε : G ⋙ F ≅ 𝟭 B)
    (h : ∀ (L : SSet.{max u v}) [Quasicategory L] (i : nerve A ⟶ L),
      (∀ e, nerveEdges ((MorphismProperty.isomorphisms B).inverseImage F) e →
        L.IsInvertibleEdge (i.app _ e)) → NatEquiv i (nerveMap (F ⋙ G) ≫ i)) :
    IsLocalization (nerveMap F) {e | IsIso (F.map (e : ComposableArrows A 1).hom)} := by
  have hloc : IsLocalizationAt (nerveEdges (MorphismProperty.isomorphisms B)) (𝟙 (nerve B)) := by
    refine isLocalizationAt_id_of_invertible fun e he => (invertsEdge_iff (𝟙 _) e).1 ?_
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso f := he
    exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)
  have hB := natEquiv_nerveMap_comp_of_app (T := MorphismProperty.isomorphisms B)
    hloc.1 ε.inv fun b => inferInstanceAs (IsIso (ε.inv.app b))
  have h := isLocalizationAt_nerveMap_comp_of_natEquiv hloc F G (fun _ _ _ hf => hf)
    (fun _ _ f (hf : IsIso f) => inferInstanceAs (IsIso ((G ⋙ F).map f))) (fun L _ i hi => h L i hi)
    hB
  rw [Category.comp_id] at h
  exact isLocalization_of_isLocalizationAt_mem h

end ComplementaryLemmas
