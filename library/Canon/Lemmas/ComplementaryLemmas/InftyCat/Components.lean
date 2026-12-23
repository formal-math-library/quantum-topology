import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.LocalizationQuasiIso

/-!
# Invariants of localizations

Objects of a category that become equivalent in a localization have isomorphic images under every
functor that inverts the morphisms. So equivalent ∞-categories have the same set of components.

## Main results

* `ComplementaryLemmas.nonempty_iso_of_isInvertibleEdge`
* `ComplementaryLemmas.InftyCat.nonempty_equiv_π₀`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat

namespace ComplementaryLemmas

/-- An invertible edge of a nerve is an isomorphism. -/
theorem isIso_homEquiv_of_isInvertibleEdge {E : Type (u + 1)} [Category.{u + 1} E]
    {a b : (nerve E) _⦋0⦌} {e : Edge a b} (h : IsInvertibleEdge e) : IsIso (nerve.homEquiv e) := by
  obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := h
  have h₁ : nerve.homEquiv e ≫ nerve.homEquiv g = 𝟙 _ :=
    (nerve.homEquiv_comp cg).trans (nerve.homEquiv_id _)
  have h₂ : nerve.homEquiv l ≫ nerve.homEquiv e = 𝟙 _ :=
    (nerve.homEquiv_comp cl).trans (nerve.homEquiv_id _)
  have : IsSplitMono (nerve.homEquiv e) := ⟨⟨_, h₁⟩⟩
  have : Epi (nerve.homEquiv e) := epi_of_epi_fac h₂
  exact isIso_of_epi_of_isSplitMono _

/-- Objects of a category that are equivalent in a localization have isomorphic images under every
functor that inverts the morphisms. -/
theorem nonempty_iso_of_isInvertibleEdge {A : Type (u + 1)} [Category.{u} A]
    {W : MorphismProperty A} {D : SSet.{u + 1}} {L : nerve A ⟶ D}
    (h : IsLocalization L {e | W (e : ComposableArrows A 1).hom}) {B : Type (u + 1)}
    [Category.{u + 1} B] (Φ : A ⥤ B) (hΦ : W.IsInvertedBy Φ) {x y : A}
    {e : Edge (L.app _ (nerveEquiv.symm x)) (L.app _ (nerveEquiv.symm y))}
    (he : IsInvertibleEdge e) : Nonempty (Φ.obj x ≅ Φ.obj y) := by
  have := h.1
  obtain ⟨F, ⟨t⟩⟩ := exists_extension_of_isLocalizationAt (isLocalizationAt_mem_of_isLocalization h)
    Φ hΦ
  exact ⟨(t.app x).symm ≪≫
    @asIso _ _ _ _ _ (isIso_homEquiv_of_isInvertibleEdge (IsInvertibleEdge.map he F)) ≪≫ t.app y⟩

namespace InftyCat

/-- The components of the space of objects of an ∞-category. -/
def components : InftyCat.{u} ⥤ Type u where
  obj C := π₀ C.objects
  map F := ↾(mapπ₀ ((F.app 0).app (op (zeroIndex 0))))
  map_id C := SSet.π₀Functor.map_id C.objects
  map_comp F G := SSet.π₀Functor.map_comp ((F.app 0).app (op (zeroIndex 0)))
    ((G.app 0).app (op (zeroIndex 0)))

/-- **Equivalent ∞-categories have the same components.** -/
theorem nonempty_equiv_π₀ {D : SSet.{u + 1}} {L : nerve InftyCat.{u} ⟶ D}
    (h : IsLocalization L {e | weakEquivalences e.hom}) {A B : InftyCat.{u}}
    {e : Edge (L.app _ (nerveEquiv.symm A)) (L.app _ (nerveEquiv.symm B))}
    (he : IsInvertibleEdge e) : Nonempty (π₀ A.objects ≃ π₀ B.objects) := by
  have hΦ : weakEquivalences.IsInvertedBy
      (components.{u} ⋙ (AsSmall.up : Type u ⥤ AsSmall.{u + 1} (Type u))) := fun _ _ F hF => by
    have : IsIso (components.map F) := (isIso_iff_bijective _).2 (hF 0 _).bijective_mapπ₀
    exact inferInstanceAs (IsIso (AsSmall.up.map (components.map F)))
  obtain ⟨i⟩ := nonempty_iso_of_isInvertibleEdge (W := weakEquivalences) h _ hΦ he
  exact ⟨(AsSmall.down.mapIso i).toEquiv⟩

end InftyCat

end ComplementaryLemmas
