import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedNerve

/-!
# Tests of the infinity-category of a category with a class of equivalences

The chosen morphisms become equivalences, every object comes from the category, and the result is
determined up to equivalence. Nothing happens if all chosen morphisms are isomorphisms. Objects that
a functor inverting the chosen morphisms tells apart stay different: the two objects of `{0 < 1}`
become equivalent if the arrow between them is chosen, and not otherwise.
-/

namespace ComplementaryLemmas

namespace LocalizedNerveSanity

open CategoryTheory InfinityCat Simplicial SSet

universe v

variable {C D : Type v} [Category.{v} C] [Category.{v} D] (W : MorphismProperty C)

/-- A chosen morphism becomes an equivalence. -/
theorem isInvertibleEdge_of_mem {X Y : C} (f : X ⟶ Y) (hf : W f) :
    IsInvertibleEdge ((nerve.edgeMk f).map (toLocalizedNerve W)) :=
  isInvertibleEdge_toLocalizedNerve f hf

/-- Every object is equivalent to an object of the category. -/
theorem exists_object (x : (localizedNerve W) _⦋0⦌) :
    ∃ (X : C) (e : Edge ((toLocalizedNerve W).app _ (nerveEquiv.symm X)) x), IsInvertibleEdge e :=
  exists_isInvertibleEdge_localizedNerve x

/-- Every localisation of the nerve at the chosen morphisms is equivalent to this one. -/
theorem exists_isEquivalence {E : SSet.{v}} {L : nerve C ⟶ E}
    (hL : IsLocalization L {e | W (e : ComposableArrows C 1).hom}) :
    ∃ F : localizedNerve W ⟶ E,
      IsEquivalence F ∧ AreNaturallyEquivalent (toLocalizedNerve W ≫ F) L :=
  LocalizationSanity.exists_isEquivalence_of_isLocalization (isLocalization_toLocalizedNerve W) hL

/-- If all chosen morphisms are isomorphisms, the result is the nerve of the category. -/
theorem isEquivalence_toLocalizedNerve (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → IsIso f) :
    IsEquivalence (toLocalizedNerve W) := by
  refine LocalizationSanity.isEquivalence_of_isLocalization_invertible (fun e he => ?_)
    (isLocalization_toLocalizedNerve W)
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso f := hW f he
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

/-- If the arrow of `{0 < 1}` is chosen, the two objects become equivalent. -/
theorem exists_isInvertibleEdge_top :
    ∃ e : Edge ((toLocalizedNerve (⊤ : MorphismProperty (Fin 2))).app _ (nerveEquiv.symm 0))
      ((toLocalizedNerve ⊤).app _ (nerveEquiv.symm 1)), IsInvertibleEdge e :=
  ⟨_, isInvertibleEdge_toLocalizedNerve (homOfLE (zero_le_one' (Fin 2))) trivial⟩

/-- If nothing is chosen, the two objects of `{0 < 1}` stay different. -/
theorem not_isInvertibleEdge_bot
    (e : Edge ((toLocalizedNerve (⊥ : MorphismProperty (Fin 2))).app _ (nerveEquiv.symm 0))
      ((toLocalizedNerve ⊥).app _ (nerveEquiv.symm 1))) : ¬ IsInvertibleEdge e := by
  intro he
  obtain ⟨i⟩ := nonempty_iso_of_localizedNerve (𝟭 (Fin 2)) (fun _ _ _ h => h.elim) he
  exact absurd (leOfHom i.inv) (by decide)

end LocalizedNerveSanity

end ComplementaryLemmas
