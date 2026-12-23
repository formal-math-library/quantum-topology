import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# The infinity-category of a category with a class of equivalences

Making the morphisms of a class `W` of an ordinary category `C` invertible gives an
infinity-category, the localisation of the nerve of `C`. It exists and is determined up to
equivalence; one is chosen here.

## Main definitions

* `ComplementaryLemmas.localizedNerve W`: the infinity-category in which the morphisms of `W` are
  invertible.
* `ComplementaryLemmas.toLocalizedNerve W`: the map from the nerve of `C`.

## Main results

* `ComplementaryLemmas.isLocalization_toLocalizedNerve`: it is the localisation at `W`.
-/

universe v u

open CategoryTheory InfinityCat Simplicial

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C]

private theorem exists_isLocalization_edges (W : MorphismProperty C) :
    ∃ (D : SSet.{max u v}) (L : nerve C ⟶ D),
      IsLocalization L {e | W (e : ComposableArrows C 1).hom} := by
  obtain ⟨D, L, hD, hL⟩ := exists_isLocalizationAt (X := nerve C)
    (· ∈ {e | W (e : ComposableArrows C 1).hom})
  exact ⟨D, L, isLocalization_of_isLocalizationAt_mem hL⟩

/-- The infinity-category obtained from the category `C` by making the morphisms in `W` invertible.

See more: lurie-ha p.108
Convention: the localisation of the nerve of `C`, chosen; it is unique up to equivalence. -/
noncomputable def localizedNerve (W : MorphismProperty C) : SSet.{max u v} :=
  (exists_isLocalization_edges W).choose

/-- The map from the nerve of `C` that makes the morphisms in `W` invertible. -/
noncomputable def toLocalizedNerve (W : MorphismProperty C) : nerve C ⟶ localizedNerve W :=
  (exists_isLocalization_edges W).choose_spec.choose

theorem isLocalization_toLocalizedNerve (W : MorphismProperty C) :
    IsLocalization (toLocalizedNerve W) {e | W (e : ComposableArrows C 1).hom} :=
  (exists_isLocalization_edges W).choose_spec.choose_spec

end ComplementaryLemmas
