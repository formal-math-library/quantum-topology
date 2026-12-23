import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityFoundations.Yoneda
import Canon.SatakeTheory.CardinalIndCompletion

/-!
# The Ind-completion of a small infinity-category

For a regular cardinal `κ`, `Ind_κ(C)` is the smallest full subcategory of the presheaves on `C`
that contains the representable ones and is closed under small `κ`-filtered colimits.  It is the
free completion of `C` under small `κ`-filtered colimits, and it is recognised by compactness and
generation.  For `κ = ℵ₀` it is `Ind(C)`, which consists of the left exact presheaves when `C` has
finite colimits.
-/

universe v w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Cardinal SSet SatakeTheory

namespace InfinityFoundations

/-- The universal property, recognition and description of `Ind(C)`, the first two for `Ind_κ(C)`
with any regular cardinal `κ`.  A small infinity-category `C` has a Yoneda embedding.  Each Yoneda
embedding `j` takes values in `Ind_κ(C)`, and for every infinity-category `D` with small
`κ`-filtered colimits restriction along it is an equivalence from the functors `Ind_κ(C) ⟶ D`
preserving small `κ`-filtered colimits to all functors `C ⟶ D`.  Such a functor `F` that extends
`f : C ⟶ D`, up to natural equivalence, is an equivalence exactly when `f` is fully faithful, has
`κ`-compact values, and these generate `D` under small `κ`-filtered colimits.  If `C` has finite
colimits, `Ind(C) = Ind_ℵ₀(C)` is the full subcategory of presheaves preserving finite limits.

Catalogue: qt-thm-w-gl-ind-completion
Convention: small is w-small levels; C lies in the universe of Spaces; D ranges over the infinity-categories of every universe containing that one, to which C and Ind(C) are lifted. A Yoneda embedding is characterised, so its existence is part of the claim.
First proved or stated (we believe): Grothendieck, Verdier (1972); Lurie (2009), Higher Topos Theory (∞-categories). -/
theorem indCategory_universalProperty (C : SSet.{w + 1}) [Quasicategory C]
    (hC : ∀ n, Small.{w} (C.obj n)) :
    (∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j) ∧
      (∀ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (j : C ⟶ presheaves.{w} C), IsYonedaEmbedding j →
        ∃ j' : C ⟶ (indCategory C κ hκ : SSet.{w + 1}), j' ≫ (indCategory C κ hκ).ι = j ∧
          ∀ (D : SSet.{max (w + 1) v}) [Quasicategory D], HasCardinalFilteredColimits κ D →
            InfinityCat.IsEquivalence
              ((cardinalContinuousFunctors κ
                  (SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1})) D).ι ≫
                (pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D) ∧
            ∀ (f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D)
              (F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D),
              IsCardinalContinuous κ F →
                InfinityCat.AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from D)
                  (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F) f →
                (InfinityCat.IsEquivalence F ↔ IsCardinalIndCompletion κ f)) ∧
      (HasFiniteColimits C → indCategory C ℵ₀ isRegular_aleph0 =
        InfinityCat.fullSubcomplex (presheaves.{w} C)
          {X | IsLeftExact (homOfVertex (C := C.op) (D := infinityCategoryOfSpaces.{w}) X)}) :=
  sorry

end InfinityFoundations
