import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityFoundations.SmallColimits
import Canon.InfinityFoundations.Yoneda

/-!
# The Yoneda lemma and presheaves as a free cocompletion

For a small infinity-category the Yoneda embedding is fully faithful and evaluation at the
identities computes the maps out of representable presheaves.  For every small simplicial set,
presheaves on it are its free cocompletion.
-/

universe v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

namespace InfinityFoundations

/-- The Yoneda lemma and the universal property of presheaves.  A small infinity-category `C`
has a Yoneda embedding `j : C ⟶ P(C)`, and `P(C)` has all small colimits.  Every Yoneda
embedding `j` is fully faithful.  For every identification `χ` of the twisted arrows of `C`
with the left fibration of the functor adjoint to `j`, the Yoneda map is an equivalence over
`Cᵒᵖ × P(C)` from the maps `j c ⟶ G` to the values `G c`, natural in both.  For every
infinity-category `E` with all small colimits, restriction along `j` is an equivalence from the
colimit-preserving functors `P(C) ⟶ E` to all functors `C ⟶ E`.  More generally, a small
simplicial set `S` has a Yoneda embedding `y : S ⟶ P(S)`, `P(S)` has all small colimits, and
restriction along any such `y` is an equivalence from the colimit-preserving functors
`P(S) ⟶ E` to all maps `S ⟶ E`.

Catalogue: qt-thm-w-gl-yoneda-and-presheaves
Convention: small is w-small levels; C and S lie in the universe of Spaces; E ranges over the infinity-categories of every universe containing that one, to which C, S and their presheaves are lifted.
First proved or stated (we believe): Lurie (2009), Higher Topos Theory. -/
theorem yoneda_and_presheaves :
    (∀ (C : SSet.{w + 1}) [Quasicategory C], (∀ n, Small.{w} (C.obj n)) →
      (∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j) ∧
        InfinityCat.HasSmallColimits.{w} (presheaves.{w} C) ∧
        ∀ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j →
          InfinityCat.IsFullyFaithful j ∧
          (∀ χ, InfinityCat.IsEquivalenceOver (twistedDiagonal C)
              (classifiedFibration.proj (adjointFunctor j)) χ →
            ∃ φ, IsYonedaMap j χ φ ∧
              InfinityCat.IsEquivalenceOver (mapsFromRepresentables.proj j)
                (classifiedFibration.proj (evaluation C)) φ) ∧
          ∀ E : SSet.{max (w + 1) v}, Quasicategory E → InfinityCat.HasSmallColimits.{w} E →
            InfinityCat.IsEquivalence
              ((InfinityCat.cocontinuousFunctors.{w}
                  (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C)) E).ι ≫
                (pre (SSet.uliftFunctor.{v, w + 1}.map j)).app E)) ∧
      ∀ S : SSet.{w + 1}, (∀ n, Small.{w} (S.obj n)) →
        (∃ y : S ⟶ presheaves.{w} S, IsSimplicialSetYonedaEmbedding y) ∧
          InfinityCat.HasSmallColimits.{w} (presheaves.{w} S) ∧
          ∀ y : S ⟶ presheaves.{w} S, IsSimplicialSetYonedaEmbedding y →
            ∀ E : SSet.{max (w + 1) v}, Quasicategory E → InfinityCat.HasSmallColimits.{w} E →
              InfinityCat.IsEquivalence
                ((InfinityCat.cocontinuousFunctors.{w}
                    (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} S)) E).ι ≫
                  (pre (SSet.uliftFunctor.{v, w + 1}.map y)).app E) :=
  sorry

end InfinityFoundations
