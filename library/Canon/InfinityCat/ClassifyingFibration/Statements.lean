import Canon.HigherCat.WeakEquivalence
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.ConeLeg
import Canon.InfinityCat.Localization

/-!
# Limits and colimits of infinity-categories
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite CartesianMonoidalCategory SSet

namespace InfinityCat

/-- `Cat∞` and `Spaces` have all small limits and colimits.  For a diagram `p` of small
infinity-categories on a small simplicial set `K`, some coCartesian fibration is classified by
`p`; for every such fibration `q : X ⟶ K`, the limit of `p` is equivalent to the
infinity-category of coCartesian sections of `q`, the projections being the evaluations at the
vertices, and the colimit receives from `X` a map that is a localisation at the coCartesian
edges and restricts on each value to the structure map.  For a diagram of spaces the same holds
with left fibrations, all sections, and a weak homotopy equivalence from the total simplicial
set.

Catalogue: qt-thm-w-gl-limits-and-colimits-of-categories
Convention: the localisation is tested against the infinity-categories of every universe containing the small one, after lifting the map to that universe; a section of coCartesian edges over the identity is written as a family over a point.
First proved or stated (we believe): Lurie (2009), Higher Topos Theory. -/
theorem catInfty_limits_and_colimits :
    (∀ (K : SSet.{u}) (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}),
      Nonempty (DiagramLimit p) ∧ Nonempty (DiagramColimit p) ∧
      (∃ (X : SSet.{u}) (q : X ⟶ K) (e : catElements p ⟶ X), IsClassifyingEquivalence p q e) ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K) (e : catElements p ⟶ X), IsClassifyingEquivalence p q e →
        (∀ c : DiagramLimit p,
          ∃ θ : (CatInfty.obj c.apex).obj ⟶
              (coCartesianSections q (fst K (Δ[0] : SSet.{u})) : SSet.{u}),
            IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver q
                (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k)
                ((CatInfty.functor (c.leg ⟨k⟩)).hom ≫ catElements.inclusion p k ≫ e)) ∧
        (∀ c : DiagramColimit p,
          ∃ i : X ⟶ (CatInfty.obj c.apex).obj,
            IsLocalization (SSet.uliftFunctor.{v, u}.map i)
              {f | IsCoCartesianEdge q f.down} ∧
            ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver
                (stdSimplex.isTerminalObj₀.from (CatInfty.obj c.apex).obj)
                (catElements.inclusion p k ≫ e ≫ i) (CatInfty.functor (c.leg ⟨k⟩)).hom)) ∧
    (∀ (K : SSet.{u}) (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}),
      Nonempty (DiagramLimit p) ∧ Nonempty (DiagramColimit p) ∧
      (∃ (X : SSet.{u}) (q : X ⟶ K) (e : spaceElements p ⟶ X),
        IsClassifyingEquivalenceOfSpaces p q e) ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K) (e : spaceElements p ⟶ X),
        IsClassifyingEquivalenceOfSpaces p q e →
        (∀ c : DiagramLimit p,
          ∃ θ : Spaces.space c.apex ⟶ (sectionSpace q : SSet.{u}),
            IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver q (θ ≫ sectionSpace.eval q k)
                (Spaces.map (c.leg ⟨k⟩) ≫ spaceElements.inclusion p k ≫ e)) ∧
        (∀ c : DiagramColimit p,
          ∃ i : X ⟶ Spaces.space c.apex,
            HigherCat.IsWeakEquivalence i ∧
            ∀ k : K _⦋0⦌,
              AreNaturallyEquivalentOver
                (stdSimplex.isTerminalObj₀.from (Spaces.space c.apex))
                (spaceElements.inclusion p k ≫ e ≫ i) (Spaces.map (c.leg ⟨k⟩)))) :=
  sorry

end InfinityCat
