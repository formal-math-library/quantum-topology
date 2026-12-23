import Canon.InfinityCat.ClassifyingFibration.Statements
import Canon.Bridge.Proofs.InfinityCat.CatColimits.DiagramColimit
import Canon.Bridge.Proofs.InfinityCat.CatColimits.Universal
import Canon.Bridge.Proofs.InfinityCat.CatLimits.LimitFormula
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesDeduction
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas

/-!
# Proof of the formulas for limits and colimits of infinity-categories

A diagram of infinity-categories has as limit the infinity-category of its cones, which are the
coCartesian sections of its elements, and as colimit the localisation of its elements at the
coCartesian edges; both descriptions carry over to every fibration that the diagram classifies,
and diagrams of spaces are the diagrams whose values are Kan complexes.
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite CartesianMonoidalCategory SSet

namespace InfinityCat

/-- The formulas for diagrams of infinity-categories. -/
theorem catInfty_formulas (K : SSet.{u})
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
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
                (catElements.inclusion p k ≫ e ≫ i) (CatInfty.functor (c.leg ⟨k⟩)).hom) := by
  have hp := isCoCartesianFibration_catElementsProj p
  obtain ⟨c₀, i₀, hi₀, hleg⟩ := exists_diagramColimit_of_localization.{v, u} p
    fun T i hi hl => isColimitCocone_mapCocone p i hi hl
  exact ⟨⟨CatLimits.universalLimit p⟩, ⟨c₀⟩,
    ⟨_, _, _, CatTransfer.isClassifyingEquivalence_catElements hp⟩, fun X q e he =>
      ⟨fun c => CatLimits.exists_isEquivalence_sections p he c,
        fun c => CatTransfer.exists_colimit_formula hp hi₀ hleg he c⟩⟩

/-- **Limits and colimits of infinity-categories and of spaces.**

Route: Lurie, *Higher topos theory*, Corollaries 3.3.3.2 and 3.3.4.3: the limit
(`CatLimits.universalLimit`) is the infinity-category of cones, shown to be that of coCartesian
sections by induction on the simplices of the shape (`CatLimits.isEquivalence_coneSections`);
the colimit (`isColimitCocone_mapCocone`) is the localisation of the elements.  Corollaries 3.3.3.4
and 3.3.4.6 follow as the case of Kan complexes (`spaces_limits_and_colimits_of_catInfty`).
The elements of a diagram are a coCartesian fibration (`isCoCartesianFibration_catElementsProj`),
so every diagram classifies one.
The published proofs use straightening and marked model structures (Corollary 4.2.4.8 for
existence, Propositions 3.3.3.1 and 3.3.4.2 for the formulas); here both universal properties are
checked on simplices of the shape instead. -/
theorem catInfty_limits_and_colimits_proved :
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
  ⟨catInfty_formulas.{u, v}, spaces_limits_and_colimits_of_catInfty fun K p =>
    ⟨(catInfty_formulas.{u, u} K p).1, (catInfty_formulas.{u, u} K p).2.1,
      (catInfty_formulas.{u, u} K p).2.2.2⟩⟩

end InfinityCat
