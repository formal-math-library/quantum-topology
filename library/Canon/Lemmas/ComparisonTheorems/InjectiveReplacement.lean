import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement.Extension
import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement.Retraction
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Injectively fibrant replacements

Every diagram `Z` of simplicial sets on a small category has a trivial cofibration, for the
injective model structure, to an injectively fibrant diagram: replace `Z` object by object by Kan
complexes, naturally in the object, and take the diagram of prism families into the result.

## Main results

* `ComparisonTheorems.InjectiveReplacement.exists_injectiveFibrations`: the replacement.
-/

universe u

open CategoryTheory Limits MorphismProperty

namespace ComparisonTheorems.InjectiveReplacement

variable {J : Type u} [SmallCategory J]

/-- An anodyne extension is a monomorphism. -/
theorem mono_of_anodyneExtensions {X Y : SSet.{u}} {i : X ⟶ Y} (hi : SSet.anodyneExtensions i) :
    Mono i := by
  have h : SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
    rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape, retracts_le_iff]
    refine (transfiniteCompositionsOfShape_monotone ℕ ?_).trans
      (transfiniteCompositionsOfShape_le _ ℕ)
    rw [pushouts_le_iff, coproducts_le_iff]
    exact SSet.modelCategoryQuillen.J_le_monomorphisms
  exact h i hi

/-- **Every diagram of simplicial sets on a small category has an injectively fibrant replacement**:
there is a map `q : Z ⟶ R` that is a monomorphism and a weak equivalence at every object, with `R`
injectively fibrant. -/
theorem exists_injectiveFibrations (Z : J ⥤ SSet.{u}) :
    ∃ (R : J ⥤ SSet.{u}) (q : Z ⟶ R),
      SimplicialPresheaf.injectiveCofibrations J q ∧
      SimplicialPresheaf.injectiveWeakEquivalences J q ∧
      SimplicialPresheaf.injectiveFibrations J (terminal.from R) := by
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  refine ⟨replacement (Z ⋙ K), Functor.whiskerLeft Z η ≫ unit (Z ⋙ K), fun j => ?_, fun j => ?_,
    injectiveFibrations_replacement fun j => hK _⟩
  · have := mono_of_anodyneExtensions (hη (Z.obj j))
    have : Mono ((unit (Z ⋙ K)).app j ≫ eval j) := by
      rw [unit_eval]
      infer_instance
    have := mono_of_mono ((unit (Z ⋙ K)).app j) (eval j)
    exact mono_comp (η.app (Z.obj j)) ((unit (Z ⋙ K)).app j)
  · exact (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
      ((HigherCat.IsWeakEquivalence.of_anodyneExtensions (hη (Z.obj j))).comp
        (isWeakEquivalence_unit_app (Z ⋙ K) j))

end ComparisonTheorems.InjectiveReplacement
