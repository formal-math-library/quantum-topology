import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Limits over an index with an initial object

The limit of a family of infinity-categories over an index with an initial object is the member of
the family there.

## Main results

* `ComplementaryLemmas.SheafTheory.exists_isEquivalence_eval_of_isStronglyInitial`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.SheafTheory

variable {K X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- The coCartesian sections over an index with a strongly initial vertex are given by their values
there. -/
theorem exists_isEquivalence_eval_of_isStronglyInitial (hq : IsCoCartesianFibration q) (M : K ⟶ S)
    {v : K _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ ev : (coCartesianSections q (fst K (Δ[0] : SSet.{u}) ≫ M) : SSet.{u}) ⟶ fibre q (M.app _ v),
      IsEquivalence ev ∧ ev ≫ (fibre q (M.app _ v)).ι = coCartesianSectionsEval q _ v := by
  have := hq.1
  have hg : lift (SSet.const v) (𝟙 (Δ[0] : SSet.{u})) ≫ fst K Δ[0] ≫ M =
      SSet.const (M.app _ v) := by
    rw [lift_fst_assoc, SSet.const_comp]
  obtain ⟨ev, -, hev, h⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hv
    (hg ▸ isPullback_fibre_const q (M.app _ v))
  have := quasicategory_fibre q (M.app _ v)
  have := quasicategory_of_trivialFibrations h
  exact ⟨ev, isEquivalence_of_trivialFibration _ fun n =>
    h _ (MorphismProperty.monomorphisms.infer_property _), hev⟩

end ComplementaryLemmas.SheafTheory
