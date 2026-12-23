import Canon.HigherCat.DwyerKan.Witnesses.Discrete
import Canon.Lemmas.Checks.InfinityCat.Proofs.FullyFaithfulSegal
import Canon.Lemmas.FurtherTheory.ClassifyingSegalSpace
import Canon.Lemmas.InfinityCat.CoreEdges
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Classifying diagrams detect equivalences

The classifying diagram carries equivalences of quasicategories, and only equivalences, to weak
equivalences of simplicial spaces.

## Main result

* `InfinityCat.isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Checks.FullyFaithfulSegal

namespace InfinityCat

variable {C D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D]

/-- **Only equivalences become weak equivalences of classifying diagrams**: a functor of
quasicategories is an equivalence exactly when the map of classifying diagrams is a weak
equivalence in every degree. -/
theorem isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map (F : C ⟶ D) :
    IsEquivalence F ↔ ∀ K, HigherCat.IsWeakEquivalence ((classifyingSegalSpace.map F).app K) := by
  have kan (X : SSet.{u}) [SSet.Quasicategory X] := FurtherTheory.kanComplex_classifyingSegalSpace X
  refine ⟨fun h => FurtherTheory.isWeakEquivalence_classifyingSegalSpace_map h, fun h => ?_⟩
  refine isEquivalence_of_isFullyFaithful
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat F).2
      ((isFullyFaithful_classifyingSegalSpace_map_iff F).1
        (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kan C) (kan D) h).2)) fun d => ?_
  obtain ⟨y, rfl⟩ := objectOf_surjective d
  obtain ⟨c, hc⟩ := (h (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have := kan D (op (zeroIndex 1))
  obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq (hc.symm.trans (SSet.mapπ₀_mk _ _))
  refine ⟨objectOf x, ?_⟩
  rw [← objectOf_objMap]
  exact ⟨e.map ((classifyingSegalSpace.obj D).map (toZero _).op ≫ value D),
    (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_app_core (SSet.evalAt D _)
      (e.map ((classifyingSegalSpace.obj D).map (toZero _).op)).edge)⟩

end InfinityCat
