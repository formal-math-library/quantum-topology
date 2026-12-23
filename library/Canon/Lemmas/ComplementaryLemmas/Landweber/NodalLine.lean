/-
A Landweber exact formal group without a coordinate.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.NoCoordinate
import Canon.Lemmas.ComplementaryLemmas.Landweber.NodalSections
import Canon.Lemmas.ComplementaryLemmas.Landweber.Twisted

/-!
# A Landweber exact formal group without a coordinate

The formal group of the line bundle `nodalSections` on a nodal cubic is Landweber exact, but has no
coordinate over the whole cubic.
-/

open CategoryTheory

namespace ComplementaryLemmas.Landweber

/-- A Landweber exact formal group need not have a coordinate over the whole base. -/
theorem isLandweberExactGroup_nodal :
    IsLandweberExactGroup (nilpotentHomFunctor (.of nodalFunctions) nodalSections) ∧
      ∀ F, ¬ HasCoordinateLaw (𝟙 (CommRingCat.of nodalFunctions))
        (nilpotentHomFunctor (.of nodalFunctions) nodalSections) F :=
  ⟨isLandweberExactGroup_nilpotentHomFunctor nodalFunctions nodalSections,
    fun _ h ↦ not_free_nodalSections (free_of_hasCoordinateLaw h)⟩

end ComplementaryLemmas.Landweber
