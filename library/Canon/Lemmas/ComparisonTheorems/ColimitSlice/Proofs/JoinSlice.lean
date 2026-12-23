import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.LeftFibration
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.SliceUnderIso
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# The slice under a diagram in a quasicategory

For a diagram `p : K ⟶ C` in a quasicategory the projection of the slice `C_{p/}` to `C` is a left
fibration, so the slice is a quasicategory.  Its mapping spaces are Kan complexes, so the vertices
with weakly contractible mapping spaces, the colimits of `p`, are the strongly initial ones.

See more: Lurie, *Higher topos theory*, Proposition 1.2.9.3, Corollaries 1.2.12.5 and 2.1.2.2.

## Main results

* `ComparisonTheorems.ColimitSlice.leftFibrations_apexMap`: the projection is a left fibration.
* `ComparisonTheorems.ColimitSlice.quasicategory_sliceUnder`: the slice is a quasicategory.
* `ComparisonTheorems.ColimitSlice.isColimitVertex_iff_isStronglyInitial`: colimits as strongly initial
  vertices.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace ComparisonTheorems.ColimitSlice

variable {K C : SSet.{u}} [Quasicategory C]

/-- **The projection of the slice under a diagram in a quasicategory is a left fibration.** -/
theorem leftFibrations_apexMap (p : K ⟶ C) : leftFibrations (sliceUnder.apexMap p) := by
  have := isIso_toSlim p
  rw [← toSlim_comp_collapseMap_comp_forget]
  exact (MorphismProperty.cancel_left_of_respectsIso leftHornInclusions.rlp _ _).2
    (leftFibrations_collapseMap_forget p)

/-- The slice under a diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_sliceUnder (p : K ⟶ C) : Quasicategory (sliceUnder p) :=
  have := (leftFibrations_apexMap p).innerFibration
  quasicategory_of_innerFibration (sliceUnder.apexMap p)

/-- **A vertex of the slice under a diagram in a quasicategory is a colimit of the diagram exactly
when it is strongly initial.** -/
theorem isColimitVertex_iff_isStronglyInitial {p : K ⟶ C} (c : (sliceUnder p) _⦋0⦌) :
    IsColimitVertex c ↔ IsStronglyInitial c := by
  have := quasicategory_sliceUnder p
  refine ⟨fun h ↦ isStronglyInitial_of_isHomInitial fun d ↦ ?_, fun h d ↦ ?_⟩
  · have := kanComplex_homSpace_of_quasicategory c d
    exact trivialFibrations_toUnit_of_isWeakEquivalence (h d)
  · exact isWeakEquivalence_of_trivialFibrations (h.isHomInitial d)

end ComparisonTheorems.ColimitSlice
