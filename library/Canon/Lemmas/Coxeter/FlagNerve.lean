import Canon.Lemmas.Coxeter.ArtinKPiOne.FCType
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Triangle

/-!
# FC type and flag complexes

The sets of generators that generate a finite subgroup of a Coxeter group form a simplicial complex,
the nerve. A Coxeter matrix is of FC type exactly when the nerve is a flag complex, which gives the
type its name.
-/

namespace CoxeterMatrix

variable {B : Type*} [Finite B] (M : CoxeterMatrix B)

/-- Two generators generate a finite subgroup exactly when their entry is finite. -/
theorem finite_parabolicSubgroup_pair_iff {s t : B} :
    Finite (M.toCoxeterSystem.parabolicSubgroup {s, t}) ↔ M s t ≠ 0 := by
  classical
  let := Fintype.ofFinite B
  exact ⟨fun h => M.entry_ne_zero_of_finite h (by simp) (by simp),
    fun h => M.finite_parabolicSubgroup_pair h⟩

/-- A Coxeter matrix is of FC type exactly when the **nerve is a flag complex**: a set of generators
generates a finite subgroup as soon as every two of its elements do. -/
theorem isOfFCType_iff_flag :
    M.IsOfFCType ↔ ∀ T : Set B,
      (∀ s ∈ T, ∀ t ∈ T, Finite (M.toCoxeterSystem.parabolicSubgroup {s, t})) →
        Finite (M.toCoxeterSystem.parabolicSubgroup T) := by
  simp only [finite_parabolicSubgroup_pair_iff, IsOfFCType]

end CoxeterMatrix
