import Canon.Models.FurtherNotions.RealizationWeakEquivalence
import Canon.Models.WeakEquivalence.Pairs

/-!
# Weak equivalences from lifts of simplices

Let every simplex of the target of a map of spaces, with a lift of its boundary, have a lift up to a
homotopy relative to the boundary.  A map factors as a homotopy equivalence into its mapping path
space followed by a fibration, and the singular complex of the latter lifts against the boundaries
of all simplices.  So the singular complex of the map is a weak equivalence.

## Main results

* `CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_help`
-/

universe u

open CategoryTheory HigherCat WeakEquivalence

namespace CobordismProgram.Realization

variable {S T : TopCat.{u}} {f : S ⟶ T}

/-- **Lifts of simplices** relative to the boundary, up to homotopy, give a weak equivalence of
singular complexes. -/
theorem isWeakEquivalence_toSSet_map_of_help
    (hf : ∀ n, Help f.hom (Simplex n) (simplexBoundary n)) :
    IsWeakEquivalence (TopCat.toSSet.map f) :=
  isWeakEquivalence_toSSet_map_of_helpHomotopy fun n ↦ by
    obtain ⟨e, he⟩ := exists_simplex_homeomorph_ball n
    refine .of_homeomorph e he (Help.helpHomotopy_ball (.of_homeomorph e.symm (fun x ↦ ?_) (hf n)))
    rw [he, e.apply_symm_apply]

end CobordismProgram.Realization
