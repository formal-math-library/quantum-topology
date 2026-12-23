/-
The exponential of zero and the restriction of one.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Product

/-!
# The unit of the algebra of formal functionals

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.exp_zero`: it is the exponential of zero.
* `FieldTheoryResults.BVBFV.IntervalWitness.comap_one`: restriction along a graded linear map keeps it.
-/

noncomputable section

open BVBFV

namespace FieldTheoryResults.BVBFV.IntervalWitness

variable {W W' : GradedSpace.{0}}

/-- The exponential of zero is one. -/
theorem exp_zero : exp (0 : List W.Point → StateRing) = one := by
  funext l
  rw [exp, Finset.sum_eq_single 0 (fun m _ hm => ?_) (by simp)]
  · simp [pow]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [pow, mul, ite_self]

/-- Restricting one gives one. -/
theorem comap_one {R : Type*} [CommRing R] (L : GradedMap W' W 0) :
    comap L (one : List W.Point → R) = one := by
  funext l
  cases l with
  | nil => simp [comap, GradedMap.choices, one]
  | cons x l =>
    simp only [comap, GradedMap.choices, List.map_flatMap, List.map_map]
    refine (List.sum_eq_zero fun v hv => ?_).trans (by simp [one])
    obtain ⟨y, -, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hv
    simp [one]

end FieldTheoryResults.BVBFV.IntervalWitness

end
