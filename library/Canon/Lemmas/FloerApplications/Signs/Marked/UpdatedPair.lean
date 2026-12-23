/-
The points of a tuple with one entry replaced.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain

/-!
# Tuples with one entry replaced

The points of a tuple after one entry is replaced, with a second entry in view.

## Main results

* `FarFloer.Signs.points_mk_update_pair`: the points.
-/

open Function FloerAnalysis HeegaardFloer SymmetricProductSpace

noncomputable section

namespace FarFloer.Signs

/-- The points of a tuple with one entry replaced, with a second one in view. -/
theorem points_mk_update_pair {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)
    {i j : Fin n} (h : i ≠ j) (q : X) :
    points (mk (update p i q)) =
      q ::ₘ p j ::ₘ ((Finset.univ.erase i).erase j).val.map p := by
  rw [NICE.points_mk_update, Finset.erase_val (Finset.univ.erase i) j, ← Multiset.map_cons,
    Multiset.cons_erase (Finset.mem_def.1 (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩))]

end FarFloer.Signs

end
