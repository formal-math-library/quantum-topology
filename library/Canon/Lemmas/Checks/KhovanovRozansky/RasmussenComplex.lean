/-
Rasmussen's filtered complex of a closed braid, by its differential and its filtration.
-/
import Canon.KhovanovRozansky.Rasmussen.FilteredComplex

/-!
# Rasmussen's complex `C(n, D)`

The complex is the homology of `d₊` with the map that `d₋ + d_v` induces.  An element of it lies in
a step of the filtration when it is the class of a cycle of `d₊` that lies there.

## Main results

* `Checks.RasmussenComplex.filteredComplex_apply`: the differential and the filtration of `C(n, D)`.
-/

open KhovanovRozansky KhovanovRozansky.Rasmussen

namespace Checks.RasmussenComplex

/-- **Rasmussen's complex** `C(n, D)` of a closed braid: the differential is induced by `d₋ + d_v`,
and the filtration is that of the cycles of `d₊` and has finite length. -/
theorem filteredComplex_apply (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    IsInducedDifferential n w (filteredComplex n w).differential ∧
      (∀ (i j p : ℤ) (y : homologyPlus n w), y ∈ (filteredComplex n w).piece (i, j) p ↔
        ∃ z : LinearMap.ker (dPlusPoly n w), z.1 ∈ cubePiece n w i j p ∧
          Submodule.Quotient.mk z = y) ∧
      (filteredComplex n w).HasFiniteLength := by
  obtain ⟨p, q, h⟩ := filtration_finiteLength n w
  exact ⟨isInducedDifferential_differential n w, mem_filtration_iff n w, p, q, fun i => h i.1 i.2⟩

end Checks.RasmussenComplex
