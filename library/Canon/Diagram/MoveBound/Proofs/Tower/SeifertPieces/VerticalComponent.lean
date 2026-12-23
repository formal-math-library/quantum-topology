/-
The boundary circles of a class that kills the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Mathlib.Algebra.BigOperators.Fin

/-!
# Classes that kill the fibre

A class of a bordered Seifert group with planar base that kills the fibre kills the cone classes,
so it adds up to zero over the boundary circles.

## Main results

* `LowDimensionalTopology.SeifertBordered.sum_periph_eq_zero`: the boundary circles add up to zero.
-/

open Multiplicative NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- A class that kills the fibre adds up to zero over the boundary circles. -/
theorem sum_periph_eq_zero (hα : ∀ i, α i ≠ 0) {φ : BorderedGroup true 0 n α β →* Multiplicative ℤ}
    (hφ : φ fibre = 1) : ∑ j, (φ (periph j)).toAdd = 0 := by
  set c : Fin (r + n) → BorderedGroup true 0 n α β := fun k => PresentedGroup.of (some (cone k))
  have hcone : ∀ i, (φ (c (Fin.castAdd n i))).toAdd = 0 := fun i => by
    have h := congrArg φ (PresentedGroup.one_of_mem (rels := borderedRels true 0 n α β)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    simp only [map_mul, map_pow, map_zpow, fibreGen, map_one] at h
    have h' := congrArg toAdd h
    rw [show PresentedGroup.mk (borderedRels true 0 n α β) (FreeGroup.of none) = fibre from rfl,
      hφ, one_zpow, mul_one, toAdd_pow, toAdd_one] at h'
    exact (smul_eq_zero.1 h').resolve_left (hα i)
  have hbase : ((List.finRange (r + n)).map c).prod = 1 := by
    have h := PresentedGroup.one_of_mem (rels := borderedRels true 0 n α β)
      (Or.inr (Set.mem_insert _ _))
    simpa [c, baseWord, surfaceWord, liftWord, map_list_prod, List.map_map, Function.comp_def,
      PresentedGroup.of] using h
  have h := congrArg (fun x => (φ x).toAdd) hbase
  simp only [map_list_prod, List.map_map, map_one, toAdd_one] at h
  rw [← List.ofFn_eq_map, List.prod_ofFn, toAdd_prod, Fin.sum_univ_add] at h
  simpa [hcone, c, periph, Function.comp_def] using h

end LowDimensionalTopology.SeifertBordered
