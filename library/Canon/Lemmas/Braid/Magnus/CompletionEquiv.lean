/-
The completed group algebra of pure braids and completed horizontal chord diagrams.
-/
import Canon.Lemmas.Braid.UniversalVassiliev

/-!
# Limits of coherent sequences under a universal Vassiliev invariant

A sequence of elements of the group algebra of pure braids that is coherent modulo the powers of
the augmentation ideal has, through a universal Vassiliev invariant, exactly one limit among the
series of horizontal chord diagrams.

## Main results

* `Braid.IsUniversalVassiliev.existsUnique_limit`.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

namespace Braid.IsUniversalVassiliev

variable {k : Type*} [CommRing k] {m : ℕ}
  {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}

/-- Two elements congruent modulo a power of the augmentation ideal have values that agree below
that degree. -/
theorem component_lin_eq_of_sub_mem (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x y : MonoidAlgebra k ↥(PureBraidGroup m)} (h : x - y ∈ augPow k ↥(PureBraidGroup m) n)
    {d : ℕ} (hd : d < n) :
    component (HorizontalAlgebra.gradedPart k m) d (lin k Z x) =
      component (HorizontalAlgebra.gradedPart k m) d (lin k Z y) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact mem_degreeGE.1 (hZ.lin_mem_degreeGE h) d hd

/-- A coherent sequence in the group algebra has exactly one limit among the series of chord
diagrams. -/
theorem existsUnique_limit (hZ : IsUniversalVassiliev Z)
    (x : ℕ → MonoidAlgebra k ↥(PureBraidGroup m))
    (hx : ∀ n, x (n + 1) - x n ∈ augPow k ↥(PureBraidGroup m) n) :
    ∃! y, ∀ n, lin k Z (x n) - y ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n := by
  have key : ∀ d a, component (HorizontalAlgebra.gradedPart k m) d (lin k Z (x (d + 1 + a))) =
      component (HorizontalAlgebra.gradedPart k m) d (lin k Z (x (d + 1))) := by
    intro d a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [← add_assoc, hZ.component_lin_eq_of_sub_mem (hx (d + 1 + a)) (by omega), ih]
  refine ⟨GradedCompletion.mk (HorizontalAlgebra.gradedPart k m) fun d =>
      ⟨_, component_mem d (lin k Z (x (d + 1)))⟩, fun n => mem_degreeGE.2 fun d hd => ?_,
    fun y hy => GradedCompletion.ext fun d => ?_⟩
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hd)
    rw [map_sub, component_mk, sub_eq_zero]
    exact key d a
  · rw [component_mk]
    have h := mem_degreeGE.1 (hy (d + 1)) d (Nat.lt_succ_self d)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm

end Braid.IsUniversalVassiliev
