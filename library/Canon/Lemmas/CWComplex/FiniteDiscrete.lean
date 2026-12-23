/-
Finite discrete spaces are finite CW complexes.
-/
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Finite discrete spaces as CW complexes

A discrete space is a CW complex whose cells are its points, all of dimension zero.  When the
space is finite, this CW complex is finite.
-/

namespace Topology.CWComplex

/-- A finite discrete space has the structure of a finite CW complex: its points are cells of
dimension zero, and there are no other cells. -/
theorem exists_finite_of_finite_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [_root_.Finite X] :
    ∃ _ : Topology.CWComplex (Set.univ : Set X),
      Topology.RelCWComplex.Finite (Set.univ : Set X) := by
  refine ⟨Topology.CWComplex.ofDiscreteTopology, ?_⟩
  let _ : Topology.CWComplex (Set.univ : Set X) := Topology.CWComplex.ofDiscreteTopology
  apply Topology.RelCWComplex.finite_of_finite_cells
  let f : ((n : ℕ) × Topology.RelCWComplex.cell (Set.univ : Set X) n) → (Set.univ : Set X) :=
    fun c => match c with
      | ⟨0, x⟩ => x
      | ⟨_ + 1, x⟩ => PEmpty.elim x
  refine _root_.Finite.of_injective f ?_
  rintro ⟨_ | n, x⟩ ⟨_ | m, y⟩ h
  · cases h
    rfl
  · exact PEmpty.elim y
  · exact PEmpty.elim x
  · exact PEmpty.elim x

end Topology.CWComplex
