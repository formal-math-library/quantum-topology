import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Mathlib.Topology.MetricSpace.ProperSpace.Real

universe u

namespace TopCat

open CategoryTheory

/-- Not the library's main version. The spaces admitting the structure of a finite CW complex.

Not the class in the source: Ayala–Francis §1 take the spaces homotopy equivalent to a finite
CW complex. -/
def finiteCWOld : ObjectProperty TopCat.{u} := fun X =>
  ∃ h : Topology.CWComplex (Set.univ : Set X), letI := h;
    Topology.RelCWComplex.Finite (Set.univ : Set X)

/-- `ℝ` is not a finite CW complex (it is not compact). Catches a definition that drops
finiteness (`ℝ` is an infinite CW complex). -/
theorem not_finiteCW_real_old : ¬ finiteCWOld.{0} (TopCat.of ℝ) := by
  rintro ⟨h, hf⟩
  have := Topology.RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set ℝ)) (D := ∅)
  apply noncompact_univ ℝ
  rw [← Topology.CWComplex.union (C := (Set.univ : Set ℝ)), Set.iUnion_sigma']
  exact isCompact_iUnion fun _ => Topology.RelCWComplex.isCompact_closedCell

end TopCat
