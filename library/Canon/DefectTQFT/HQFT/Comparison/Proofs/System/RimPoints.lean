/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.System
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# The middles on the free faces lie on the rim

The whole of a free face lies on the closed set of the free faces.

## Main results

* `FieldTheoryResults.RimSystem.faceMapping_mem`: a free face lies on the rim.
-/

open Function Set

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} (hB : IsClosed B)

include hB

/-- **A free face lies on the rim**, with its edges. -/
theorem faceMapping_mem {a : Fin T.card × Fin 4} (ha : T.mate a = none)
    (w : stdSimplex ℝ (Fin 3)) : Orbifold.faceMapping T a w ∈ B := by
  have hpre : IsClosed (Orbifold.faceMapping T a ⁻¹' B) :=
    hB.preimage ((T.cell a.1).continuous.comp (stdSimplex.continuous_map _))
  refine hpre.closure_subset_iff.2 ?_ (OpenBook.Layering.dense_pos_simplex w)
  intro q hq
  refine (T.mem_boundary _ _ (Finset.card_le_one.2 fun i hi j hj => ?_)).2
    ⟨a.2, stdSimplex.map_succAbove_apply_self _ _, ha⟩
  have only : ∀ i, stdSimplex.map a.2.succAbove q i = 0 → i = a.2 := fun i h => by
    by_contra hne
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    exact (hq l).ne' ((stdSimplex.map_succAbove_apply _ _ l).symm.trans h)
  exact (only i (Finset.mem_filter.1 hi).2).trans (only j (Finset.mem_filter.1 hj).2).symm

end FieldTheoryResults.RimSystem

end
