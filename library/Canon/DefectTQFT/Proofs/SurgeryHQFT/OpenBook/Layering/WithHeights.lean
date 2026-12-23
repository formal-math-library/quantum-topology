/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Heights

/-!
# A layering with other heights

The heights of a layering may be replaced by any heights of stages over the insides of its
quadrilaterals: the triangulations and the flips stay.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.withHeights`: the layering with the new heights.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.iUnion_quad`: the insides cover exactly the page off
  the binding.
-/

open Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

theorem iUnion_quad : ⋃ k, L.quad k '' innerSquare = U := by
  refine subset_antisymm (iUnion_subset fun k => ?_) fun p hp => mem_iUnion.2 (L.exists_mem_quad hp)
  rintro _ ⟨x, hx, rfl⟩
  exact L.quad_mem k x hx

/-- **The layering with the heights `h`.** -/
def withHeights {C : Fin L.flips → Set Y} {h : ℕ → Y → ℝ}
    (hh : IsHeights (fun k => L.quad k '' innerSquare) C h) : Layering Y U μ where
  __ := L
  height := h
  height_zero := hh.zero
  height_flips p hp := hh.last p (L.iUnion_quad.symm ▸ hp)
  height_le_one := hh.le_one
  height_le_succ := hh.le_succ
  height_lt_succ_iff k p hp := hh.lt_succ_iff k p (L.iUnion_quad.symm ▸ hp)
  height_continuousOn k hk := L.iUnion_quad ▸ hh.continuousOn k hk

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
