/-
The chart of a box.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes

/-!
# The chart of a box

A box is inverse to a chart of the cylinder.
-/

open scoped Manifold ContDiff
open Set Function FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {W : Set (ℂ × ℂ)}
  {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- Coordinates as a chart. -/
def IsBox.chart (h : IsBox X W Φ J) (hW : IsOpen W) : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ) where
  toFun := invFunOn Φ W
  invFun := Φ
  source := Φ '' W
  target := W
  map_source' _ hx := invFunOn_mem hx
  map_target' _ := mem_image_of_mem Φ
  left_inv' _ hx := invFunOn_eq hx
  right_inv' _ hx := h.injOn.leftInvOn_invFunOn hx
  open_source := h.isOpen_image hW hW subset_rfl
  open_target := hW
  continuousOn_toFun _ hx := (h.contMDiffAt_invFunOn hW hx).continuousAt.continuousWithinAt
  continuousOn_invFun := h.contMDiffOn.continuousOn

end EmbeddedContact
