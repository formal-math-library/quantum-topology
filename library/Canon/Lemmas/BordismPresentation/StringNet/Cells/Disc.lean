/-
Sets of faces of a cell decomposition that lie in a disc.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Realization
import Canon.Lemmas.CombinatorialMap.Realization.Disc

/-!
# Faces of a cell decomposition that lie in a disc

Let a combinatorial map be drawn on a surface. A set of its faces lies in a disc exactly when an
embedded closed disc of the surface contains the closed polygons of the faces.

## Main results

* `BordismPresentation.StringNet.CellDecomposition.liesInDisc_iff`: **the embedded disc.**
-/

open Set Metric Topology BordismPresentation.StringNets
open scoped Manifold

universe s t

namespace BordismPresentation.StringNet.CellDecomposition

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **The embedded disc**: a set of faces lies in a disc exactly when an embedded closed disc of the
surface contains the closed polygons of the faces. -/
theorem liesInDisc_iff (Δ : CellDecomposition σ M base) {A : Set F} :
    M.LiesInDisc A ↔ ∃ h : closedBall (0 : ℂ) 1 → S, IsEmbedding h ∧
      ∀ f ∈ A, Δ.cell f '' unitSquare ⊆ range h := by
  rw [CombinatorialMapB.liesInDisc_iff_exists_isEmbedding]
  refine ⟨fun ⟨h, hh, hA⟩ => ⟨Δ.homeomorph ∘ h, Δ.homeomorph.isEmbedding.comp hh, fun f hf => ?_⟩,
    fun ⟨h, hh, hA⟩ => ⟨Δ.homeomorph.symm ∘ h, Δ.homeomorph.symm.isEmbedding.comp hh,
      fun f hf => ?_⟩⟩
  · rw [← Δ.image_closedFace, range_comp]
    exact image_mono (hA f hf)
  · rw [range_comp, Δ.homeomorph.image_symm, ← image_subset_iff, Δ.image_closedFace]
    exact hA f hf

end BordismPresentation.StringNet.CellDecomposition
