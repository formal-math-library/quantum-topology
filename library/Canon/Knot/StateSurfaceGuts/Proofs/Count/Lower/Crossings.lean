/-
Squares with product neighbourhoods.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.SkeinStructure.Guts.CrossingParity
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.NonManifolds

/-!
# Squares with collars

A product neighbourhood of a square whose horizontal sides are in `P` meets the boundary over the
rim of the square.

## Main results

* `SkeinStructure.Guts.IsSquareCollar.mem_boundary_iff`.
-/

open Set Topology Metric Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- A product neighbourhood of a square, open in the space, with exactly the horizontal sides of
all its levels in `P`. -/
structure IsSquareCollar (P : Set X) (c : (I × I) × ℝ → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  mem_iff : ∀ q, c q ∈ P ↔ q.1.2 = 0 ∨ q.1.2 = 1

namespace IsSquareCollar

variable {c : (I × I) × ℝ → X}

/-- The middle is compact, so closed. -/
theorem isClosed_core [T2Space X] (hc : IsSquareCollar P c) : IsClosed (core c) :=
  Guts.isClosed_core hc.isOpenEmbedding.continuous

/-- A homeomorphism keeping `P` carries such neighbourhoods along. -/
theorem comp (hc : IsSquareCollar P c) (e : X ≃ₜ X) (he : e '' P = P) :
    IsSquareCollar P (e ∘ c) where
  isOpenEmbedding := e.isOpenEmbedding.comp hc.isOpenEmbedding
  mem_iff q := by
    conv_lhs => rw [← he]
    exact (e.injective.mem_set_image).trans (hc.mem_iff q)

/-- The boundary is met over the rim of the square. -/
theorem mem_boundary_iff (hc : IsSquareCollar P c) (q : (I × I) × ℝ) :
    c q ∈ TopManifold.boundary 3 X ↔ (q.1.1 = 0 ∨ q.1.1 = 1) ∨ (q.1.2 = 0 ∨ q.1.2 = 1) := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc.isOpenEmbedding]
  obtain ⟨⟨u, v⟩, t⟩ := q
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := ((u, v) : I × I)) (x := t)
    (by
      obtain ⟨ψ, hψ⟩ := TopManifold.exists_halfSpaceChart_unitInterval u
      obtain ⟨φ, hφ⟩ := TopManifold.exists_halfSpaceChart_unitInterval v
      obtain ⟨Θ, hΘ, -⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
      exact ⟨Θ, hΘ⟩)
    (Real.exists_chart_euclideanSpace t)
  change (_ : (I × I) × ℝ) ∈ TopManifold.boundary 3 _ ↔ _ at h
  rw [h]
  have h' := TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 1)
    (TopManifold.exists_halfSpaceChart_unitInterval u)
    (TopManifold.exists_halfSpaceChart_unitInterval v)
  change ((u, v) : I × I) ∈ TopManifold.boundary 2 _ ↔ _ at h'
  rw [h', TopManifold.boundary_unitInterval]
  rfl

end IsSquareCollar

end SkeinStructure.Guts

end
