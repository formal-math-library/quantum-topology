/-
Systems in normal position have boundedly many good pieces.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Levels
import Canon.Bridge.Proofs.KneserMilnor.Count.Product

/-!
# The bound on the good pieces

A strip is planar, as it has a product over one of its spheres.  So the good pieces of the systems
in normal position in a mesh are boundedly many.

* `KneserMilnor.exists_bound_goodPieces`.
-/

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : SimplicialComplex ℝ E} {φ : E → N}

/-- In a mesh the good pieces of the systems in normal position are boundedly many. -/
theorem exists_bound_goodPieces (hK : Canon.IsMesh K φ) :
    ∃ B : ℕ, ∀ h, IsPosition K φ h → (goodPieces K φ h).encard ≤ B := by
  classical
  refine exists_bound_goodPieces_of_strips hK fun h hp x _ hst => ?_
  obtain ⟨a, ha, hax⟩ := hst.exists_crossing
  rw [piece_eq_of_mem hax] at hst ⊢
  obtain ⟨F, hF⟩ := hst.exists_isProductOn hp ha
  exact hF.isPlanar_piece hp ha

end KneserMilnor
