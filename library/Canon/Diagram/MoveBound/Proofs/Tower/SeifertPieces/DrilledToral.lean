/-
A drilled level is a toral piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandDepth
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledFibre

/-!
# A drilled level is a toral piece

A drilled level has two tori at least, that of the level and that of the tube, so it is an
irreducible piece of space that is no solid torus, and its tori are injective on fundamental
groups.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.not_isConnected_frontier`
* `LowDimensionalTopology.Tower.IsCollarDrilled.isToralPiece`

This file contains auxiliary lemmas only.
-/

open Set Metric
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower.IsCollarDrilled

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {t N : ℕ}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}

/-- The frontier of a drilled level has more than one torus. -/
theorem not_isConnected_frontier (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsClosed X) :
    ¬ IsConnected (frontier (X \ τ.openSet)) := by
  rw [frontier_drilled hX hd.closure_subset]
  intro hconn
  have htube : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact ⟨_, mem_image_of_mem _ ((mk_mem_prod (mem_univ (1 : Circle))
      (mem_sphere_zero_iff_norm.2 norm_one : (1 : ℂ) ∈ sphere 0 1)))⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected (frontier X)
    (frontier τ.openSet) isClosed_frontier isClosed_frontier subset_rfl
    ⟨χ 0, Or.inl (hd.chart_mem_frontier 0), hd.chart_mem_frontier 0⟩
    (htube.mono fun y hy => ⟨Or.inr hy, hy⟩)
  exact disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset) hx
    (frontier_subset_closure hx')

/-- **A drilled level is a toral piece.** -/
theorem isToralPiece (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h) :
    IsToralPiece ↥(X \ τ.openSet) := by
  have hXc := hX.polyhedron.isCompact
  obtain ⟨γ, hγ, hnull⟩ := hd.exists_core hX
  exact isToralPiece_of_not_isConnected_frontier (hXc.diff τ.isOpen_openSet)
    (isConnected_drilled hXc.isClosed hX.isConnected hd.closure_subset)
    (isIrreducible_drilled hX.isIrreducible hd.closure_subset hγ hnull)
    (isTopologicalManifold_drilled hX.isManifold hd.closure_subset)
    (fun x hx => frontier_tori_drilled hXc.isClosed hd.closure_subset hX.tori hx)
    (hd.not_isConnected_frontier hXc.isClosed)

end LowDimensionalTopology.Tower.IsCollarDrilled

end
