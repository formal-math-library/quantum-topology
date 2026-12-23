/-
A hyperbolic crossing of the torus brane.
-/
import Canon.Geometry.SkeinCount.Witnesses.Degeneration
import Canon.Lemmas.SkeinCount.Hyperbolic.Family

/-!
# A hyperbolic crossing

In the family of the pairs of discs and of the single discs which begin at the time zero, the pair
at the time zero is a hyperbolic crossing.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Hyperbolic

open Torus

/-- Where a path passes zero with a speed, the pair of discs which meets at the time zero is a
hyperbolic crossing. -/
theorem isHyperbolicCrossing (s : ℝ) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsHyperbolicCrossing brane.toBraneFamily (fun _ : ℝ => s) curve (Wall.moduli 1)
    (fun _ _ => (1 : ℤ)) γ t₀
      (Sum.inl 0) :=
  ⟨rfl, injective_mfderiv_branches 0,
    (isTransverse_disc isDisc_first s).union (isTransverse_disc (isDisc_second 0) s),
    Sum.inl pole, Sum.inr pole, Sum.inl_ne_inr, mem_boundary_of_mem_node (Sym2.mem_mk_left _ _),
    mem_boundary_of_mem_node (Sym2.mem_mk_right _ _),
    fun _ _ => branches_eq_iff.trans (or_congr_right (and_iff_right rfl)),
    fun m _ => linearIndependent_node (mfderiv_map_field s m),
    Wall.isStandardDegeneration hγ (isAdaptedChart s) isomorphicWithNodes_half
      (fun _ hp => (branches_node hp).symm ▸ origin_mem.1) (fun t => isModelPiece_branches t)
      fun _ hg => isModelPiece_half hg⟩

end SkeinsOnBranes.Hyperbolic
