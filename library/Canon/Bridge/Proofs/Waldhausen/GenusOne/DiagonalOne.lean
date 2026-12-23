/-
Diagonal systems of free splittings of genus one.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.SideKernels
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusBands

/-!
# Free splittings of genus one have diagonal systems

In a simply connected compact three-manifold the axes of suitable coordinates of the torus of a
free splitting of genus one form a diagonal system.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- A free splitting of genus one of a simply connected compact oriented three-manifold has a
diagonal system.

Route: `exists_planeCover_discs` gives coordinates of the torus whose axes bound singular discs
in the two sides; `PlaneCover.crossesOnce_axisBand` and `PlaneCover.not_isPreconnected_diff`
supply the remaining properties of the system of the two axes. -/
theorem nonempty_diagonalSystem_one {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SimplyConnectedSpace N]
    (o : Canon.ManifoldOrientation (𝓡 3) N) {h : N → ℝ} (hh : IsFreeSplitting h)
    (hg : HasGenus h 1) : Nonempty (DiagonalSystem h 1) := by
  obtain ⟨f, ⟨D, hD, hDm, hDe⟩, D', hD', hDm', hDe'⟩ := exists_planeCover_discs o hh hg
  exact ⟨{
    a := fun _ => f.axisBand
    b := fun _ => f.swap.axisBand
    isNullIn_a := fun _ => f.isNullIn_axisBand hD hDm hDe
    isNullIn_b := fun _ => f.swap.isNullIn_axisBand hD' hDm' fun t => by
      rw [hDe', PlaneCover.swap_apply]
    disjoint_a := fun i j hij => absurd (Subsingleton.elim i j) hij
    disjoint_b := fun i j hij => absurd (Subsingleton.elim i j) hij
    disjoint_ab := fun i j hij => absurd (Subsingleton.elim i j) hij
    crossesOnce := fun _ => f.crossesOnce_axisBand
    not_isPreconnected_diff := fun c hc => f.not_isPreconnected_diff c (hc 0).1 (hc 0).2 }⟩

end WaldhausenSphere
