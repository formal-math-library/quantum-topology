/-
A knot with a system of unknotting tunnels is a Heegaard spine.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Lemmas.Surface.StandardCup
import Canon.Manifold.Orientation.Sphere

/-!
# Unknotting tunnels and Heegaard spines

Let `N` be a regular neighbourhood of the union of a knot with `t` tunnels in an oriented
three-manifold.  It is a handlebody of genus `t + 1`.  If the closure of its complement is a
handlebody too, then this one has the same genus, and the two are a Heegaard splitting: the graph
is a Heegaard spine.

## Main results

* `Checks.HeegaardSpine.isSmoothHandlebody`: the neighbourhood is a handlebody of genus `t + 1`.
* `Checks.HeegaardSpine.exists_isSmoothHandlebody_iff`: unknotting tunnels in the three-sphere are
  those for which the graph is a Heegaard spine.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.HeegaardSpine

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {t g g' : ℕ} {τ : Fin t → ℝ → M}
  {N H : Set M}

/-- A regular neighbourhood of a knot with `t` tunnels is a handlebody of genus `t + 1`. -/
theorem isSmoothHandlebody (o : Manifold.Orientation (𝓡 3) M) (h : K.IsTunnelNeighbourhood τ N) :
    IsSmoothHandlebody (t + 1) N := by
  obtain ⟨-, -, T, φ, hφ, hdis, hpre, -, rfl⟩ := h
  exact TunnelFilling.isSmoothHandlebody_union_tunnels o T ⟨hφ, hdis, hpre⟩

/-- A handlebody and the closure of its complement have the same boundary. -/
theorem frontier_closure_compl (h : IsSmoothHandlebody g H) :
    frontier (closure Hᶜ) = frontier H := by
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure, closure_closure,
    ← interior_eq_compl_closure_compl, TunnelFilling.closure_interior_of_isSmoothHandlebody h,
    h.isCompact.isClosed.closure_eq, inter_comm]

/-- Complementary handlebodies have the same genus. -/
theorem genus_eq (h : IsSmoothHandlebody g H) (h' : IsSmoothHandlebody g' (closure Hᶜ)) :
    g' = g := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_frontier
  obtain ⟨e'⟩ := h'.nonempty_homeomorph_frontier
  rw [frontier_closure_compl h] at e'
  exact ContinuousLog.eq_of_homeomorph_doubleSet (Surface.isHoleData_standard g')
    (Surface.isHoleData_standard g) (e'.symm.trans e)

/-- Complementary handlebodies are the two pieces of a Heegaard splitting. -/
theorem isSmoothHeegaardSplitting (h : IsSmoothHandlebody g H)
    (h' : IsSmoothHandlebody g' (closure Hᶜ)) : IsSmoothHeegaardSplitting g H (closure Hᶜ) where
  isSmoothHandlebody_fst := h
  isSmoothHandlebody_snd := genus_eq h h' ▸ h'
  union_eq_univ := univ_subset_iff.1 ((union_compl_self H).symm.subset.trans
    (union_subset_union_right H subset_closure))
  inter_eq_frontier_fst := by
    rw [frontier_eq_closure_inter_closure, h.isCompact.isClosed.closure_eq]
  inter_eq_frontier_snd := by
    rw [frontier_closure_compl h, frontier_eq_closure_inter_closure,
      h.isCompact.isClosed.closure_eq]

/-- **Unknotting tunnels.**  Let `N` be a regular neighbourhood of the graph formed by a knot in
the three-sphere and `t` tunnels.  The closure of the complement of `N` is a handlebody exactly
when the graph is a Heegaard spine: `N` and the closure of its complement are a Heegaard splitting
of genus `t + 1`, of genus two for one tunnel. -/
theorem exists_isSmoothHandlebody_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {τ : Fin t → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : K.IsTunnelNeighbourhood τ N) :
    (∃ g, IsSmoothHandlebody g (closure Nᶜ)) ↔
      IsSmoothHeegaardSplitting (t + 1) N (closure Nᶜ) :=
  ⟨fun ⟨_, h'⟩ =>
    isSmoothHeegaardSplitting (isSmoothHandlebody (Manifold.sphereOrientation 3) h) h',
    fun h' => ⟨t + 1, h'.isSmoothHandlebody_snd⟩⟩

end Checks.HeegaardSpine
