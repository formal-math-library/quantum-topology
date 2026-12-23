/-
A component of a compact one-manifold is covered periodically by the line.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleIndex
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedCircles

/-!
# Periodic covers of the circles of a one-manifold

A component of a compact one-manifold is a circle, so the exponential covers it periodically.
-/

noncomputable section

open Set Function Canon Topology
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

open Canon.TQFT in
/-- A connected closed one-manifold is a circle: it is a disjoint union of circles, of which
connectedness leaves exactly one. -/
private theorem nonempty_diffeomorph_circle (X : ClosedManifold 1)
    [ConnectedSpace X.carrier] : Nonempty (X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) := by
  obtain ⟨n, ⟨φ⟩⟩ := exists_circlePower_diffeomorph_unoriented X
  have : ConnectedSpace (circlePower n).manifold.carrier :=
    φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
  have hone : ∀ i j : Fin n, i = j := fun i j ↦ by
    rw [← circleIndex_incl i 1, (isLocallyConstant_circleIndex n).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (circlePowerIncl n i 1))
      (Set.mem_univ (circlePowerIncl n j 1)), circleIndex_incl]
  obtain rfl : n = 1 := by
    obtain ⟨i, -⟩ := exists_circlePowerIncl (Classical.arbitrary (circlePower n).manifold.carrier)
    have h := Fintype.card_le_one_iff_subsingleton.2 ⟨hone⟩
    rw [Fintype.card_fin] at h
    have := i.pos
    omega
  exact ⟨φ.symm.trans ((Diffeomorph.sumComm (𝓡 1) (ClosedManifold.empty 1).carrier ∞ Circle).trans
    (Diffeomorph.sumEmpty (𝓡 1) Circle ∞))⟩

/-- A component of a compact one-manifold without boundary is covered periodically by the line. -/
theorem exists_periodicCover_component {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] (b : M) :
    ∃ g : ℝ → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g ∧ range g = connectedComponent b ∧
      ∀ s t, g s = g t ↔ ∃ n : ℤ, t = s + n := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent b, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hU : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let X : Canon.ClosedManifold 1 := { carrier := U }
  have : ConnectedSpace X.carrier := hU
  obtain ⟨σ⟩ := nonempty_diffeomorph_circle X
  let σ' : U ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle := σ
  refine ⟨fun t => (σ'.symm (Circle.exp (2 * Real.pi * t))).1, fun t => ?_, ?_, fun s t => ?_⟩
  · exact ((Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne' t).comp _ _
      (σ'.symm.isLocalDiffeomorph _)).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val U _)
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t, rfl⟩
      exact (σ'.symm (Circle.exp (2 * Real.pi * t))).2
    · obtain ⟨u, hu⟩ := Circle.exp_surjective (σ' ⟨y, hy⟩)
      refine ⟨u / (2 * Real.pi), ?_⟩
      simp only [mul_div_cancel₀ u Real.two_pi_pos.ne', hu, σ'.symm_apply_apply]
  · rw [Subtype.val_inj, (EquivLike.injective σ'.symm).eq_iff, Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      push_cast
      linear_combination -hm
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩

end Skein.MarkedBridge
