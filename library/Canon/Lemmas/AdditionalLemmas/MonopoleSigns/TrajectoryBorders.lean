/-
The borders that orient trajectories have the fewest unknowns.
-/
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.FewestUnknowns
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# The borders that orient trajectories

The velocity orients a rigid trajectory, and the derivative of a section orients the solutions of
the linearised equation along a trajectory that the section cuts out.  The borders for these
orientations have independent equations on solutions.  So they have as few unknowns as possible.

## Main results

* `AdditionalLemmas.isLeastBorder_of_isPositiveOn`: borders with independent equations on solutions.
* `AdditionalLemmas.isLeastBorder_of_isRigidBorder`: borders that are positive on the velocity.
* `AdditionalLemmas.isLeastBorder_of_isPlaneBorder`: borders that a section orients.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

namespace AdditionalLemmas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {β : Border (ExtendedPath Y) (ExtendedPath Y)}

include hu hu0 hq hN hγ

/-- **Borders with independent equations on solutions** along a trajectory have the fewest
unknowns. -/
theorem isLeastBorder_of_isPositiveOn (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0)
    (weightedPaths Y) (weightedPaths Y) (evalForms Y)) {k : ℕ} {w : Fin k → ExtendedPath Y}
    (hw : ∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0)
    (h : IsPositiveOn β w) : IsLeastBorder he u q γ β := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  exact hasFewestUnknowns_of_isPositiveOn (U0 := slowPaths Y 0) (T0 := slowPaths Y 0)
    (isLinearMap_pathOperator_trajectory hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁) hβ hw h

/-- **A border that a section orients** has the fewest unknowns. -/
theorem isLeastBorder_of_isPlaneBorder {σ : BlownUp Y → ℂ} (h : IsPlaneBorder he u q σ γ β) :
    IsLeastBorder he u q γ β := by
  obtain ⟨hβ, h2, w, hw, hd, -⟩ := h
  exact isLeastBorder_of_isPositiveOn hu hu0 hq hN hγ hβ hw ⟨h2, hd⟩

/-- **A border that the velocity orients** has the fewest unknowns. -/
theorem isLeastBorder_of_isRigidBorder (h : IsRigidBorder he u q γ β) :
    IsLeastBorder he u q γ β := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨hβ, h1, hd⟩ := h
  refine isLeastBorder_of_isPositiveOn hu hu0 hq hN hγ hβ (w := fun _ : Fin 1 => velocity γ)
    (fun _ => ⟨velocity_mem_weightedPaths hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁,
      pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1⟩) ⟨h1, ?_⟩
  rw [Matrix.det_fin_one]
  exact hd _

end AdditionalLemmas
