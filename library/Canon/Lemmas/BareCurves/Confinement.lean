/-
Tame maps of bounded area do not escape to infinity.
-/
import Canon.Lemmas.BareCurves.AreaMeasure
import Canon.Lemmas.BareCurves.Monotonicity

/-!
# Confinement

Let `w` embed `X` into a vector space.  If near each point that is far out the symplectic form has a
primitive at the scale of the distance, a tame map that reaches far out has a large area.

## Main result

* `BareCurves.exists_forall_norm_le_max`: tame maps of bounded area are bounded.
-/

open Manifold MeasureTheory Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (E X V) in
/-- **Confinement**: a tame map of bounded area does not reach the points far out near which there
are primitives at the scale of the distance. -/
theorem exists_forall_norm_le_max (C a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ R₀, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (R : ℝ) (u : BareMap L),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → Function.Injective w →
      (∀ x, R ≤ ‖w x‖ → HasPrimitiveNear σ L w C (c * ‖w x‖) x) → IsTameMap σ u w C →
      area u σ ≤ a → ∀ p, ‖w (u.toFun p)‖ ≤ max R R₀ := by
  obtain ⟨b, hb, h2⟩ := exists_forall_mul_sq_le E X V C
  refine ⟨√(a / b) / c, fun σ L w R u hw hw' h1 hu ha p => ?_⟩
  by_contra! h
  obtain ⟨hpR, hpa⟩ := max_lt_iff.1 h
  have hp : 0 < ‖w (u.toFun p)‖ := (by positivity : 0 ≤ √(a / b) / c).trans_lt hpa
  obtain ⟨μ, hμ⟩ := hu.exists_isAreaMeasure
  have := hμ.1
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hO : IsClopen (connectedComponent p) := isClopen_connectedComponent
  rcases h2 σ L w u μ (connectedComponent p) p (c * ‖w (u.toFun p)‖) hw hu hμ hO.isOpen
    mem_connectedComponent (mul_pos hc hp) (by simp [hO.frontier_eq]) (h1 _ hpR.le) with h3 | h3
  · have h4 : b * (c * ‖w (u.toFun p)‖) ^ 2 ≤ a :=
      h3.trans ((measureReal_mono (subset_univ _)).trans (hμ.real_univ.trans_le ha))
    rw [div_lt_iff₀ hc, mul_comm] at hpa
    have h5 := (Real.sqrt_lt' (mul_pos hc hp)).1 hpa
    rw [div_lt_iff₀ hb] at h5
    linarith
  · obtain ⟨q, hq, hne⟩ := u.isBare p
    refine hne (hw' (h3 q ?_))
    rwa [isPreconnected_connectedComponent.connectedComponentIn mem_connectedComponent]

end BareCurves
