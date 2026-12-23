import Canon.Agreement.Mostow.IsometryTopology
import Canon.Lemmas.Agreement.Mostow.IsometryPointwise

/-!
# Tests for the compact-open topology on isometries

Isometries converge exactly when their values at each point do, and their limits are unique. Small
translations of the line and small rotations of the plane tend to the identity; the rotations do not
converge uniformly.
-/

noncomputable section

namespace RefAgreement.Mostow.IsometryTopologyTests

open Filter Topology

/-- Isometries tend to an isometry exactly when their values do at each point. -/
theorem tendsto_isometryTopology_iff {X : Type*} [MetricSpace X] {ι : Type*} {l : Filter ι}
    {F : ι → X ≃ᵢ X} {f : X ≃ᵢ X} :
    Tendsto F l (@nhds _ (isometryTopology X) f) ↔ ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  rw [nhds_induced, tendsto_comap_iff]
  exact tendsto_continuousMap_isometry_iff_pointwise

/-- Limits of isometries are unique. -/
theorem isometryTopology_t2Space (X : Type) [MetricSpace X] :
    @T2Space (X ≃ᵢ X) (isometryTopology X) :=
  letI := isometryTopology X
  .of_injective_continuous (f := fun g : X ≃ᵢ X => (⟨g, g.continuous⟩ : C(X, X)))
    (fun _ _ h => IsometryEquiv.ext fun x => congrArg (fun φ : C(X, X) => φ x) h)
    continuous_induced_dom

/-- The translation of the line by `t`. -/
def translation (t : ℝ) : ℝ ≃ᵢ ℝ :=
  IsometryEquiv.mk' (fun x => x + t) (fun x => x - t) (fun x => sub_add_cancel x t)
    (Isometry.of_dist_eq fun a b => by simp [Real.dist_eq])

/-- Small translations of the line tend to the identity. -/
theorem isometryTopology_translation_tendsto :
    Tendsto (fun n : ℕ => translation (1 / (n + 1)))
      atTop (@nhds _ (isometryTopology ℝ) (translation 0)) :=
  tendsto_isometryTopology_iff.2 fun _ =>
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat

/-- Small rotations of the plane tend to the identity, although each moves some points by `1`. -/
theorem isometryTopology_rotation_tendsto :
    Tendsto (fun n : ℕ => (rotation (Circle.exp (1 / (n + 1)))).toIsometryEquiv)
      atTop (@nhds _ (isometryTopology ℂ) (IsometryEquiv.refl ℂ)) :=
  tendsto_isometryTopology_iff.2 tendsto_rotation_apply

end RefAgreement.Mostow.IsometryTopologyTests

end
