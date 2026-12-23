import Mathlib.Topology.MetricSpace.Isometry

/-!
# Similarities conjugate isometry groups

A bijection of metric spaces that multiplies all distances by a non-zero constant conjugates the
group of isometries of the one space onto that of the other.
-/

namespace RefAgreement.Mostow

/-- A bijection of metric spaces that multiplies distances by a non-zero constant conjugates the
group of isometries of the one onto that of the other. -/
theorem exists_mulEquiv_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (Φ : X ≃ Y) {c : ℝ} (hc : c ≠ 0) (hΦ : ∀ x y, dist (Φ x) (Φ y) = c * dist x y) :
    ∃ σ : (X ≃ᵢ X) ≃* (Y ≃ᵢ Y), ∀ g x, σ g (Φ x) = Φ (g x) := by
  have hsymm : ∀ y y', dist (Φ.symm y) (Φ.symm y') = c⁻¹ * dist y y' := fun y y' => by
    have := hΦ (Φ.symm y) (Φ.symm y')
    simp only [Equiv.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hc]
  refine ⟨{
    toFun := fun g => ⟨(Φ.symm.trans g.toEquiv).trans Φ, Isometry.of_dist_eq fun y y' => ?_⟩
    invFun := fun g => ⟨(Φ.trans g.toEquiv).trans Φ.symm, Isometry.of_dist_eq fun x x' => ?_⟩
    left_inv := fun g => IsometryEquiv.ext fun x => by simp
    right_inv := fun g => IsometryEquiv.ext fun x => by simp
    map_mul' := fun g g' => IsometryEquiv.ext fun x => by simp }, fun g x => by simp⟩
  · change dist (Φ (g (Φ.symm y))) (Φ (g (Φ.symm y'))) = dist y y'
    rw [hΦ, g.dist_eq, hsymm, mul_inv_cancel_left₀ hc]
  · change dist (Φ.symm (g (Φ x))) (Φ.symm (g (Φ x'))) = dist x x'
    rw [hsymm, g.dist_eq, hΦ, inv_mul_cancel_left₀ hc]

end RefAgreement.Mostow
