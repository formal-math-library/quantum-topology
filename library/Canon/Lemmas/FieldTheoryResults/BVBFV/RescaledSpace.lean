/-
Residual fields in rescaled coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Linearity

/-!
# Residual fields in rescaled coordinates

Multiplying the forms of the residual fields by units and their duals by the inverse units gives a
space of residual fields again, with the same propagator.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The values of the rescaled forms. -/
theorem wedgeValue_smul_chi (c : ℝ) (r : W.Res) (x : P.M) {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨W.deg r, (c • W.chi r).1 x⟩] w = c * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w :=
  wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] c ((W.chi r).1 x) w

/-- The values of the rescaled dual forms. -/
theorem wedgeValue_smul_chiDual (c : ℝ) (r : W.Res) (x : P.M) {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨n + 1 - W.deg r, (c • W.chiDual r).1 x⟩] w =
      c * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w :=
  wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] c ((W.chiDual r).1 x) w

/-- The residual fields with the forms `c r • chi r` and their duals `(c r)⁻¹ • chiDual r`. -/
def ResidualSpace.rescale (c : W.Res → ℝˣ) : ResidualSpace P :=
  { W with
    chi := fun r => (c r : ℝ) • W.chi r
    chiDual := fun r => ((c r)⁻¹ : ℝ) • W.chiDual r
    differential := fun r s => c r * W.differential r s * (c s : ℝ)⁻¹
    differential_eq_zero := fun r s h => by rw [W.differential_eq_zero r s h, mul_zero, zero_mul]
    duality := fun r s h => by
      have e : P.wedgeIntegral (((c r)⁻¹ : ℝ) • W.chiDual r).1 ((c s : ℝ) • W.chi s).1 =
          (c r : ℝ)⁻¹ * c s * P.wedgeIntegral (W.chiDual r).1 (W.chi s).1 := by
        refine (congrArg (Manifold.integral (𝓡∂ (n + 1)) P.orientation)
          ((Manifold.LocalCohomology.wedgeForms_smul_left _ _ _).trans ((congrArg _
            (Manifold.LocalCohomology.wedgeForms_smul_right _ _ _)).trans (smul_smul _ _ _)))).trans
          (Manifold.LocalCohomology.integral_smul_form _ _ _ ?_)
        rw [finrank_euclideanSpace_fin, ← h, Nat.sub_add_cancel (W.deg_le r)]
      rw [e]
      refine ⟨fun hr => ?_, fun hr => by rw [(W.duality r s h).2 hr, mul_zero]⟩
      rw [(W.duality r s h).1 hr, mul_one, hr, inv_mul_cancel₀ (c s).ne_zero]
    extDeriv_chi := fun r x w => by
      refine (congrArg (fun T => T x w) (Manifold.extDeriv_smul _ (W.chi r).1)).trans ?_
      refine (congrArg ((c r : ℝ) * ·) (W.extDeriv_chi r x w)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [wedgeValue_smul_chi]
      field_simp
    extDeriv_chiDual := fun s x w => by
      refine (congrArg (fun T => T x w) (Manifold.extDeriv_smul _ (W.chiDual s).1)).trans ?_
      refine (congrArg ((c s : ℝ)⁻¹ * ·) (W.extDeriv_chiDual s x w)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [wedgeValue_smul_chiDual]
      field_simp
    exists_cycle := fun q α => by
      obtain ⟨a, h₁, h₂, β, h₃, h₄⟩ := W.exists_cycle q α
      refine ⟨fun r => a r * (c r : ℝ)⁻¹, fun r hr => by simp [h₁ r hr], fun s => ?_, β, h₃,
        fun x w => (h₄ x w).trans (Finset.sum_congr rfl fun r _ => ?_)⟩
      · refine (Finset.sum_congr rfl fun r _ => ?_).trans
          ((Finset.sum_mul _ _ (c s : ℝ)⁻¹).symm.trans (by rw [h₂ s, zero_mul]))
        field_simp
      · rw [wedgeValue_smul_chi]
        field_simp
    exists_primitive := fun q a β h₁ h₂ h₃ => by
      obtain ⟨b, hb⟩ := W.exists_primitive q (fun r => a r * c r) β (fun r hr => by simp [h₁ r hr])
        (fun x w => (h₂ x w).trans (Finset.sum_congr rfl fun r _ => by
          rw [wedgeValue_smul_chi]
          ring)) h₃
      refine ⟨fun r => b r * (c r : ℝ)⁻¹, fun s => ?_⟩
      refine (Finset.sum_congr rfl fun r _ => ?_).trans
        ((Finset.sum_mul _ _ (c s : ℝ)⁻¹).symm.trans
          (by rw [hb s, mul_assoc, mul_inv_cancel₀ (c s).ne_zero, mul_one]))
      field_simp
    extDeriv_propagator := fun x hx w => by
      refine (W.extDeriv_propagator x hx w).trans (Finset.sum_congr rfl fun r _ => ?_)
      refine congrArg (_ * ·) ?_
      refine Eq.symm ((crossValue_smul_left _ (W.chi r).1 _ x.1 w).trans ?_)
      refine (congrArg ((c r : ℝ) * ·)
        (crossValue_smul_right _ _ (W.chiDual r).1 x.2 w)).trans ?_
      rw [← mul_assoc, mul_inv_cancel₀ (c r).ne_zero, one_mul] }

end FieldTheoryResults.BVBFV
