import Canon.Lemmas.Agreement.Mostow.Similarity
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.CompactOpen

/-!
# Isometry groups of similar spaces

Conjugation by a similarity is a homeomorphism of isometry groups for the compact-open
topologies.
-/

open Topology

namespace RefAgreement

namespace Mostow

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The inverse of a similarity of ratio `c` is a similarity of ratio `c⁻¹`. -/
theorem dist_symm_eq (Φ : X ≃ₜ Y) {c : ℝ} (hc : c ≠ 0)
    (hΦ : ∀ a b, dist (Φ a) (Φ b) = c * dist a b) (a b : Y) :
    dist (Φ.symm a) (Φ.symm b) = c⁻¹ * dist a b := by
  have := hΦ (Φ.symm a) (Φ.symm b)
  rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at this
  rw [this, inv_mul_cancel_left₀ hc]

/-- Conjugation by a similarity is an isomorphism of topological groups between the isometry
groups, both carrying the compact-open topology. -/
theorem exists_continuousMulEquiv_isometryEquiv [TopologicalSpace (X ≃ᵢ X)]
    [TopologicalSpace (Y ≃ᵢ Y)]
    (hX : IsInducing fun g : X ≃ᵢ X => (⟨g, g.continuous⟩ : C(X, X)))
    (hY : IsInducing fun g : Y ≃ᵢ Y => (⟨g, g.continuous⟩ : C(Y, Y)))
    (Φ : X ≃ₜ Y) {c : ℝ} (hc : c ≠ 0) (hΦ : ∀ a b, dist (Φ a) (Φ b) = c * dist a b) :
    ∃ E : (X ≃ᵢ X) ≃ₜ* (Y ≃ᵢ Y), ∀ g x, E g (Φ x) = Φ (g x) := by
  obtain ⟨σ, hσ⟩ := exists_mulEquiv_isometryEquiv Φ.toEquiv hc hΦ
  refine ⟨{ toMulEquiv := σ, continuous_toFun := ?_, continuous_invFun := ?_ }, hσ⟩
  · refine hY.continuous_iff.2 ((((ContinuousMap.continuous_postcomp (Φ : C(X, Y))).comp
      (ContinuousMap.continuous_precomp (Φ.symm : C(Y, X)))).comp hX.continuous).congr ?_)
    intro g
    refine ContinuousMap.ext fun y => ?_
    change Φ (g (Φ.symm y)) = σ g y
    conv_rhs => rw [← Φ.apply_symm_apply y]
    exact (hσ g _).symm
  · refine hX.continuous_iff.2 ((((ContinuousMap.continuous_postcomp (Φ.symm : C(Y, X))).comp
      (ContinuousMap.continuous_precomp (Φ : C(X, Y)))).comp hY.continuous).congr ?_)
    intro g
    refine ContinuousMap.ext fun x => ?_
    change Φ.symm (g (Φ x)) = σ.symm g x
    rw [Homeomorph.symm_apply_eq]
    conv_lhs => rw [← σ.apply_symm_apply g]
    exact hσ _ _

end Mostow

end RefAgreement
