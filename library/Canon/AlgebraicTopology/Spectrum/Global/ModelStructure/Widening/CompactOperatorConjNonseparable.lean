import Canon.AlgebraicTopology.Spectrum.Global.ModelStructure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Cardinality

namespace CompactOperatorConjNonseparable

/-- The Hilbert space `ℓ²(ℝ)` of square-summable families `ℝ → ℂ`. -/
abbrev L2Real : Type := lp (fun _ : ℝ => ℂ) 2

/-- The source's standing assumption fails: `ℓ²(ℝ)` is not separable. The open balls of radius
`1 / 2` about the unit vectors `e_r` are pairwise disjoint, one for each real `r`, and a
separable space holds only countably many disjoint non-empty open sets. -/
theorem not_separableSpace_l2Real : ¬ TopologicalSpace.SeparableSpace L2Real := by
  intro hsep
  have hdist : ∀ r s : ℝ, r ≠ s →
      1 ≤ dist (lp.single 2 r (1 : ℂ) : L2Real) (lp.single 2 s (1 : ℂ)) := by
    intro r s hrs
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      ((lp.single 2 r (1 : ℂ) : L2Real) - lp.single 2 s (1 : ℂ)) r
    rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne 2 s _ hrs,
      sub_zero, norm_one] at h
    exact h
  have hc : Countable ℝ := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun r : ℝ => Metric.ball (lp.single 2 r (1 : ℂ) : L2Real) (1 / 2)) ?_
      (fun _ => Metric.isOpen_ball) (fun r => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
    intro r s hrs
    refine Metric.ball_disjoint_ball ?_
    linarith [hdist r s hrs]
  exact not_countable hc

/-- The construction is evaluated at the non-separable `ℓ²(ℝ)`: `K(id)` is the identity of the
compact operators on `ℓ²(ℝ)`. -/
theorem compactOperatorConj_id_l2Real (T : compactOperator (RingHom.id ℂ) L2Real L2Real) :
    LinearIsometry.compactOperatorConj (LinearIsometry.id : L2Real →ₗᵢ[ℂ] L2Real) T = T :=
  Subtype.ext (by
    simp only [LinearIsometry.compactOperatorConj, LinearIsometry.id_toContinuousLinearMap,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      Subtype.coe_eta])

/-- Both facts at one instance: `ℓ²(ℝ)` is not separable, and `K(id)` on its compact operators is
the identity. -/
theorem widening_compactOperatorConj :
    ¬ TopologicalSpace.SeparableSpace L2Real ∧
      ∀ T : compactOperator (RingHom.id ℂ) L2Real L2Real,
        LinearIsometry.compactOperatorConj (LinearIsometry.id : L2Real →ₗᵢ[ℂ] L2Real) T = T :=
  ⟨not_separableSpace_l2Real, compactOperatorConj_id_l2Real⟩

end CompactOperatorConjNonseparable
