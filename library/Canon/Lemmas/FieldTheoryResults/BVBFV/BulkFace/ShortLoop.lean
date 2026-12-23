/-
Integrals of products of dual residual fields.
-/
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# Integrals of products of dual residual fields

The integral of `χ' ∧ χ` is one for dual residual fields `χ` and `χ'`.

* `FieldTheoryResults.BVBFV.ResidualSpace.integral_sum_wedge`: combinations of the products `χ ∧ χ'`.
* `FieldTheoryResults.BVBFV.ResidualSpace.integral_sum_wedge_swap`: combinations of the products `χ' ∧ χ`.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The integral of a combination of smooth forms of top degree. -/
theorem integral_sum_smul {κ : Type} [Fintype κ] (c : κ → ℝ)
    {f : κ → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hf : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (f r)) :
    integral (𝓡∂ (n + 1)) P.orientation (∑ r, c r • f r) =
      ∑ r, c r * integral (𝓡∂ (n + 1)) P.orientation (f r) := by
  have hs : ∀ r, c r • f r ∈ smoothForms (𝓡∂ (n + 1)) P.M (n + 1) := fun r =>
    Submodule.smul_mem _ _ (hf r)
  have h : ∀ s : Finset κ, integral (𝓡∂ (n + 1)) P.orientation (∑ r ∈ s, c r • f r) =
      ∑ r ∈ s, c r * integral (𝓡∂ (n + 1)) P.orientation (f r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ), integral_smul_form _ _ _ (by simp),
        zero_mul]
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih, ← integral_smul_form _ _ _ (by simp)]
      exact integral_add_of_continuousInCharts _ _ (IsSmoothForm.continuousInCharts _ (hs r))
        (IsSmoothForm.continuousInCharts _ (Submodule.sum_mem _ fun r _ => hs r))
        finrank_euclideanSpace_fin.symm
  exact h Finset.univ

/-- A form whose degree is renamed is smooth. -/
theorem isSmoothForm_castForm {p q : ℕ} (h : p = q)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) : IsSmoothForm (𝓡∂ (n + 1)) (castForm h θ) := by
  subst h
  exact hθ

namespace ResidualSpace

variable (W : ResidualSpace P) (c : W.Res → ℝ)

/-- **Combinations of the products of dual fields**, the `B`-fields first. -/
theorem integral_sum_wedge_swap :
    integral (𝓡∂ (n + 1)) P.orientation (∑ r, c r •
      castForm (Nat.sub_add_cancel (W.deg_le r)) (wedgeForms (W.chiDual r).1 (W.chi r).1)) =
        ∑ r, c r := by
  refine (integral_sum_smul c fun r => isSmoothForm_castForm _
    (WedgeAlgebra.isSmoothForm_wedgeForms (W.chiDual r).2.1 (W.chi r).2.1)).trans
      (Finset.sum_congr rfl fun r _ => ?_)
  rw [integral_castForm]
  exact (congrArg (c r * ·) ((W.duality r r rfl).1 rfl)).trans (mul_one _)

/-- **Combinations of the products of dual fields**, the `A`-fields first. -/
theorem integral_sum_wedge :
    integral (𝓡∂ (n + 1)) P.orientation (∑ r, c r •
      castForm (Nat.add_sub_cancel' (W.deg_le r)) (wedgeForms (W.chi r).1 (W.chiDual r).1)) =
        ∑ r, c r * (-1) ^ (W.deg r * (n + 1 - W.deg r)) := by
  refine (integral_sum_smul c fun r => isSmoothForm_castForm _
    (WedgeAlgebra.isSmoothForm_wedgeForms (W.chi r).2.1 (W.chiDual r).2.1)).trans
      (Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_)
  rw [integral_castForm, wedgeForms_comm, integral_smul_form _ _ _ (by simp [W.deg_le r]),
    integral_castForm]
  exact (congrArg (_ * ·) ((W.duality r r rfl).1 rfl)).trans (mul_one _)

end ResidualSpace

end FieldTheoryResults.BVBFV
