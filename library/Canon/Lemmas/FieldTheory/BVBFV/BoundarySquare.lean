/-
The boundary operator of abelian BF theory squares to zero.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.DerivationSquare
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# The square of the boundary operator

The vector field of the boundary fields is the exterior derivative, so the boundary operator of
abelian BF theory squares to zero.

## Main results

* `BVBFV.abelianBoundaryOperator_abelianBoundaryOperator`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The exterior derivative on the forms of a part squares to zero, with any signs. -/
theorem formsOnDeriv_comp_formsOnDeriv (P : PolarisedManifold n) (s : Set P.N) (hs : IsClopen s)
    (q : ℕ) (a b : ℤ) :
    (a • formsOnDeriv P s hs (q + 1)) ∘ₗ (b • formsOnDeriv P s hs q) = 0 := by
  ext η : 1
  have h : formsOnDeriv P s hs (q + 1) (formsOnDeriv P s hs q η) = 0 :=
    Subtype.ext (Manifold.extDeriv_extDeriv η.2.1)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, h, smul_zero,
    smul_zero, LinearMap.zero_apply]

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] (P : PolarisedManifold n)
  {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The derivation of the derivative of boundary fields squares to zero. -/
theorem derivation_boundaryDerivative_derivation
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) :
    derivation (boundaryDerivative P) (derivation (boundaryDerivative P) f) = 0 :=
  derivation_derivation odd_neg_one _ (fun i c hc c' hc' => by
    rcases i with i | q | q
    · exact absurd hc (List.not_mem_nil)
    all_goals
      simp only [boundaryDerivative, List.mem_singleton] at hc
      subst hc
      simp only [boundaryDerivative, List.mem_singleton] at hc'
      subst hc'
      exact formsOnDeriv_comp_formsOnDeriv P _ _ q _ _) hf

/-- **The boundary operator squares to zero.** -/
theorem abelianBoundaryOperator_abelianBoundaryOperator (ħ : ℝ)
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) :
    abelianBoundaryOperator P ħ (abelianBoundaryOperator P ħ f) = 0 := by
  rw [abelianBoundaryOperator_eq P ħ hf, abelianBoundaryOperator_eq P ħ (Submodule.smul_mem _ _
    (derivation_mem _ hf)), derivation_smul, derivation_boundaryDerivative_derivation P hf,
    smul_zero, smul_zero]

end BVBFV
