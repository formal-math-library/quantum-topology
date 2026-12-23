/-
Distributional functionals of the boundary fields of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Distributional functionals

The states on a boundary `Σ` take their coefficients in the multilinear functionals of the fields
whose kernels are distributional forms on powers of `Σ`.  By the Schwartz kernel theorem these are
the multilinear functionals that are continuous in every field for the `C^∞` topology of forms, and
this is the description used here.

## Main definitions

* `BVBFV.TendsToZeroSmoothly β`: a sequence of forms tends to zero in `C^∞`.
* `BVBFV.IsDistributional f`: the formal function is continuous in every boundary field.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The forms `β j` of degree `q` on the boundary tend to zero in `C^∞`: in every chart the forms
and each of their derivatives tend to zero uniformly on compact sets. -/
def TendsToZeroSmoothly {q : ℕ}
    (β : ℕ → (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ (c : P.N) (k : ℕ), ∀ K ⊆ (extChartAt (𝓡 n) c).target, IsCompact K →
    TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (Manifold.formInChartB (𝓡 n) c (β j))) 0
      atTop K

/-- The formal function `f` of residual and boundary fields is **distributional**: with all other
arguments fixed, its value on a boundary field depends continuously on that field in the `C^∞`
topology.  By Schwartz's kernel theorem this holds exactly when each of its multilinear components
is an integral of the boundary fields against a distributional form: for all residual arguments and
all `m₁` and `m₂` there is a distributional form `γ` on `(∂₁M)^m₁ × (∂₂M)^m₂` such that the value at
forms `α₁, …, αₘ₁` on `∂₁M` and `β₁, …, βₘ₂` on `∂₂M`, of any degrees, is
`∫ γ π₁₁*α₁ ⋯ π₁ₘ₁*αₘ₁ π₂₁*β₁ ⋯ π₂ₘ₂*βₘ₂`: see
`BVBFV.isDistributional_iff_exists_distributionalForm`.

See more: cmr-perturbative-quantum-gauge p.42
Convention: kernels are described through their functionals: by the Schwartz kernel theorem distributional forms on `Σ^m` correspond to multilinear functionals separately continuous on smooth forms, continuity being sequential at zero; formal in residual fields, any number of boundary fields. -/
def IsDistributional {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) : Prop :=
  f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
    ∀ (q : ℕ) (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      (∀ α : ℕ → formsOn P P.aPart q, TendsToZeroSmoothly (fun j => (α j).1) →
        Tendsto (fun j => f (⟨Sum.inr (Sum.inl q), α j⟩ :: l)) atTop (𝓝 0)) ∧
      (∀ β : ℕ → formsOn P P.bPart q, TendsToZeroSmoothly (fun j => (β j).1) →
        Tendsto (fun j => f (⟨Sum.inr (Sum.inr q), β j⟩ :: l)) atTop (𝓝 0))

end BVBFV

end
