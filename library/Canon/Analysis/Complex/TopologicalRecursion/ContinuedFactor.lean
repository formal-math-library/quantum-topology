/-
The branch of the square root in the non-perturbative series.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# The branch of the non-perturbative root

Borot and Eynard compare the coloured Jones polynomials with the square root of a kernel.  It is
`exp (∑_(χ ≥ -1) ħ^χ j_χ(p))` with `j_(-1) = ∫_o^p v du`, and so it is a function of the point `p`
that is continued from the base point `o`.  This leaves one sign for all `ħ`, and not one for each.

## Main definition

* `TopologicalRecursion.IsContinuedFactor`: the branch of the number in front of the series.
-/

noncomputable section

open Set
open scoped Manifold

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

/-- The number `r` in `J^np(p) = r T` is `exp (ħ⁻¹ ∫ v du) E ρ(1)`, where the integral is over the
path `γ` from `o` to `p`, and `ρ` is the square root of `ϑ(ζ + a) / ϑ(ζ)` that is continued along the
path from the value `1` at `o`.  Here `a` is the integral of the holomorphic forms over the part of
the path and over its image under the involution `σ`.

The factor `E` is the root of the prime forms.  If it is the same for all `ħ`, then the roots for all
`ħ` have one sign in common: at a ramification point `o` exactly one of `r` and `-r` is of this form,
unless the theta function vanishes on the way
(`TopologicalRecursion.exists_forall_existsUnique_isContinuedFactor`).

See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.27 -/
def IsContinuedFactor (S : EynardOrantin.SpectralCurve x ℓ A B) (η : Fin g → X → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : X → X) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
    (γ : ℝ → X) (v : ℝ → ℂ) (E ħ r : ℂ) : Prop :=
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  let a (s : ℝ) (i : Fin g) : ℂ :=
    (∫ t in (0 : ℝ)..s, formAlong (η i) γ t) + ∫ t in (0 : ℝ)..s, formAlong (η i) (σ ∘ γ) t
  ∃ ρ : ℝ → ℂ, ContinuousOn ρ (Icc 0 1) ∧ ρ 0 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ρ s ^ 2 = RiemannSurface.thetaWithCharacteristic τ μ ν (ζ + a s) /
      RiemannSurface.thetaWithCharacteristic τ μ ν ζ) ∧
    r = Complex.exp (action γ v / ħ) * E * ρ 1

end TopologicalRecursion

end
