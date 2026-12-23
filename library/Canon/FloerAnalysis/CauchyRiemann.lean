/-
Cauchy-Riemann operators on the strip between Sobolev spaces.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.FloerAnalysis.TotallyReal
import Mathlib.Analysis.Complex.Basic

/-!
# Cauchy-Riemann operators on the strip

The coordinates of the strip `[0, 1] × ℝ` are `(s, t)`.

## Main definition

* `FloerAnalysis.IsCauchyRiemannOperator A D`: the bounded operator `D` from `W^{1,p}` maps with
  totally real boundary conditions to `L^p` is `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + A ξ`.
-/

open scoped ENNReal
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis

/-- The bounded linear map `D` from the maps of class `W^{1,p}` on the strip with boundary values
in `F₀` and `F₁` to `L^p` is the Cauchy-Riemann operator with the term `A` of order zero: almost
everywhere on the strip `D ξ` is `∂ξ/∂s + i ∂ξ/∂t + A ξ`, the partial derivatives being the weak
ones recorded in `ξ`.  There is at most one such map.

See more: ozsvath-szabo-holomorphic-disks p.21 ; ozsvath-szabo-holomorphic-disks p.27
Convention: `D_u` of p. 21 read in a trivialisation where the complex structure is the constant `i`: the operator `∂_s + i ∂_t`, twice the `∂̄` of `s + i t`, plus any real linear term of order zero, with no exponential weight. -/
def IsCauchyRiemannOperator {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) : Prop :=
  ∀ ξ : stripBoundarySpace F₀ F₁ p, ⇑(D ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
    ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).2.1 +
      Complex.I •
        ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).2.2 +
      A x ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1

end FloerAnalysis
