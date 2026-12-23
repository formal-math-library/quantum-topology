/-
The fibre integral over the redundant residual fields of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.FieldTheory.BVBFV.SymplecticComplex

/-!
# The fibre integral for the seam

A half-density `T exp S` on the residual fields of two pieces, with `S` quadratic of degree zero
and equal to `i/ħ` times the form of the seam on residual fields, has exactly one fibre integral
over every Lagrangian of the redundant fields on which that form is nondegenerate.

## Main results

* `BVBFV.BoundaryGluing.isEvenForm_seamForm`
* `BVBFV.BoundaryGluing.existsUnique_isPushforward`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- The form of the seam is graded symmetric of even degree. -/
theorem isEvenForm_seamForm : IsEvenForm (seamForm G G₁ G₂) :=
  ⟨G.seamBilin, G.seamForm_eq G₁ G₂, fun g h x y => ⟨G.seamBilin_symm g h x y, fun hne => by
    rw [G.add_eq_zero_of_seamBilin_ne_zero hne]; exact Even.zero⟩⟩

/-- **The fibre integral over the redundant residual fields exists and is unique.** -/
theorem existsUnique_isPushforward {B : GradedSpace.{0}} {ħ : ℝ}
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b₀ : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    {S : List ((GradedSpace.ofDegrees (PairResidual P₁ P₂)).prod B).Point → ℂ}
    {T : GradedBasis (PairResidual P₁ P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) →
      List ((GradedSpace.ofDegrees (PairResidual P₁ P₂)).prod B).Point → ℂ}
    (hb : IsOddSymplectic (pairForm b₁ b₂)) (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, pairForm b₁ b₂ g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hΨ : IsHalfDensity Ψ) (hΨT : ∀ v, Ψ v = T v • exp S) (hS : S ∈ formalFunctionals _ ℂ)
    (hħ : ħ ≠ 0) (hdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hres : ∀ g h (x : PairResidual P₁ P₂ g) (y : PairResidual P₁ P₂ h),
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (seamForm G G₁ G₂ g h x y : ℂ))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h x w = 0) → x = 0) :
    ∃! Ψ₀, IsPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) ħ Ψ Ψ₀ :=
  let ⟨Ψ₀, h⟩ := exists_isPushforward_exp hb hb₀ hΦ hL hħ hS hdeg h2
    (fun g h x _ y _ => hres g h x y) hnd (G.isEvenForm_seamForm G₁ G₂) hΨ T hΨT
  ⟨Ψ₀, h, fun _ h' => h.unique h'⟩

end BVBFV.BoundaryGluing
