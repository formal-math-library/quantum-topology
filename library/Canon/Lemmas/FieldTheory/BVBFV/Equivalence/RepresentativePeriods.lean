/-
The periods of the representatives of two gauge fixings.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.DerivativeIdentity

/-!
# Periods of representatives

The restrictions to the boundary of two representatives of a class have the same integrals against
closed forms of the boundary, their difference being exact there.

## Main results

* `BVBFV.GaugeFixing.boundaryWedgeIntegral_repA_congr`, `boundaryWedgeIntegral_repB_congr`
-/

open scoped Manifold ContDiff
open Module Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A closed form of the boundary pairs to zero with the restriction of a relatively exact form. -/
theorem boundaryWedgeIntegral_relativeExact {s : Set P.N} {p q : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθd : Manifold.extDeriv (𝓡 n) θ = 0)
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) :
    boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η) = 0 := by
  cases q with
  | zero =>
    rw [show η = 0 from hη, pullback_zero]
    exact BoundaryKernel.integral_eq_zero _ fun _ =>
      BoundaryKernel.wedgeForms_eq_zero_right rfl
  | succ q =>
    obtain ⟨σ, rfl⟩ := hη
    show boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (Manifold.extDeriv (𝓡∂ (n + 1)) σ.1)) = 0
    rw [← extDeriv_pullback σ.2.1 P.smooth_incl]
    exact boundaryWedgeIntegral_extDeriv_right hθ hθd (σ.2.1.pullback P.smooth_incl)

/-- Two closed forms of the same relative class have the same periods on closed forms of the
boundary. -/
theorem boundaryWedgeIntegral_congr_class {s : Set P.N} {hs : IsOpen s} {p q : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθd : Manifold.extDeriv (𝓡 n) θ = 0)
    {a b : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)}
    (h : P.dirichletClass ⟨s, hs⟩ q a =
      P.dirichletClass ⟨s, hs⟩ q b) :
    boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a.1.1) =
      boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl b.1.1) := by
  have h0 := boundaryWedgeIntegral_relativeExact hθ hθd
    (show (a - b).1.1 ∈ _ from (Submodule.Quotient.eq _ (x := a) (y := b)).1 h)
  rw [show (a - b).1.1 = a.1.1 + (-1 : ℝ) • b.1.1 by
      show a.1.1 - b.1.1 = _
      rw [neg_one_smul, sub_eq_add_neg],
    pullback_add, pullback_smul, boundaryWedgeIntegral, integral_wedgeForms_add_right _ hθ
      (a.1.2.1.pullback P.smooth_incl) ((b.1.2.1.pullback P.smooth_incl).const_smul _),
    integral_wedgeForms_smul_right] at h0
  unfold boundaryWedgeIntegral
  linear_combination h0

namespace GaugeFixing

variable (G G' : GaugeFixing P)

/-- **The periods of a representative of `H(M, ∂₁M)`** on closed forms of the boundary depend only
on the class. -/
theorem boundaryWedgeIntegral_repA_congr {p : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθd : Manifold.extDeriv (𝓡 n) θ = 0) (k : ℕ) (x : P.cohomologyA k) :
    boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) =
      boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G'.repA k x).1.1) :=
  boundaryWedgeIntegral_congr_class hθ hθd ((G.classA_repA k x).trans (G'.classA_repA k x).symm)

/-- **The periods of a representative of `H(M, ∂₂M)`** on closed forms of the boundary depend only
on the class. -/
theorem boundaryWedgeIntegral_repB_congr {p : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθd : Manifold.extDeriv (𝓡 n) θ = 0) (k : ℕ) (x : P.cohomologyB k) :
    boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) =
      boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G'.repB k x).1.1) :=
  boundaryWedgeIntegral_congr_class hθ hθd ((G.classB_repB k x).trans (G'.classB_repB k x).symm)

end GaugeFixing

end BVBFV
