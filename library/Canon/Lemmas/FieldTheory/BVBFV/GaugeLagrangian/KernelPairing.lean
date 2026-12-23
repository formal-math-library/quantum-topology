/-
The pairing of forms through a kernel on pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorDifferential

/-!
# The pairing of two forms through a kernel

A form `η` of degree `n` on the pairs of points of a manifold of dimension `n + 1` is the kernel of
an operator `K` on forms: up to a sign, `∫ b ∧ K a` is the integral of `π₁*b ∧ η ∧ π₂*a` over the
pairs of distinct points.

## Main definitions

* `BVBFV.kernelPairing P η b a`: this integral.

This file contains auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n) (η : P.PairForm n)

/-- The forms of degree `p` on the manifold, given pointwise. -/
abbrev PolarisedManifold.PointForm (p : ℕ) : Type :=
  (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ

/-- The data with propagator `η` and without residual fields. -/
def kernelData : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := Empty
  deg := nofun
  chi := nofun
  chiDual := nofun
  eta := η

variable {p q : ℕ}

/-- The factors of `π₁*b ∧ η ∧ π₂*a`. -/
def kernelFactors (b : P.PointForm q) (a : P.PointForm p) : List (PointFactor n 2 0 P.M P.N) :=
  [.point (Sum.inl 0) q b, .edge (Sum.inl 0) (Sum.inl 1), .point (Sum.inl 1) p a]

/-- The integral of `π₁*b ∧ η ∧ π₂*a` over the pairs of distinct points. -/
def kernelPairing (b : P.PointForm q) (a : P.PointForm p) : ℂ :=
  configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
    (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ)

end BVBFV
