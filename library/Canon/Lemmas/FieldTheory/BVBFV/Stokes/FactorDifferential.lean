/-
The differential of each regular factor and the faces of a product of regular factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StrataSum

/-!
# Stokes' formula with faces for any product of regular factors

The exterior derivative of a regular factor is regular: at two points the derivative of a form
smooth on the two-point space is again smooth there.  So the integral of the differential of a
product of regular factors is the sum of its faces, the cutoff weights having their limits at the
single strata.

* `BVBFV.PointFactor.differential`: the exterior derivative of a factor.
* `BVBFV.configurationIntegral_differentialProduct_eq_sum_stratumFace`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- The derivative of a form smooth on the two-point space is smooth there. -/
theorem IsSmoothOnTwoPoints.extDeriv {q : ℕ} {f : P.PairForm q} (hf : IsSmoothOnTwoPoints P f) :
    IsSmoothOnTwoPoints P (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f) :=
  isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hf).extDeriv isOpen_univ)

variable (G) in
/-- The exterior derivative of a factor. -/
def PointFactor.differential : PointFactor n k m P.M P.N → PointFactor n k m P.M P.N
  | .point p q f => .point p (q + 1) (Manifold.extDeriv (𝓡∂ (n + 1)) f)
  | .boundary b q f => .boundary b (q + 1) (Manifold.extDeriv (𝓡 n) f)
  | .edge p p' =>
      .pair p p' (n + 1) (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta)
  | .pair p p' q f => .pair p p' (q + 1) (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f)

/-- A factor has its exterior derivative as differential. -/
theorem PointFactor.hasDifferential_differential (j : PointFactor n k m P.M P.N) :
    j.HasDifferential G (j.differential G) := by
  cases j with
  | point p q f => exact .point p q f
  | boundary b q f => exact .boundary b q f
  | edge p p' => exact .edge p p' _ fun _ _ => rfl
  | pair p p' q f => exact .pair p p' q f _ fun _ _ => rfl

/-- The exterior derivative of a regular factor is regular. -/
theorem PointFactor.IsRegular.differential (heta : IsSmoothOnTwoPoints P G.eta)
    {j : PointFactor n k m P.M P.N} (hj : j.IsRegular) : (j.differential G).IsRegular := by
  cases j with
  | point p q f => exact IsSmoothForm.extDeriv hj
  | boundary b q f => exact IsSmoothForm.extDeriv hj
  | edge p p' => exact ⟨hj, heta.extDeriv⟩
  | pair p p' q f => exact ⟨hj.1, hj.2.extDeriv⟩

variable {S : List (PointFactor n k m P.M P.N)} (hincl : G.incl = P.incl)
  (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
  (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
  (hmeet : n ≠ 0 → ∀ j ∈ S, ∀ b b', j.pointPair = some (Sum.inr b, Sum.inr b') →
    ∀ y : Fin m → P.N, y b = y b' →
      ∃ b₀ q f, PointFactor.boundary b₀ q f ∈ S ∧ ∀ᶠ z in 𝓝 (y b₀), f z = 0)
  {Q : Stratum k m → PointFunction k m P.M P.N}
  (hQ : ∀ T, (Q T).IsSmooth (n := n))
  (hQ0 : ∀ T x y, 0 ≤ (Q T).eval G.incl x y ∧
    ((Q T).eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P T))
  (hlim : ∀ T (f : (Fin k → P.M) × (Fin m → P.N) → ℝ), Continuous f →
    (∀ z ∈ Stratum.locus P T, z ∉ Stratum.genericLocus P T → f =ᶠ[𝓝 z] 0) →
    Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (f (x, y) : ℂ) * covectorProduct G S ((Q T).comp (faceCutoff ε)) x y w)
      (𝓝[>] 0) (𝓝 (-stratumFace G S T f)))
  (hface : ∀ T, IsStratumFaceIntegrable G S T)

include hincl heta hS hdeg hmeet hQ hQ0 hlim hface

/-- **The integral of the differential of a product of regular factors is the sum of its
faces.** -/
theorem configurationIntegral_differentialProduct_eq_sum_stratumFace :
    configurationIntegral P.orientation P.boundaryOrientation
        (differentialProduct G S (PointFactor.differential G)) =
      ∑ T : Stratum k m, stratumFace G S T fun _ => 1 :=
  configurationIntegral_eq_sum_stratumFace hincl heta hS
    (isConfigurationIntegrable_differentialProduct hincl heta hS
      fun j hj => (hS j hj).differential heta)
    (fun φ hφ hφ0 => configurationIntegral_factor_stokes hincl heta hS
      (fun j _ => j.hasDifferential_differential)
      (fun j hj => (hS j hj).differential heta) hdeg hmeet φ hφ hφ0)
    hQ hQ0 hlim hface

end BVBFV
