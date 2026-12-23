/-
The integral of a form over a face of a configuration space.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.FaceIntegral.Limit
import Mathlib.Data.Fintype.Sort

/-!
# Integrals over the faces in the bulk

The compactified configuration space of points of a manifold `M` and of its boundary has a face for
every set of at least two points of `M`: there they come together at an interior point.  By Stokes'
theorem the integral of the differential of a form is the sum of its integrals over all faces.

## Main definitions

* `FieldTheoryResults.BVBFV.faceIntegral`: the integral of a form over such a face.
-/

open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n : ℕ} {P : PolarisedManifold n} {k m : ℕ}

/-- The integral of the limit of the form `θ` at a face over the relative positions of the points
that come together: the unit sphere. -/
def fibreValue {j r : ℕ} (e : Fin (j + 2) ⊕ Fin r ≃ Fin k)
    (θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m))
    (x : Fin (r + 1) → P.M) (y : Fin m → P.N) {q : ℕ}
    (w : Fin q → ConfigurationVector n (r + 1) m) : ℝ :=
  let N := j * (n + 1) + n
  chartSign P (x 0) ^ (j + 1) * Manifold.integral (𝓡 N) (Manifold.sphereOrientation N)
    (Manifold.pullback (𝓡 N) 𝓘(ℝ, RelativePositions n j)
      (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 → RelativePositions n j)
      (faceLimit e θ x y w))

/-- The **integral of the form `θ` over a face** of the compactified configuration space of `k`
points of `M` and `m` points of `∂M`: the face where the points `s` come together at an interior
point of `M`.

On a closed manifold these integrals add up to that of the differential of `θ`, for a product of
forms: Stokes' theorem `FieldTheoryResults.BVBFV.configurationIntegral_configurationDifferential`.  For fewer
than two points there is no face, and the value is zero; for a form without a limit at the face it
is arbitrary.

See more: cmr-perturbative-quantum-gauge p.59 -/
def faceIntegral (θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m))
    (s : Finset (Fin k)) : ℂ :=
  if h : 2 ≤ s.card then
    -(-1) ^ ((n + 1) * (s.card - 1 + {p ∈ sᶜ ×ˢ s | p.1 < p.2}.card)) *
      configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (fibreValue (finSumEquivOfFinset (Nat.sub_add_cancel h).symm rfl) θ x y w : ℂ)
  else 0

end FieldTheoryResults.BVBFV
