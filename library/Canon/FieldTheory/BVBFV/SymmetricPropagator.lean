/-
Propagators that are symmetric under the exchange of the two points.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing

/-!
# Symmetric singularities of propagators

The propagator of a metric changes under the exchange `T` of the two points by the sign `(-1) ^ d`
and by the passage to the opposite boundary conditions.  Two propagators of one metric with
different boundary conditions differ by a smooth form in the interior, so `η - (-1) ^ d T*η` has no
singularity there; the same holds for propagators made by image charges.

## Main definitions

* `BVBFV.IsSymmetricUpToSmooth η`: the defect of the symmetry extends smoothly across the
  diagonal of the interior.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A form `η` of degree `d - 1` on pairs of points of `M`, `d = n + 1`, is **symmetric up to a
smooth form**: off the diagonal `η - (-1) ^ d T*η`, `T` the exchange of the two points, is the
restriction of a form which is smooth at the diagonal of the interior of `M`.

See more: cmr-perturbative-quantum-gauge p.40
Convention: the source's exact `T`-symmetry needs the propagator of the opposite boundary conditions for the same metric; kept is what it says of one propagator, the two differing by a form smooth in the interior. -/
def IsSymmetricUpToSmooth (η : P.PairForm n) : Prop :=
  ∃ D : P.PairForm n,
    (∀ x : P.M, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ContDiffAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D)
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x))) ∧
    ∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w,
      D x w = η x w - (-1) ^ (n + 1) * η x.swap fun i => ((w i).2, (w i).1)

end BVBFV
