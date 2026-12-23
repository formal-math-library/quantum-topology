/-
The state is symmetric in the letters of composite fields.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.LetterSwap

/-!
# Symmetry of the state in the letters of composite fields

## Main results

* `BVBFV.isWordSymmetric_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {ι : Type}

/-- **The state is symmetric in the letters of composite fields.** -/
theorem isWordSymmetric_feynmanState (V : Interaction n M ι) (G : GaugeData n M N)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) :
    IsWordSymmetric G (feynmanState V G oM oN) :=
  fun pre post inA u v a b q α => feynmanState_letterSwap pre post inA u v b a q α oM oN hdeg

/-- The state of a gauge fixing is symmetric in the letters of composite fields. -/
theorem isWordSymmetric_feynmanState_gaugeData {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) (V : Interaction n P.M ι) :
    IsWordSymmetric c.gaugeData
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) :=
  isWordSymmetric_feynmanState V _ (fun (r : Σ p : Fin (n + 2), Fin (c.rank p)) => Nat.le_of_lt_succ r.1.2) _ _

end BVBFV
