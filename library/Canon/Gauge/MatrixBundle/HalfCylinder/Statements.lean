/-
Exponential decay of instantons on a half cylinder.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Exponential decay of instantons

The statement that instantons of finite energy on `Y × [0, ∞)` converge exponentially fast to
flat connections when all of these are non-degenerate.
-/

open Bundle
open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator

namespace Gauge.MatrixBundle.HalfCylinderConnection

universe u w

/-- **Exponential decay of instantons.**  On a closed oriented Riemannian three-manifold `Y`, let
`P` be an `SU(2)`- or `SO(3)`-bundle all of whose flat connections `ρ` have `H¹(Y; ad ρ) = 0`.
Every anti-self-dual connection of finite energy on the pull-back of `P` to `Y × [0, ∞)` is gauge
equivalent to one that converges exponentially fast with all derivatives to a flat connection
on `P`.

Catalogue: qt-thm-w-step-exponential-decay-of-instantons -/
theorem exponential_decay_of_instantons {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) :
    (∀ P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ ρ : P.Connection, ρ.IsFlat → Subsingleton (ρ.twistedCohomology 1)) →
      ∀ A : HalfCylinderConnection P, A.IsAntiSelfDual g o → A.energy g < (⊤ : ℝ≥0∞) →
        ∃ (A' : HalfCylinderConnection P) (ρ : P.Connection),
          ρ.IsFlat ∧ A.GaugeEquivalent A' ∧ A'.ConvergesExponentially ρ) ∧
    (∀ P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      (∀ ρ : P.Connection, ρ.IsFlat → Subsingleton (ρ.twistedCohomology 1)) →
      ∀ A : HalfCylinderConnection P, A.IsAntiSelfDual g o → A.energy g < (⊤ : ℝ≥0∞) →
        ∃ (A' : HalfCylinderConnection P) (ρ : P.Connection),
          ρ.IsFlat ∧ A.GaugeEquivalent A' ∧ A'.ConvergesExponentially ρ) :=
  sorry

end Gauge.MatrixBundle.HalfCylinderConnection
