/-
Uhlenbeck's compactness theorem for anti-self-dual connections.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Gauge.MatrixBundle.Isomorphism

/-!
# Compactness of instantons

The statement that a sequence of instantons on a fixed `SU(2)`-bundle has a subsequence which
converges away from finitely many points, at which multiples of `8π²` of energy concentrate.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

namespace Gauge.MatrixBundle

universe u w

/-- **Uhlenbeck compactness.**  Let `A n` be anti-self-dual connections on an `SU(2)`-bundle of
second Chern number `k` over a closed oriented Riemannian four-manifold.  A subsequence has `l ≤ k`
points, repetitions allowed, an anti-self-dual connection `A'` on a bundle of number `k - l`, and
isomorphisms off the points under which it converges to `A'` with all derivatives on compact
sets; the energy densities converge, against continuous functions, to that of `A'` plus `8π²`
times the point masses.

Catalogue: qt-thm-w-step-uhlenbeck-compactness -/
theorem uhlenbeck_compactness {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M)
    (P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (k : ℤ)
    (hk : P.HasSecondChernNumber o k) (A : ℕ → P.Connection)
    (hA : ∀ n, (A n).IsAntiSelfDual g o) :
    ∃ (φ : ℕ → ℕ) (l : ℕ) (p : Fin l → M)
      (P' : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (A' : P'.Connection) (Φ : ℕ → IsomorphismOn P' P (range p)ᶜ),
      StrictMono φ ∧ (l : ℤ) ≤ k ∧ A'.IsAntiSelfDual g o ∧ P'.HasSecondChernNumber o (k - l) ∧
        IsomorphismOn.ConvergesSmoothly Φ (fun n => A (φ n)) A' ∧
        ∀ f : M → ℝ, Continuous f →
          Tendsto (fun n => ∫ x, f x * (A (φ n)).curvatureDensity g x ∂Riemannian.volumeMeasure g)
            atTop
            (𝓝 ((∫ x, f x * A'.curvatureDensity g x ∂Riemannian.volumeMeasure g) +
              8 * Real.pi ^ 2 * ∑ s, f (p s))) :=
  sorry

end Gauge.MatrixBundle
