/-
Proof of Uhlenbeck's compactness theorem for instantons.
-/
import Canon.Gauge.MatrixBundle.FourManifold.Statements
import Canon.Lemmas.Gauge.ChartBridge.IsomorphismLimit
import Canon.Lemmas.Gauge.Compactness.EnergyLimit
import Canon.Lemmas.Gauge.Compactness.Limit
import Canon.Lemmas.Gauge.EnergyQuantization.BubbleMass
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeil
import Canon.Lemmas.Gauge.MatrixBundle.EnergyIdentity

/-!
# Proof of the compactness of instantons

The pieces are in `Canon.Lemmas.Gauge`: curvature estimates, local and global limits, the
extension over the bubble points and the quantisation of the energy lost there.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

namespace Gauge.MatrixBundle

universe u w

/-- The proof of `Gauge.MatrixBundle.uhlenbeck_compactness`.

Route: the energy measures converge along a subsequence to a measure and, off the finitely many
points where it is concentrated, `ε`-regularity gives local gauges with convergent forms
(`Gauge.Compactness.exists_convergent_gauges`).  The limit connection extends over the points by
the removable singularity theorem (`Gauge.Compactness.exists_isPunctureFilling`) to the limit
bundle, with isomorphisms off the points (`Gauge.Compactness.exists_limit`).  The energy lost at
a point is a multiple of `8π²` (`Gauge.EnergyQuantization.exists_int_bubbleMass`), so Chern–Weil
theory gives the number of the limit bundle and the bound `l ≤ k`
(`Gauge.Compactness.exists_bubble_points`).  Departure: Uhlenbeck's gauge fixing is not used.  On
small energy balls a Bernstein argument bounds all covariant derivatives of the curvature
(`Gauge.CurvatureEstimates.IsSystem.exists_covNormSq_le`), and radial gauges give the local
compactness (`Gauge.CurvatureEstimates.IsSystem.exists_subseq_specialUnitary_gauge`); the
singularity is removed by comparison with barriers and axial gauges
(`Gauge.RemovableSingularity.exists_gauge_extends_of_antiSelfDual`). -/
theorem uhlenbeck_compactness_proved {M : Type u} [TopologicalSpace M]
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
          Tendsto
            (fun n => ∫ x, f x * (A (φ n)).curvatureDensity g x ∂(Riemannian.volumeMeasure g))
            atTop
            (𝓝 ((∫ x, f x * A'.curvatureDensity g x ∂(Riemannian.volumeMeasure g)) +
              8 * Real.pi ^ 2 * ∑ s, f (p s))) := by
  have hE : ∀ n, ∫ x, (A n).curvatureDensity g x ∂(Riemannian.volumeMeasure g) =
      8 * Real.pi ^ 2 * k :=
    fun n => ((A n).integral_traceFormSq_eq_integral_curvatureDensity g (hA n)).symm.trans
      (hk.integral_eq (A n))
  obtain ⟨φ, S, μs, μ, P', A', Φ, hφ, hμs, hμ, hpos, hA', hconv⟩ :=
    Compactness.exists_limit g o A hA fun n => (hE n).le
  obtain ⟨l, p, hp, hle, htot, hlimit⟩ := Compactness.exists_bubble_points g
    (fun n => (A (φ n)).continuous_curvatureDensity g)
    (fun n => (A (φ n)).curvatureDensity_nonneg g) (A'.curvatureDensity_nonneg g) hμs hμ
    (ChartBridge.tendstoLocallyUniformlyOn_curvatureDensity_of_convergesSmoothly g
      S.finite_toSet.isClosed.isOpen_compl hconv) hpos
    (fun n => hE (φ n)) fun s _ =>
      EnergyQuantization.exists_int_bubbleMass g o Φ _ A' (fun n => hA (φ n)) hA' hconv s
  have hiso : ∀ U, U = range p → ∃ Ψ : ℕ → IsomorphismOn P' P Uᶜ,
      IsomorphismOn.ConvergesSmoothly Ψ (fun n => A (φ n)) A' := by
    intro U hU
    rw [hU, hp]
    exact ⟨Φ, hconv⟩
  obtain ⟨Ψ, hΨ⟩ := hiso _ rfl
  exact ⟨φ, l, p, P', A', Ψ, hφ, hle, hA',
    ⟨A', (A'.integral_traceFormSq_eq_integral_curvatureDensity g hA').trans htot⟩, hΨ, hlimit⟩

end Gauge.MatrixBundle
