/-
The configuration space invariant of a knot as a substitution in its Kontsevich integral, before
the one-term relation.
-/
import Canon.Jacobi.ChordSubstitution.Statements
import Canon.Lemmas.Jacobi.ChordSubstitution.AssemblyPolygon
import Canon.Lemmas.Jacobi.ChordSubstitution.Core.RingFamily
import Canon.Lemmas.Jacobi.Ring.PieceFamily
import Canon.Lemmas.Jacobi.Ring.SumPattern

/-!
# The comparison before the one-term relation

* `Jacobi.exists_anomaly_comparison`
-/

open scoped Manifold

-- The statements are elaborated with `ℝ³` charted over itself and with `ℂ` a normed ring as a
-- field; the imports of the proof offer other paths to both.
attribute [local instance 2000] chartedSpaceSelf
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Jacobi

/-- The corrected series of every knot is the substitution, for the series of the anomaly, of its
Kontsevich integral, before the one-term relation. -/
theorem exists_anomaly_comparison :
    ∃ β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  obtain ⟨m, u, hu, hu1, hlimit⟩ := ThinRing.exists_ring_limit
    ThinRing.isDensityFamily_movingPieceDensity
    fun R d s hs D hD hl => ThinRing.tendsto_knotConfigurationIntegral_circleSum R D hD hl
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))
  exact exists_comparison_of_polygon_limit hu hu1 hlimit

end Jacobi
