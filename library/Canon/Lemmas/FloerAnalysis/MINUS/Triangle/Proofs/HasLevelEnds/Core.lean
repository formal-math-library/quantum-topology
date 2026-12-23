/-
The ends of the triangles of each multiplicity at good paths and regular families.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FloerAnalysis.TRI.RegularFamilies

/-!
# Discs are not negative at a basepoint

* `FloerAnalysis.MultiAnalyticData.disc_nonneg_basepoint`: the discs of a path of the data are not
  negative at a basepoint.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The discs of a path of the data are not negative at a basepoint. -/
theorem disc_nonneg_basepoint (m : Fin D.k) (hij : i ≠ j)
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (x y : D.Generator i j) (t : Degeneration.Disc (D.curve i) (D.curve j) P x y) (n : ℤ)
    (hn : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 n) :
    0 ≤ n := by
  obtain ⟨⟨φ, hφ⟩, A, u, hu, rfl⟩ := t
  exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData hP hu
    ((D.pair i j hij).w_notMem m) hn

end MultiAnalyticData

end FloerAnalysis
