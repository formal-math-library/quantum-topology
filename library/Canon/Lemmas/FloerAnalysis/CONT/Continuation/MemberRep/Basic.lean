/-
Definitions and first lemmas: representatives for joining families.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# Representatives for joining families: definitions and first lemmas

## Main definitions

* `FloerAnalysis.Continuation.memberRep Φ K f`: the representative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative of a section for a family of paths in time. -/
def memberRep (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) : StripRep d X :=
  (fun p => Φ (p, f p), fun p => GLUB.fibreDeriv Φ (p, f p),
    fun p => (GLUB.fibreDeriv Φ (p, f p)).inverse,
    fun p => Transverse.chartPotential Φ (K p.2) f p)

end FloerAnalysis.Continuation
