import Canon.Lemmas.Checks.Cases.HyperellipticCurve
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TopologicalGenus

/-!
# Smooth projective curves of every genus

The hyperelliptic curve of genus `g` over `ℂ`, whose complex points form the closed orientable
surface of genus `g`, has genus `g` as a curve.

## Main results

* `Checks.HyperellipticCurve.exists_curveGenus_eq`: there is a curve of every genus.
-/

open CategoryTheory AlgebraicGeometry SatakeTheory.MainEquivalence

namespace Checks.HyperellipticCurve

/-- **There is a smooth projective curve of every genus** over `ℂ`. -/
theorem exists_curveGenus_eq (g : ℕ) : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom), curveGenus X = g := by
  have := isSmoothProjectiveCurve_scheme g
  obtain ⟨e⟩ := nonempty_homeomorph g
  exact ⟨scheme g, this, curveGenus_eq_of_isOfType
    ((FloerAnalysis.Diag.Hyperelliptic.isOfType g).of_homeomorph e.symm)⟩

end Checks.HyperellipticCurve
