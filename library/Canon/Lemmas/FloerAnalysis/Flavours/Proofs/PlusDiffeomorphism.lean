/-
Diffeomorphic diagrams are plus equivalent.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPersistence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation

/-!
# Plus equivalence under diffeomorphisms

The counts do not depend on the data or the path and persist along a deformation of the complex
structure, so diffeomorphic admissible diagrams with one basepoint are plus equivalent
(Ozsváth and Szabó, Holomorphic disks, Theorem 7.1 and p.50).

## Main results

* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_diffeomorphism`: diffeomorphisms.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- **Diffeomorphic admissible diagrams with one basepoint are plus equivalent**: the case of
diffeomorphisms of the inputs of the invariance along moves. -/
theorem arePlusEquivalent_of_diffeomorphism (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hk : D.k = 1) (hD : D.IsAdmissible)
    (he : D.IsPointedDiffeomorphism D' e) : ArePlusEquivalent D D' :=
  arePlusEquivalent_of_isPointedDiffeomorphism hasPlusPersistence hk hD e he

end FloerAnalysis.FlavourLevels

end
