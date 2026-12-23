/-
The weight filtrations that the hypercoverings of a variety give.
-/
import Canon.Lemmas.DeligneWeight.Pair.LogPurity
import Canon.Lemmas.DeligneWeight.Total.DeRham
import Canon.Lemmas.DeligneWeight.Total.Strict

/-!
# Independence of the hypercovering

The logarithmic forms of log pairs, filtered by the number of poles, and the singular cochains of
their open parts, with the canonical truncations, have the same weight spectral sequences.  So these
degenerate for the cones of maps of hypercoverings, and all compactified hypercoverings of a variety
give the same weight filtration.

## Main definitions

* `FurtherNotions.DeligneWeight.logToSingular`: the isomorphism of the spectral sequences.

## Main results

* `FurtherNotions.DeligneWeight.weightLE_eq`: the filtration does not depend on the hypercovering.
-/

noncomputable section

namespace FurtherNotions.DeligneWeight

/-- The logarithmic forms and the **singular cochains** with complex coefficients have the same
weight spectral sequences. -/
def logToSingular : PairFunctor.SpectralEquiv logFunctor.product (singularFunctor ℂ).pairFunctor :=
  ((PairFunctor.SpectralEquiv.ofHom _ isQuasiIso_truncatedToLog).symm.trans
    (.ofHom _ isQuasiIso_logToForms)).trans formsToSingular

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i : ℕ}

/-- Two hypercoverings with a map between them give the same weight filtration. -/
theorem HypercoveringHom.weightLE_eq {E H : CompactifiedHypercovering X (i + 1)}
    (f : HypercoveringHom E H) (k : ℕ) : E.weightLE k = H.weightLE k :=
  weightLE_eq_of_isDegenerate f ((logToSingular.cone f).isDegenerate (isDegenerate_log_cone f)) k

/-- **Independence of the hypercovering**: the compactified hypercoverings of a variety all give the
same weight filtration. -/
theorem weightLE_eq (E H : CompactifiedHypercovering X (i + 1)) (k : ℕ) :
    E.weightLE k = H.weightLE k := by
  obtain ⟨D, hD⟩ := exists_common_refinement fun b : Bool => cond b E H
  obtain ⟨f⟩ := hD true
  obtain ⟨g⟩ := hD false
  exact (f.weightLE_eq k).symm.trans (g.weightLE_eq k)

end FurtherNotions.DeligneWeight

end
