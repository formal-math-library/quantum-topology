import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Aarhus.Statements

/-!
# The Århus integral and the LMO invariant

The Århus integral is the LMO invariant, normalised by the order of the first homology, after
part III of Bar-Natan, Garoufalidis, Rozansky and Thurston.

## Main results

* `Aarhus.integral_eq_lmo_proved`
-/

open scoped Manifold
open Metric

namespace Aarhus

open Jacobi

/-- The Århus integral is the LMO invariant normalised by the order of the first homology.

Route: part III of the source.  The map `j_n` after the symmetrisation is negative-dimensional
integration (its lemma on p. 42; `Jacobi.closedValue_of`), with values in `A(∅)` up to degree `n`,
where the sums over all pairings of `2n + 2` legs vanish if a circle counts `-2n` (Lemma 3.3 of Le,
Murakami and Ohtsuki; `Jacobi.Space.leglessClass_joinAllPairings`).  The main proposition (p. 43;
`Jacobi.sum_closedValue_eq_integral`) is proved by integration by parts
(`Canon.FiniteType.LeggedGraph.gaussValue_eq_smul_wick`,
`Canon.FiniteType.LeggedGraph.gaussScalar_eq_det`) in place of translations and a count of loops;
the relations `O_n` and `P_{n+1}` add none between diagrams of degree at most `n`, which the source
takes from Le, Murakami and Ohtsuki (p. 42; `Jacobi.Space.leglessClass_joinAllPairings`).
Applied to `σ Ž(T)` it gives `[ι_n Ž(L)] = det(-Λ)^n ∫ σ Ž(T)` by the closing theorem
(`Aarhus.isReducedClosure_of_closesTo`; the source starts from string links on both sides, p. 41)
and the framing lift (`Aarhus.jMap_checkedStringLinkIntegral`); with the two unknots `Ω_n` is
`|det Λ|^n` times the class of the integral (`Aarhus.omega_eq_smul`), and `|det Λ|` is the order of
the first homology (`Aarhus.natAbs_det_linkingMatrix`).  Two presentations of one manifold are
compared by the invariance of the LMO invariant (`LMO.omega_eq_of_homeomorphPreserves_proved`). -/
theorem integral_eq_lmo_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃ z, IsValue M z) ∧ (∃ w, LMO.IsValue M w) ∧
      ∀ z w : Space.Completed ℂ, IsValue M z → LMO.IsValue M w → ∀ n : ℕ,
        GradedCompletion.component _ n z =
          (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n • GradedCompletion.component _ n w :=
  integral_eq_lmo_of isReducedClosure_of_closesTo M hM

end Aarhus
