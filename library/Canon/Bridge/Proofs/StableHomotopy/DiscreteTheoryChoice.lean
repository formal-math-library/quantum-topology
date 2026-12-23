import Canon.Bridge.Proofs.StableHomotopy.BordismFiniteness
import Canon.Bridge.Proofs.StableHomotopy.ComparisonClassCriterion
import Canon.Bridge.Proofs.StableHomotopy.DiscreteClassification
import Canon.Bridge.Proofs.StableHomotopy.RealExponential
import Canon.Bridge.Proofs.StableHomotopy.SpanSoftComparison
import Canon.Bridge.Proofs.StableHomotopy.StageLineHomotopy
import Canon.Lemmas.StableHomotopy.SpanTheories
import Canon.Lemmas.SymmetryType.StableSpanInclusion

/-!
# The choice of the exponential sequence

Every spectrum that is `I_{ℤ(1)}` has a real exponential sequence in each degree, and any two
such sequences cut out the same deformation classes of discrete reflection positive theories.

## Main results

* `SymmetryType.Stabilization.ReflectionLift.exists_spanDeformationClasses_eq`: there is a sequence,
  and every other one gives the same deformation classes.
-/

noncomputable section

namespace SymmetryType.Stabilization.ReflectionLift

open CategoryTheory

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

/-- The choice of the exponential sequence is harmless: for a target that is `I_{ℤ(1)}` there is
one, and any two give the same deformation classes, those that come from classes of finite
order. -/
theorem exists_spanDeformationClasses_eq (hS : m = 0 → Function.Surjective S.ρ)
    (hJ : J.IsAndersonDual 0) :
    ∃ E : GSpectrum.RealExponentialSequence J (m + 1 + 1), ∀ E',
      L.SpanDeformationClasses E' = L.SpanDeformationClasses E := by
  obtain ⟨E⟩ := SequentialSpectrum.IsAndersonDual.nonempty_realExponentialSequence hJ (m + 1 + 1)
  refine ⟨E, fun E' => ?_⟩
  obtain ⟨C, i, hi, -⟩ := E.exists_inclusion
  obtain ⟨c, hc, hbij⟩ :=
    L.exists_bijective_comparisonClass_of J
      (L.bijective_restrict_toStableSpan_of_homotopies L.lineHomotopy L.lineHomotopy_pathEval_zero
        L.lineHomotopy_pathEval_one L.splitMap_lineHomotopy hS hi.1)
  have h := L.image_isOfFinAddOrder_eq_spanDeformationClasses hi.1
    L.borelWeakEquivalences_stableSpan_incl L.borelWeakEquivalences_stableSpan_proj
    T.charactersHaveLogarithms_madsenTillmann hc hbij.2
  exact (h E').symm.trans (h E)

end SymmetryType.Stabilization.ReflectionLift
