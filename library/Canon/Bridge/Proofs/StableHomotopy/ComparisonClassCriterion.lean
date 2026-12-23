import Canon.Lemmas.StableHomotopy.SpanTheories

/-!
# When the comparison of stable and reflection positive classes is a bijection

A class on the stable span is its positive component, so the comparison map (8.18) is bijective as
soon as restriction from the stable span to the span of dimension `n` is bijective.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.exists_bijective_comparisonClass_of`: the criterion.
-/

noncomputable section

open CategoryTheory

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The comparison map (8.18) is bijective when restriction along the stabilization map of spans is
bijective. -/
theorem exists_bijective_comparisonClass_of (L : T.ReflectionLift) (J : SequentialSpectrum.{0})
    (hres : Function.Bijective (PositivitySpan.restrict L.stageToStableSpan :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.stableSpan
        (targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J)) → _)) :
    ∃ c : SequentialSpectrum.HomotopyClasses T.madsenTillmann
        (SequentialSpectrum.suspension^[m + 1 + 1] J) → L.SpanTheoryClasses J,
      (∀ u x, L.IsSpanComparisonClass u x ↔ c u = x) ∧ Function.Bijective c :=
  ⟨L.comparisonMap, fun _ _ => Iff.rfl, hres.comp (L.stableClassesEquiv _).symm.bijective⟩

end SymmetryType.Stabilization.ReflectionLift
