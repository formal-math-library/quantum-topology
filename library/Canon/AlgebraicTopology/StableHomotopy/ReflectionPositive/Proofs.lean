import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive.Statements
import Canon.Bridge.Proofs.StableHomotopy.StabilizationExists
import Canon.Lemmas.Supplements.ReflectionPositive.Proofs.EveryTarget

/-!
# Reflection positive continuous invertible theories: proof

The proof of Freed–Hopkins, Remark 8.39: the comparison map (8.18) exists and is bijective, in
dimension one exactly if `ρ_1` is onto `O(1)`.

## Main results

* `SymmetryType.Stabilization.ReflectionLift.exists_bijective_comparisonClass_proved`
-/

noncomputable section

open CategoryTheory FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

/-- A spectrum is `Iℤ(1)` exactly if it is isomorphic to `andersonDual` in the stable homotopy
category. -/
theorem isAndersonDual_iff_nonempty_iso (J : SequentialSpectrum.{0}) :
    J.IsAndersonDual 0 ↔ Nonempty (SequentialSpectrum.weakEquivalences.Q.obj J ≅
      SequentialSpectrum.weakEquivalences.Q.obj andersonDual) := by
  refine ⟨nonempty_iso_andersonDual, fun ⟨e⟩ => ?_⟩
  obtain ⟨K, I, θ, ε, f, hK, hc, hI, hf, ⟨i⟩⟩ := isAndersonDual_andersonDual
  exact ⟨K, I, θ, ε, f, hK, hc, hI, hf, ⟨e ≪≫ i⟩⟩

/-- The proof of Freed–Hopkins, Remark 8.39.

Route: a stabilization exists by `SymmetryType.nonempty_stabilization`, it has one lift of the
reflection, and the target is the Anderson dual, which is unique by
`isAndersonDual_iff_nonempty_iso`. The components of the space of theories are classes of maps of
spans, by `FurtherNotions.TheorySpaces.theoryClass`, and (8.18) acts on them as
`SymmetryType.Stabilization.ReflectionLift.comparisonMap`, by
`isImageUnder_comparisonInto_iff_comparisonMap_eq`. It is bijective by Theorem 8.20, which is
`bijective_restrict_toStableSpan`, and for `n = 1` and `ρ_1` not onto it is not, by
`FurtherNotions.RotationSymmetry.not_bijective_comparisonMap`. Departure: Theorem 8.20 is proved on
classes of maps of spans, for models of the Thom spectra by one-point compactified fibres, to which
the spans are compared by weak equivalences and the homotopies
`SymmetryType.Stabilization.ReflectionLift.lineHomotopy`; there Corollary 7.33,
`bijOn_restriction_isTypeP_of_isAndersonDual`, takes the place of the induction of Propositions 8.46
and 8.49, and an equator of the sphere, in `isTypeP_toBulk`, that of the transfer of Lemma 8.52;
Lemma 8.48 is the vanishing used in `eq_of_forget_of_restrict` and
`Canon.StableHomotopy.StableSymmetryType.Splitting.eq_of_toBulk_eq_of_toPositive_eq`, which take the
place of the pullback square (8.43). -/
theorem exists_bijective_comparisonClass_proved {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (S : SymmetryType (m + 1) H) :
    (2 ≤ m → Nonempty S.Stabilization) ∧
      (∀ J : SequentialSpectrum.{0}, J.IsAndersonDual 0 ↔
        Nonempty (SequentialSpectrum.weakEquivalences.Q.obj J ≅
          SequentialSpectrum.weakEquivalences.Q.obj andersonDual)) ∧
      ∀ T : S.Stabilization, Nonempty (Unique T.ReflectionLift) ∧
        ∃ c : (SequentialSpectrum.weakEquivalences.Q.obj T.madsenTillmann ⟶
            SequentialSpectrum.weakEquivalences.Q.obj
              (SequentialSpectrum.suspension^[m + 1 + 1] andersonDual)) →
            SSet.π₀ (reflectionPositiveTheories T),
          (∀ u x, c u = x ↔ IsComparisonClass u x) ∧
            (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) :=
  ⟨fun hm => S.nonempty_stabilization (by omega), isAndersonDual_iff_nonempty_iso,
    fun T => ⟨⟨⟨⟨T.reflectionLift⟩, fun _ => Subsingleton.elim _ _⟩⟩,
      Supplements.exists_bijective_isComparisonClass_iff T⟩⟩

end SymmetryType.Stabilization.ReflectionLift
