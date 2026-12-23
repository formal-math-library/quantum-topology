import Canon.AlgebraicTopology.StableHomotopy.DiscreteReflectionPositive.Statements
import Canon.Bridge.Proofs.StableHomotopy.StabilizationExists
import Canon.Lemmas.Supplements.ReflectionPositive.Proofs.EveryTarget

/-!
# The classification of reflection positive invertible theories: proof

The proof of Freed–Hopkins, Theorem 1.1, with the symmetry types in dimension one for which it holds.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.bijective_comparison_and_image_torsion_proved`
-/

open CategoryTheory FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

/-- The proof of Freed–Hopkins, Theorem 1.1.

Route: the source deduces the theorem from (8.22) and Proposition 8.26. The components of the space
of theories are classes of maps of spans by `theoryClass`, and the comparison is `comparisonMap`
there; it is bijective, (8.22), by Proposition 8.2, `borelWeakEquivalences_stableSpan_incl`, and
Theorem 8.20, `bijective_restrict_toStableSpan`, as for Remark 8.39; the target is the Anderson dual
by `isAndersonDual_andersonDual`. Proposition 8.26 is
`image_isOfFinAddOrder_eq_spanDeformationClasses`: a class of finite order gives a discrete theory
by `mem_spanDeformationClasses_of_isOfFinAddOrder`, as the target `Σⁿ⁺¹ Hℂ` of (8.25) is uniquely
divisible. For the converse there is a departure: the rational injectivity of Lemma 7.39 is replaced
by `homotopyGroupMap_eq_one_of_mem_spanDeformationClasses`, a class that gives a discrete theory is
zero on `π_{n+1} MTH`, and `isOfFinAddOrder_of_homotopyGroupMap_eq_one`: it then comes from a
character of `π_n MTH`, of which a positive power has a logarithm by
`charactersHaveLogarithms_madsenTillmann`. For `n = 1` and `ρ_1` not onto `O(1)` both claims, as we formalise them, fail in Lean,
as some discrete theory does not come from a stable one:
`exists_mem_deformationClasses_notMem_range`. -/
theorem bijective_comparison_and_image_torsion_proved {m : ℕ} {H : Type} [Group H]
    [TopologicalSpace H] (S : SymmetryType (m + 1) H) :
    (2 ≤ m → Nonempty S.Stabilization) ∧
      ∀ T : S.Stabilization,
        ∃ c : (SequentialSpectrum.weakEquivalences.Q.obj T.madsenTillmann ⟶
            SequentialSpectrum.weakEquivalences.Q.obj
              (SequentialSpectrum.suspension^[m + 1 + 1] andersonDual)) →
            SSet.π₀ (reflectionPositiveTheories T),
          (∀ u x, c u = x ↔ IsComparisonClass u x) ∧
            (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) ∧
              (c '' {u | IsOfFinAddOrder u} = DeformationClasses T ↔
                1 ≤ m ∨ Function.Surjective S.ρ) := by
  refine ⟨fun hm => S.nonempty_stabilization (by omega), fun T => ?_⟩
  obtain ⟨c, hc, hb⟩ := Supplements.exists_bijective_isComparisonClass_iff T
  refine ⟨c, hc, hb, fun h => or_iff_not_imp_left.2 fun hm => ?_, fun hS => Set.ext fun x => ?_⟩
  · obtain rfl : m = 0 := by omega
    by_contra hS
    exact FurtherNotions.RotationSymmetry.image_isOfFinAddOrder_ne_deformationClasses hS hc h
  let L := T.reflectionLift
  refine Iff.trans ?_ (mem_liftableClasses_iff_mem_spanDeformationClasses L _ x).symm
  rw [← L.image_isOfFinAddOrder_eq_spanDeformationClasses isAndersonDual_andersonDual
    L.borelWeakEquivalences_stableSpan_incl L.borelWeakEquivalences_stableSpan_proj
    T.charactersHaveLogarithms_madsenTillmann (fun _ _ => Iff.rfl)
    ((Supplements.bijective_comparisonMap_iff L isAndersonDual_andersonDual).2 hS).2
    (exponentialSequence (m + 1 + 1))]
  exact exists_congr fun u => and_congr_right fun _ => (hc u x).trans
    (isImageUnder_comparisonInto_iff_comparisonMap_eq L _ u x)

end SymmetryType.Stabilization.ReflectionLift
