import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison

/-!
# Reflection positive continuous invertible theories: statement

Freed–Hopkins, Remark 8.39: the reflection positive continuous invertible theories with symmetry
type `(H_n, ρ_n)` are classified by the homotopy classes of maps out of `MTH`.
-/

open CategoryTheory FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

/-- Freed–Hopkins, Remark 8.39 (8.40): the map (8.18) induces a bijection from
`[MTH, Σ^{n+1} Iℤ(1)]` onto the isomorphism classes of continuous invertible reflection positive
`n`-dimensional extended topological field theories with symmetry type `(H_n, ρ_n)`, for
`n = m + 1`, with one exception: in dimension `n = 1` it does so exactly if `ρ_1` is onto `O(1)`.

For `n ≥ 3` a stabilization `T` exists, and for `n ≤ 2` it is given. For every `T` the spectrum
`MTH` is `T.madsenTillmann`, the isomorphism classes are the components of
`reflectionPositiveTheories T`, the space of Definition 8.8, and the relation `IsComparisonClass`,
which (8.18) gives, is the graph of a map `c`. Its source `[MTH, Σ^{n+1} Iℤ(1)]` is the set of the
morphisms in the category of spectra localized at the weak equivalences.

Neither the model of `Iℤ(1)` nor the lift of the reflection in the auxiliary direction is a choice:
the spectra that are `Iℤ(1)` are all isomorphic in this category, and `T` has exactly one lift.

Catalogue: qt-cor-restatement-of-corollary-8-21-as-a-classification-of-isomorp
Convention: the claim fails as we read it for `n = 1` when `ρ_1` is not onto `O(1)`, as for `H_1 = SO(1)` (`FurtherNotions.RotationSymmetry.not_classification_special`), so the statement says when it holds. There `H_0 = ker ρ_1` (the pullback) is `H_1`, not of index two as (2.24) asks; an odd line at each point is a positive theory by Def. 8.8, but its value on `S¹ = ∂D²` is `-1`, so it comes from no map out of `MTH`.
First proved or stated (we believe): Freed, Hopkins (2021), Reflection positivity and invertible topological phases. -/
theorem exists_bijective_comparisonClass {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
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
            (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) := sorry

end SymmetryType.Stabilization.ReflectionLift
