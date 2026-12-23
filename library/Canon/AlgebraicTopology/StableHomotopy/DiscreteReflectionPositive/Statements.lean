import Canon.AlgebraicTopology.StableHomotopy.DiscreteReflectionPositive
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison

/-!
# The classification of reflection positive invertible theories: statement

Freed–Hopkins, Theorem 1.1: deformation classes of reflection positive invertible extended
topological field theories are classified by the torsion classes in `[MTH, Σⁿ⁺¹ Iℤ(1)]`.
-/

open CategoryTheory FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

/-- Freed–Hopkins, Theorem 1.1 (proved as Proposition 8.26 with (8.22)): the comparison map (8.18)
is a bijection from `[MTH, Σⁿ⁺¹ Iℤ(1)]` onto the isomorphism classes of continuous reflection
positive theories, for `n = m + 1`, and it carries the torsion subgroup onto the deformation
classes of discrete reflection positive invertible `n`-dimensional extended topological field
theories with symmetry type `(H_n, ρ_n)`, so that these are in bijection. There is one exception: in
dimension `n = 1` each of the two claims holds exactly if `ρ_1` is onto `O(1)`.

For `n ≥ 3` a stabilization `T` exists, and for `n ≤ 2` it is given. For every `T` the isomorphism
classes are the components of the space `reflectionPositiveTheories T`, and the relation
`IsComparisonClass`, which (8.18) gives, is the graph of a map `c`. Its source is
`[MTH, Σⁿ⁺¹ Iℤ(1)]`, the group of maps in the homotopy category of spectra, and the deformation
classes are the set `DeformationClasses T`.

Catalogue: qt-thm-classification-of-reflection-positive-invertible-extended-tq
Convention: the wider claim, for every symmetry type, as we read and formalise it, has a counterexample in Lean for `n = 1` when `ρ_1` is not onto `O(1)`, as for `H₁ = SO(1)` (`FurtherNotions.RotationSymmetry.not_classification_special`), so the statement says when it holds. There `H₀ = ker ρ_1` (the pullback) is `H₁`, not of index two as (2.24) asks; an odd line at each point is a discrete theory, positive by Def. 8.8, but its value on `S¹ = ∂D²` is `-1`, so it comes from no map out of `MTH`.
First proved or stated (we believe): Freed, Hopkins (2021), Reflection positivity and invertible topological phases. -/
theorem bijective_comparison_and_image_torsion {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (S : SymmetryType (m + 1) H) :
    (2 ≤ m → Nonempty S.Stabilization) ∧
      ∀ T : S.Stabilization,
        ∃ c : (SequentialSpectrum.weakEquivalences.Q.obj T.madsenTillmann ⟶
            SequentialSpectrum.weakEquivalences.Q.obj
              (SequentialSpectrum.suspension^[m + 1 + 1] andersonDual)) →
            SSet.π₀ (reflectionPositiveTheories T),
          (∀ u x, c u = x ↔ IsComparisonClass u x) ∧
            (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) ∧
              (c '' {u | IsOfFinAddOrder u} = DeformationClasses T ↔
                1 ≤ m ∨ Function.Surjective S.ρ) := sorry

end SymmetryType.Stabilization.ReflectionLift
