/-
Asymptotic bounds on the numbers of Vassiliev knot invariants: statements.
-/
import Canon.ChordDiagram.Primitive
import Canon.Vassiliev.PrimitiveInvariants
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# How many Vassiliev invariants there are

The lower bound of Chmutov, Duzhin and Kontsevich for the primitive spaces of chord diagrams, in
the form of the corollary of Dasbach's theorem, and the upper bound of Stoimenow and Zagier for
the graded pieces of the filtration of Vassiliev invariants.
-/

open scoped Nat

namespace ChordDiagram

/-- **The lower bound for primitive Vassiliev invariants** (Chmutov–Duzhin–Kontsevich, Dasbach).
Let `P_n` be the space of primitive elements of degree `n` of the rational algebra of chord
diagrams on a circle modulo the four-term and one-term relations, with the coproduct
`D ↦ ∑ D_J ⊗ D_J̄`. Then `P_n` is finite-dimensional for every `n`; by Kontsevich's theorem its
dimension `p_n` is the number of independent primitive rational Vassiliev invariants of degree
`n`, that is, the dimension of the quotient of those of order at most `n` by those of order at
most `n - 1`; and for every real `c < π √(2/3)` there is an `N` such that `p_n > exp (c √n)` for
all `n ≥ N`.

Convention: knots are oriented knots in `ℝ³`; for `n = 0` both dimensions are zero, `n - 1` being read as `0`.
Catalogue: qt-thm-w-chmutovduzhinkontsevich-lower-bound-for-primitiv
First proved or stated (we believe): Dasbach (2000), On the combinatorial structure of primitive Vassiliev invariants III. -/
theorem exists_exp_mul_sqrt_lt_finrank_primitivePart :
    (∀ n : ℕ, Module.Finite ℚ (ReducedSpace.primitivePart ℚ n)) ∧
    (∀ n : ℕ,
      Module.Finite ℚ (↥(Vassiliev.primitiveInvariantsOfOrderLE ℚ n) ⧸
        (Vassiliev.primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
          (Vassiliev.primitiveInvariantsOfOrderLE ℚ n)) ∧
      Module.finrank ℚ (↥(Vassiliev.primitiveInvariantsOfOrderLE ℚ n) ⧸
          (Vassiliev.primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
            (Vassiliev.primitiveInvariantsOfOrderLE ℚ n))
        = Module.finrank ℚ (ReducedSpace.primitivePart ℚ n)) ∧
    ∀ c : ℝ, c < Real.pi * Real.sqrt (2 / 3) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (c * Real.sqrt n)
        < (Module.finrank ℚ (ReducedSpace.primitivePart ℚ n) : ℝ) := sorry

end ChordDiagram

namespace Vassiliev

/-- **The upper bound for Vassiliev invariants** (Stoimenow, Zagier). For `n ≥ 1` the quotient of
the space `V_n` of rational Vassiliev knot invariants of order at most `n` by `V_(n-1)` is
finite-dimensional and has the dimension of the space `A_n` of chord diagrams with `n` chords
modulo the four-term and one-term relations, and there is a constant `C > 0` with
`dim (V_n / V_(n-1)) ≤ C · n! · √n · (6/π²)ⁿ` for every `n ≥ 1`.

Convention: knots are oriented knots in `ℝ³`; their isotopy classes are those of oriented knots in `S³`.
Catalogue: qt-thm-w-stoimenowzagier-upper-bound-for-the-dimension-of
First proved or stated (we believe): Zagier (2001), Vassiliev invariants and a strange identity related to the Dedekind eta-function. -/
theorem exists_finrank_quotient_invariantsOfOrderLE_le :
    (∀ n : ℕ, 1 ≤ n →
      Module.Finite ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) ∧
      Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
          (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n))
        = Module.finrank ℚ (ChordDiagram.ReducedSpace.degree ℚ 1 n)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) : ℝ)
        ≤ C * n ! * Real.sqrt n * (6 / Real.pi ^ 2) ^ n := sorry

end Vassiliev
