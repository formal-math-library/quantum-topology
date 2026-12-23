import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace SkewGroupAlgebraWidening

/-- The non-commutative algebra `A = M₂(ℚ)` of `2 × 2` rational matrices.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
abbrev A : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The group `G = ConjAct Aˣ` of units of `A`, acting on `A` by conjugation `g • a = g a g⁻¹`
(Mathlib's `ConjAct.unitsMulSemiringAction`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
abbrev G : Type := ConjAct Aˣ

/-- Fact (1), the declaration at the instance: in `SkewMonoidAlgebra A G`,
`(E₀₁ ⊗ 1)(E₁₀ ⊗ 1) = E₀₀ ⊗ 1`, the product `a₁ g₁(a₂) ⊗ g₁g₂` at `g₁ = g₂ = 1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem single_E01_mul_single_E10 :
    (SkewMonoidAlgebra.single (1 : G) (Matrix.single 0 1 1 : A)) *
        SkewMonoidAlgebra.single (1 : G) (Matrix.single 1 0 1 : A) =
      SkewMonoidAlgebra.single (1 : G) (Matrix.single 0 0 1 : A) := by
  rw [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, Matrix.single_mul_single_same,
    mul_one]

/-- In the other order, `(E₁₀ ⊗ 1)(E₀₁ ⊗ 1) = E₁₁ ⊗ 1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem single_E10_mul_single_E01 :
    (SkewMonoidAlgebra.single (1 : G) (Matrix.single 1 0 1 : A)) *
        SkewMonoidAlgebra.single (1 : G) (Matrix.single 0 1 1 : A) =
      SkewMonoidAlgebra.single (1 : G) (Matrix.single 1 1 1 : A) := by
  rw [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, Matrix.single_mul_single_same,
    mul_one]

/-- `E₀₀ ≠ E₁₁` in `A`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem E00_ne_E11 : (Matrix.single 0 0 1 : A) ≠ Matrix.single 1 1 1 := by
  intro h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.single_apply_same] at h'

/-- Fact (1), not degenerate: the two products differ, so the degree-`1` part of
`SkewMonoidAlgebra A G` is not commutative.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem skew_not_commute :
    (SkewMonoidAlgebra.single (1 : G) (Matrix.single 0 1 1 : A)) *
        SkewMonoidAlgebra.single (1 : G) (Matrix.single 1 0 1 : A) ≠
      SkewMonoidAlgebra.single (1 : G) (Matrix.single 1 0 1 : A) *
        SkewMonoidAlgebra.single (1 : G) (Matrix.single 0 1 1 : A) := by
  rw [single_E01_mul_single_E10, single_E10_mul_single_E01]
  exact fun h => E00_ne_E11 (SkewMonoidAlgebra.single_injective 1 h)

/-- Fact (2), the dropped assumption negated at the same instance: the algebra `A = M₂(ℚ)` is
not commutative (`E₀₁ E₁₀ = E₀₀ ≠ E₁₁ = E₁₀ E₀₁`); the source's `A` is commutative.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.1, footnote 18
(p. 53).
Catalogue: qt-def-crossed-product-algebra-skew-group-algebra. -/
theorem algebra_not_commutative : ¬ ∀ a b : A, a * b = b * a := by
  intro h
  have h' := h (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at h'
  exact E00_ne_E11 h'

end SkewGroupAlgebraWidening
