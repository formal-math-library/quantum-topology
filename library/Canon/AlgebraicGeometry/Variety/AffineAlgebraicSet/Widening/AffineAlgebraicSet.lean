import Canon.AlgebraicGeometry.Variety.AffineAlgebraicSet
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace AffineAlgebraicSetWidening

open MvPolynomial

/-- A point `{x} ⊆ kᵠ` is an affine algebraic set, cut out by the equations `xᵢ - x i = 0`, over
any field `k` and for any index type `σ` (infinitely many equations when `σ` is infinite).

See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem isAffineAlgebraicSet_singleton {k σ : Type*} [Field k] (x : σ → k) :
    IsAffineAlgebraicSet k {x} := by
  refine ⟨Ideal.span (Set.range fun i => X i - C (x i)), ?_⟩
  rw [zeroLocus_span]
  ext y
  simp [sub_eq_zero, _root_.funext_iff]

/-- The field widened, fact (1): over `ℚ` the point `{(1)} ⊆ ℚ¹` is an affine algebraic set,
the zero set of the ideal spanned by `x₀ - 1`. (A point is a proper, non-empty subset of the line;
that remark is not proved here.)
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem isAffineAlgebraicSet_rat_point : IsAffineAlgebraicSet ℚ ({![1]} : Set (Fin 1 → ℚ)) :=
  isAffineAlgebraicSet_singleton _

/-- The field widened, fact (2): the print's field `ℂ` is algebraically closed (not proved here),
and `ℚ` is not:
`-1` is not a square in `ℚ`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  nlinarith [mul_self_nonneg z]

/-- The coordinates widened, fact (1): over `ℂ`, the origin `{0}` of `ℂ^ℕ` (countably many
coordinates) is an affine algebraic set, the zero set of the ideal spanned by all the `xᵢ`. (A
finite set of polynomials involves finitely many variables, so no finite set cuts the point out;
that remark is not proved here.)
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem isAffineAlgebraicSet_complex_nat_origin :
    IsAffineAlgebraicSet ℂ ({0} : Set (ℕ → ℂ)) :=
  isAffineAlgebraicSet_singleton _

/-- The coordinates widened, fact (2): the print's coordinates are `x₁, …, x_m`, finitely many,
and the index type `ℕ` of the instance above is not finite.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem not_finite_nat : ¬ Finite ℕ :=
  not_finite_iff_infinite.2 inferInstance

/-- The printed case given back: in `ℂ²`, a case of the print's `ℂ^m` (field `ℂ`, finitely many
coordinates), the
origin `{(0, 0)}` is a closed algebraic set.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-affine-algebraic-set. -/
theorem isAffineAlgebraicSet_complex_two_origin :
    IsAffineAlgebraicSet ℂ ({![0, 0]} : Set (Fin 2 → ℂ)) :=
  isAffineAlgebraicSet_singleton _

end AffineAlgebraicSetWidening
