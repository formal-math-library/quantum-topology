import Canon.FrobeniusSchur.Indicator
import Canon.TensorCat.ModularRep
import Canon.TensorCat.TwistPivotal
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Frobenius–Schur exponent of a modular category

For a modular category over the complex numbers, with the pivotal structure that its twist
determines, the statement `FrobeniusSchur.exponent_eq_orderOf_twists` says that the T-matrix,
the diagonal matrix of the twists of the simple objects, has finite order and that this order is
the Frobenius–Schur exponent of the category.
-/

universe v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory TensorCat

/-- The Frobenius–Schur exponent of a modular category is the order of its T-matrix.  Let `C` be
a modular category over `ℂ` with twist `θ`, and let `T` be its T-matrix, the diagonal matrix
indexed by the classes of simple objects whose entry at a class `a` is the scalar `θ_a` of the
twist.  Then `T` has finite order in the monoid of matrices, and the Frobenius–Schur exponent of
`C` is the order of `T`, the least positive integer `m` with `T ^ m = 1`.

Convention: the Frobenius–Schur exponent is that of the pivotal structure `u ∘ θ` of the twist, the one whose traces and dimensions are those of the ribbon structure.

Catalogue: qt-prop-fs-exponent-of-a-modular-category-equals-the-order-of-t
First proved or stated (we believe): Ng, Schauenburg (2007), Frobenius-Schur indicators and exponents of spherical categories. -/
theorem exponent_eq_orderOf_twists {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
    IsOfFinOrder (twistMatrix ℂ θ) ∧ exponent ℂ C = orderOf (twistMatrix ℂ θ) :=
  sorry

end FrobeniusSchur
