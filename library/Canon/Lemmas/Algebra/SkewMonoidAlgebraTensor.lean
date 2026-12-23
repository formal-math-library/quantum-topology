/-
The skew monoid algebra as a module: spanned by its monomials, and a tensor product with the
monoid algebra.
-/
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The module of a skew monoid algebra

For a module `A` over a commutative ring `R` and a type `G`, the finitely supported functions
`G → A`, the elements of the skew monoid algebra of `G` over `A`, form the module `A ⊗ R[G]`:
the monomial `a g` corresponds to `a ⊗ g`.  The monomials span the module, a monomial is zero
only if its coefficient is, and monomials at distinct elements of `G` are distinct unless both
coefficients are zero.
-/

open scoped TensorProduct

namespace SkewMonoidAlgebra

variable (R A G : Type*) [CommRing R] [AddCommGroup A] [Module R A]

section tensor

variable [DecidableEq G]

/-- The linear equivalence between the finitely supported functions `G → A`, as elements of the
skew monoid algebra, and the tensor product `A ⊗ R[G]` of `A` with the monoid algebra. -/
noncomputable def tensorEquiv : SkewMonoidAlgebra A G ≃ₗ[R] A ⊗[R] MonoidAlgebra R G :=
  (coeffLinearEquiv (S := R)).trans
    ((TensorProduct.finsuppScalarRight R R A G).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R A) (MonoidAlgebra.coeffLinearEquiv R).symm))

variable {A G}

/-- The equivalence with the tensor product sends the monomial `a g` to `a ⊗ g`. -/
theorem tensorEquiv_single (g : G) (a : A) :
    tensorEquiv R A G (single g a) = a ⊗ₜ[R] MonoidAlgebra.single g 1 := by
  unfold tensorEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h : coeffLinearEquiv (S := R) (single g a) = Finsupp.single g a := rfl
  rw [h, TensorProduct.finsuppScalarRight_symm_apply_single, TensorProduct.congr_tmul]
  rfl

end tensor

variable {A G}

/-- The monomials span the skew monoid algebra as a module. -/
theorem span_range_single :
    Submodule.span R (Set.range fun p : A × G => single p.2 p.1) =
      (⊤ : Submodule R (SkewMonoidAlgebra A G)) := by
  rw [eq_top_iff]
  rintro x -
  induction x using induction_on with
  | zero => exact zero_mem _
  | single g a => exact Submodule.subset_span ⟨(a, g), rfl⟩
  | add f g hf hg => exact add_mem hf hg

/-- Two monomials at distinct elements of `G` are equal only if both coefficients are zero. -/
theorem eq_zero_of_single_eq_single {g g' : G} {a a' : A} (h : single g a = single g' a')
    (hg : g ≠ g') : a = 0 := by
  classical
  have h1 := congrArg (fun x : SkewMonoidAlgebra A G => x.coeff g) h
  simp only [coeff_single, Finsupp.single_eq_same] at h1
  rw [h1, Finsupp.single_eq_of_ne hg]

end SkewMonoidAlgebra
