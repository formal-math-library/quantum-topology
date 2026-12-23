import Canon.Hopf.Clasp

/-!
# Pairs of full twist forms

A pair of full twist forms for a ribbon Hopf algebra consists of two ad-invariant linear forms
that send the clasp element to the ribbon element and to its inverse.

* `Hopf.IsFullTwistPair k R v T₊ T₋`: the linear forms `T₊`, `T₋` form a pair of full twist
  forms for the Hopf algebra with universal R-matrix `R` and ribbon element `v`.

The conditions are those of `Hopf.IsFullTwistForms`.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The linear forms `T₊` and `T₋` on a ribbon Hopf algebra `A` over `k`, with universal
R-matrix `R` and ribbon element `v`, form a pair of full twist forms: each of them is
ad-invariant, `T(x ▷ y) = ε(x) T(y)` for the adjoint action `▷` and the counit `ε`, and, with
`c` the clasp element of `R`, one has `(T₊ ⊗ id)(c) = v` and `(T₋ ⊗ id)(c) = v⁻¹`.

See more: habiro-le-unified-simple-lie p.23
Convention: `k` may be any commutative ring, a field in the source; the ribbon structure is given by `R` and `v`, and that `v` is a ribbon element for the universal R-matrix `R` is part of the notion; the clasp element is `Hopf.claspElement k R`, and `v⁻¹` is `Ring.inverse v`. -/
def IsFullTwistPair (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) : Prop :=
  IsFullTwistForms k R v Tp Tm

end Hopf
