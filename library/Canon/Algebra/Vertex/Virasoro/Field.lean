/-
Virasoro fields on a complex vector space and their modes.
-/
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.Data.Complex.Basic

/-!
# Virasoro fields and their modes

In the operator formalism of two-dimensional conformal field theory the stress–energy tensor is a
field `T(z) = ∑ L_n z^{-n-2}` on the space of states whose coefficients obey the relations of the
Virasoro algebra, with a number `c`, the central charge, in the central term.  Such a field is
called a Virasoro field with central charge `c`; its coefficients are the Virasoro modes.

## Main definitions

* `VirasoroField V`: a Virasoro field on the complex vector space `V`, with its central charge.
* `VirasoroField.mode T n`: the Virasoro mode `L_n` of `T`, the coefficient of `z^{-n-2}`.
-/

noncomputable section

open VertexOperator

/-- A Virasoro field on a complex vector space `V`, as the holomorphic stress tensor of a
two-dimensional conformal field theory is on the space of states: a field `T(z)`, that is a linear
map from `V` to the Laurent series in `z` with coefficients in `V`, and a complex number `c`, its
central charge, such that the coefficients `L_n` of `z^{-n-2}` in `T(z)`, which are endomorphisms
of `V`, satisfy `L_m L_n - L_n L_m = (m - n) L_{m+n} + (c / 12) (m³ - m) δ_{m+n,0}` for all
integers `m` and `n`.  These are the bracket relations of the Virasoro algebra with the central
element acting as `c`; the literature also writes them as the operator product
`T(z)T(w) ~ (c/2)/(z-w)^4 + 2T(w)/(z-w)^2 + ∂T(w)/(z-w)`.  The central charge is a datum: on
`V = 0` every number is one.

See more: frenkel-langlands-loop-groups p.80
Convention: the passage finds these relations for the Segal–Sugawara field; the notion is any field with them, the `Virasoro field with central charge c` of the literature: `T(z)` whose modes `L_n` (coefficients of `z^{-n-2}`) obey the Virasoro relations with `C` acting as `c`; not the Lie algebra. -/
structure VirasoroField (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The field `T(z)`: it sends a vector `v` to the series `T(z)v`. -/
  toVertexOperator : VertexOperator ℂ V
  /-- The central charge `c`. -/
  centralCharge : ℂ
  /-- The Virasoro relations between the coefficients of `z^{-m-2}` and of `z^{-n-2}`. -/
  ncoeff_mul_sub_ncoeff_mul : ∀ m n : ℤ,
    ncoeff toVertexOperator (m + 1) * ncoeff toVertexOperator (n + 1) -
        ncoeff toVertexOperator (n + 1) * ncoeff toVertexOperator (m + 1) =
      ((m - n : ℤ) : ℂ) • ncoeff toVertexOperator (m + n + 1) +
        (if m + n = 0 then centralCharge / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) •
          (1 : Module.End ℂ V)

namespace VirasoroField

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Virasoro mode `L_n` of the stress–energy tensor `T(z)`, for an integer `n`: the
coefficient of `z^{-n-2}` in the expansion `T(z) = ∑ L_n z^{-n-2}`, an endomorphism of the space
of states.  It is the residue at the origin of `z^{n+1} T(z)`.

See more: frenkel-langlands-loop-groups p.80
Convention: the stress–energy tensor is taken in operator form, as a field `VirasoroField` on the space of states whose coefficients obey the Virasoro relations; the antiholomorphic `T̄(z̄)` is a second such field, and `L̄_n` is its mode `n`; no inner product is asked. -/
def mode (T : VirasoroField V) (n : ℤ) : Module.End ℂ V :=
  ncoeff T.toVertexOperator (n + 1)

end VirasoroField
