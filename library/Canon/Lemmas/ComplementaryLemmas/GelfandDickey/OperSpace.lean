/-
The space of opers on the punctured disc for Chevalley generators.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.ChevalleyForm
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.LoopSpace

/-!
# Opers on the punctured disc

For Chevalley generators of a Lie algebra of finite dimension and a nondegenerate invariant
symmetric form, the opers on the punctured disc, before the reduction by the gauge action of
`n((t))`, form a space of connections as in `ComplementaryLemmas.GelfandDickey.ConnectionSpace`. So the
second Gelfand–Dickey bracket is defined on their functions, takes functions to functions and
satisfies the Jacobi identity.

* `ComplementaryLemmas.GelfandDickey.operSpace`: the space of opers.
* `ComplementaryLemmas.GelfandDickey.operSpace_b`: the tangent vectors are the series with coefficients in
  the Borel subalgebra.
-/

namespace ComplementaryLemmas.GelfandDickey

open LieAlgebra

variable {ι k g : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] [FiniteDimensional k g] {H : LieSubalgebra k g} (b : LieAlgebra.Basis ι H)
  {Φ : LinearMap.BilinForm k g} (hΦ : Φ.lieInvariant g) (hs : Φ.IsSymm) (hd : Φ.Nondegenerate)

/-- The space of opers `d/dt + η` with `η` in `p + b((t))`, where `p` is the sum of the `f i`. -/
noncomputable def operSpace : ConnectionSpace k (formalLoopAlgebra k g) :=
  loopSpace hΦ hs hd (LieSubalgebra.lieSpan k g (Set.range b.e))
    (fun _ hx _ hy => form_lieSpan_eq_zero b hΦ hx hy) b.principalNilpotent
    fun _ hx _ hy => form_lie_principalNilpotent b hΦ hx hy

/-- The tangent vectors are the series with coefficients in the Borel subalgebra. -/
theorem operSpace_b : (operSpace b hΦ hs hd).b = loopSubmodule
    (H.toSubmodule ⊔ (LieSubalgebra.lieSpan k g (Set.range b.e)).toSubmodule) :=
  congrArg loopSubmodule (orthogonal_lieSpan b hΦ hs hd)

end ComplementaryLemmas.GelfandDickey
