import Canon.Cluster.Feed
import Canon.RingTheory.KTheory.Steinberg
import Canon.Skein.Cluster.Double.K2Class
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The K₂-class of a cluster A-variety

A feed `(I, ε, d)` gives the skew-symmetric integer matrix `ε̃_ab = d_a ε_ab`. The cluster
`A`-variety of the feed carries a class `W_A` in `K₂`, which in the cluster coordinates `A_a` of
the feed is the element `∑ ε̃_ab {A_a, A_b}` of `K₂` of the field of rational functions in the
`A_a`, summed over all ordered pairs of indices.

## Main definitions

* `AddCommGroup.ExteriorSquare.MatsumotoK2.symbol`: the symbol `{f, g}` in `K₂(F)` of two nonzero
  elements of a field `F`.
* `Cluster.Feed.k2ClassAt i x`: the element `∑ ε̃_ab {x_a, x_b}` of `K₂(F)` for a family `x`
  of nonzero elements of a field `F`.
* `Cluster.Feed.k2Class i`: the class `W_A`, the value of this formula at the cluster coordinates.
-/

noncomputable section

open TensorProduct

namespace AddCommGroup.ExteriorSquare.MatsumotoK2

/-- The symbol `{f, g}` of two nonzero elements `f`, `g` of a field `F`: the class in `K₂(F)` of
`f ∧ g`, the image of `f ⊗ g`. It is additive in `f` and in `g`, the multiplicative group of `F`
being written additively. -/
def symbol {F : Type*} [Field F] : Additive Fˣ →+ Additive Fˣ →+ MatsumotoK2 F :=
  AddMonoidHom.mk'
    (fun f => ((QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)).comp
      (TensorProduct.mk ℤ (Additive Fˣ) (Additive Fˣ) f).toAddMonoidHom)
    fun f g => by
      refine AddMonoidHom.ext fun c => ?_
      simp only [AddMonoidHom.coe_comp, QuotientAddGroup.coe_mk', LinearMap.toAddMonoidHom_coe,
        Function.comp_apply, TensorProduct.mk_apply, TensorProduct.add_tmul,
        QuotientAddGroup.mk_add, AddMonoidHom.add_apply]

end AddCommGroup.ExteriorSquare.MatsumotoK2

namespace Cluster.Feed

open AddCommGroup.ExteriorSquare

variable {I : Type*} [Fintype I]

/-- The element `∑ ε̃_ab {x_a, x_b}` of `K₂(F)` given by a feed `(I, ε, d)` and a family
`x = (x_a)` of nonzero elements of a field `F`, indexed by `I`: here `ε̃_ab = d_a ε_ab` and the
sum runs over all ordered pairs `(a, b)` of elements of `I`. -/
def k2ClassAt {F : Type*} [Field F] (i : Feed I) (x : I → Additive Fˣ) : MatsumotoK2 F :=
  ∑ a, ∑ b, ((i.d a : ℤ) * i.ε a b) • MatsumotoK2.symbol (x a) (x b)

/-- The class `W_A = ∑ ε̃_ab {A_a, A_b}` in `K₂(ℚ(A))` of the cluster `A`-variety of a feed
`(I, ε, d)`, written in the cluster coordinates `A_a` of the feed. Here `ε̃_ab = d_a ε_ab`, the
sum runs over all ordered pairs `(a, b)` of elements of `I`, the field `ℚ(A)` of rational
functions in the coordinates is the field of fractions of the polynomials in the `A_a` with
rational coefficients, `K₂` of a field `F` is the quotient `MatsumotoK2 F` of `Λ²F*` by the
Steinberg relations `(1 - x) ∧ x` with `x ≠ 0, 1`, and the symbol `{f, g}` is the class of
`f ∧ g`.

Convention: the exterior square `Λ²F*` is the one of `MatsumotoK2`, the tensor square modulo the elements `a ⊗ b + b ⊗ a`, so that `K₂(F)` is Milnor's group.

See more: fock-goncharov-quantum-dilogarithm p.13 -/
def k2Class (i : Feed I) : MatsumotoK2 (FractionRing (MvPolynomial I ℚ)) :=
  i.k2ClassAt ClusterAlgebra.torusCoordinate

end Cluster.Feed
