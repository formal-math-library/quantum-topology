/-
The coloured Jones polynomial of a framed link on the representation ring of quantum `sl₂`.
-/
import Canon.Lemmas.ColoredJones.LinkUniqueness
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The coloured Jones polynomial on the representation ring

The coloured Jones polynomial `J_L(W_1, …, W_p)` of a framed oriented link `L` with `p` numbered
components takes a finite-dimensional representation of `U_h(sl₂)` on each component.  On the
irreducible representations `V_n` of rank `n + 1` it is the coloured Jones function of `L`, and
it is additive in each colour, so it extends to the representation ring `R_A`, which has the
classes `V_n` as a basis over its ring of scalars `A`.  The scalars lie in the ring of the
values: `ℤ[v, v⁻¹]` in `ℤ[v^{1/2}, v^{-1/2}]`, or `ℚ(v)` in `ℚ(v^{1/2})`.

## Main definition

* `ColoredJones.multilinearExtension hV L y`: the value `J_L(y_1, …, y_p)` of the coloured Jones
  polynomial of the framed link `L` on elements `y_1, …, y_p` of the representation ring, the
  extension of `J_L` that is linear in each colour.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The coloured Jones function of a framed oriented link `L` in `ℝ³` with `p` numbered
components, as a function of the `p` colours: the function `J` with
`ColoredJones.IsColoredJonesFunction L J`.  Every framed link has exactly one such function
(`ColoredJones.IsColoredJonesFunction.existsUnique`), and this is it. -/
noncomputable def linkFunction {p : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    (Fin p → ℕ) → ℤ[T;T⁻¹] :=
  (IsColoredJonesFunction.existsUnique L).choose

/-- The **coloured Jones polynomial on the representation ring**: the value `J_L(y_1, …, y_p)`
of the coloured Jones polynomial of a framed oriented link `L` in `ℝ³` with `p` numbered
components on elements `y_i` of the representation ring `R_A` of `U_h(sl₂)`, `y_i` on the
`i`-th component.  The values lie in a commutative ring `B`, an algebra over `ℤ[T, T⁻¹]`, and
the scalars form a subring `A` of `B`: in the source `A = ℤ[v, v⁻¹]` in
`B = ℤ[v^{1/2}, v^{-1/2}]`, or `A = ℚ(v)` in `B = ℚ(v^{1/2})`, with `T` acting as `v^{-1/2}`.
The ring `R_A` is an algebra `R` over `A` with the classes `V n` of the irreducible
representations of rank `n + 1` as a basis and the product of the tensor product (`hV`).  For
`y_i = ∑_n a_{i,n} V_n` with coefficients in `A`,
`J_L(y_1, …, y_p) = ∑_{n_1, …, n_p} a_{1,n_1} ⋯ a_{p,n_p} J_L(V_{n_1}, …, V_{n_p})`,
the coefficients multiplied in `B`, where `J_L(V_{n_1}, …, V_{n_p})` is the coloured Jones
function of `L` at the dimensions `n_i + 1`, a Laurent polynomial in `T`: the extension of the
coloured Jones polynomial to `R_A` that is `A`-linear in each colour.

See more: habiro-unified-wrt p.20
See more: habiro-unified-wrt p.20
Convention: scalars: any subring `A` of the value ring `B`, an algebra over the Laurent polynomials in `T`; `T` is the source's `v^{-1/2}`, as its twist factor `v^{n(n+2)/2}` on `V_n` shows (source: `A` those in `v`, or `ℚ(v)`); `J_L(V_{n_1}, …)` is `ColoredJones.IsColoredJonesFunction` at dimensions `n_i + 1`. -/
noncomputable def multilinearExtension {B : Type*} [CommRing B] [Algebra ℤ[T;T⁻¹] B]
    {A : Subring B} {R : Type*} [Ring R] [Algebra A R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing A V) {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) (y : Fin p → R) : B :=
  ∑ n ∈ Fintype.piFinset fun i =>
      ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (y i)).support,
    (∏ i, ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (y i) (n i) : B)) *
      algebraMap ℤ[T;T⁻¹] B (linkFunction L fun i => n i + 1)

end ColoredJones
