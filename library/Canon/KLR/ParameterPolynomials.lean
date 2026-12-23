/-
The parameter polynomials `Q_ij` of the Khovanov–Lauda–Rouquier algebras of a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Parameter polynomials of Khovanov–Lauda–Rouquier algebras

The Khovanov–Lauda–Rouquier algebras of a symmetrizable Cartan datum, the 2-category of
Khovanov and Lauda and Webster's tensor product algebras depend on a choice of polynomials
`Q_ij(u, v)` in two variables over the ground ring, one for each pair `i`, `j` of vertices of
the Dynkin diagram: two strands with labels `i` and `j` that cross twice are `Q_ij` of the dots
on the two strands. The choice is subject to four conditions, which make the relations
homogeneous and the algebras of the expected size.

## Main definitions

* `KLR.IsParameterPolynomials C Q`: the matrix `Q` of polynomials in `u = X 0` and `v = X 1` is
  a choice of parameter polynomials for the Cartan datum `C`.
-/

namespace KLR

variable {I : Type*} (C : QuantumGroup.CartanDatum I) {k : Type*} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- A choice of parameter polynomials for a Cartan datum `C`, with Cartan matrix `(c_ij)` and
symmetrizers `d_i`, over a commutative ring `k`: a matrix of polynomials `Q_ij(u, v)` over `k` in
the two variables `u = X 0` and `v = X 1` such that

* `diag`: `Q_ii = 0`;
* `isWeightedHomogeneous`: for `i ≠ j`, `Q_ij` is homogeneous of degree `-2 d_i c_ij` when `u`
  has degree `2 d_i` and `v` has degree `2 d_j`;
* `isUnit_coeff`: for `i ≠ j` the coefficient of `u ^ (-c_ij)` in `Q_ij` is a unit of `k`;
* `symm`: `Q_ji(u, v) = Q_ij(v, u)`.

Every monomial `u ^ p v ^ q` of `Q_ij` then has `p d_i + q d_j = -d_i c_ij`, so that
`u ^ (-c_ij)` is the highest power of `u` in `Q_ij` and the only monomial with that power of
`u`: `Q_ij` has leading order `-c_ij` in `u`, and its leading coefficient, the scalar
`t_ij = Q_ij(1, 0)` of the source, is a unit (`IsParameterPolynomials.eval_one_zero`).

See more: webster-knot-invariants-higher-rep p.8
See more: webster-knot-invariants-higher-rep p.8
Convention: homogeneity is asked for `i ≠ j`, as `Q_ii = 0`; it makes `u ^ (-c_ij)` the top power of `u` in `Q_ij` and the only monomial with that power, so the leading-order law is the unit coefficient of `u ^ (-c_ij)`, which is the scalar `t_ij = Q_ij(1, 0)` of the source. -/
structure IsParameterPolynomials : Prop where
  diag : ∀ i, Q i i = 0
  isWeightedHomogeneous : ∀ i j, i ≠ j →
    MvPolynomial.IsWeightedHomogeneous ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] (Q i j)
      (-(2 * (C.d i : ℤ) * C.cartan i j))
  isUnit_coeff : ∀ i j, i ≠ j →
    IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan i j).toNat) (Q i j))
  symm : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)

end KLR
