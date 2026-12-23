/-
The Alexander polynomial of a knot in a rational homology sphere, with rational coefficients
and in the variable `t^{1/2}`.
-/
import Canon.Alexander.RationalModule
import Canon.Knot.Complement
import Canon.AlgebraicTopology.HomologySphere

/-!
# The Alexander polynomial of a knot in a rational homology sphere

Let `K` be a knot in a rational homology sphere `Y`.  The first homology of the complement of
`K` is the sum of an infinite cyclic group and a finite group, so the fundamental group of the
complement has a homomorphism `φ` onto the integers whose kernel consists of the elements with a
torsion class in homology; there are two of them, `φ` and `-φ`.  The first rational homology of
the infinite cyclic covering of the complement that belongs to the kernel of `φ` is a module over
the rational Laurent polynomials, and the maximal minors of a presentation matrix of it generate
an ideal.  In the ring of Laurent polynomials in a square root of the variable, a generator of
this ideal that is unchanged when the variable is inverted and whose value at `1` is the number
of elements of the first homology group of `Y` is unique: it is the Alexander polynomial of `K`.

## Main definitions

* `Knot.Link.IsRationalAlexanderPolynomial K Δ`: the Laurent polynomial `Δ`, in the variable
  `t^{1/2}`, is the Alexander polynomial of the knot `K`.

The Alexander module with rational coefficients `Alexander.rationalModule` and the inclusion
`Alexander.squareVariable` of the Laurent polynomials in `t` into those in `t^{1/2}` are defined
in `Canon.Alexander.RationalModule`.  For a knot of the 3-sphere the polynomial is the
normalised Alexander polynomial `Alexander.IsNormalizedAlexanderPolynomial` of the complement,
with `T ^ 2` put for `T`.
-/

open LaurentPolynomial

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y]

/-- The rational Laurent polynomial `Δ`, whose variable `T` stands for `t^{1/2}`, is the
**Alexander polynomial of the knot `K`** of the manifold `Y`.

The complement of `K` is path connected, and its fundamental group, at some base point, has a
homomorphism `φ` onto the infinite cyclic group whose kernel consists of the elements with a
class of finite order in the abelianised group: `φ` is the abelianisation followed by a
projection onto the infinite cyclic summand.  The Alexander module of `K` is the Alexander
module of `φ` with rational coefficients, `Alexander.rationalModule φ hφ`: the first rational
homology of the infinite cyclic covering of the complement that belongs to the kernel of `φ`, a
module over the Laurent polynomials in `t`.  Let `P` be a presentation matrix of this module,
with a row for each of its `s` generators and a column for each of its `r` relations.  The
polynomial `Δ` generates the ideal which the minors of `P` of size `s`, the determinants of `s`
distinct columns, generate in the Laurent polynomials in `t^{1/2}`; it is unchanged by
`T ↦ T⁻¹`; and its value at `T = 1` is the number of elements of the first integral homology
group of `Y`.

Where the first homology group of `Y` is finite, as in a rational homology sphere, at most one
`Δ` satisfies these conditions, whatever base point, `φ` and `P` are taken.  In an integral
homology sphere the value at `1` is `1`.  A knot of the 3-sphere has exactly one Alexander
polynomial, its normalised Alexander polynomial with `T ^ 2` put for `T`.

See more: gainullin-knots-complements p.27
See more: gainullin-knots-complements p.3
See more: gainullin-knots-complements p.19
Convention: the variable `T` of `Δ` is `t^{1/2}`, so that `t` is `T ^ 2`, and the value at `1` is taken at `T = 1`; the covering enters through its group, its first rational homology being the abelianised kernel of `φ` tensored with the rational Laurent polynomials; the minors of the largest size are those of size the number of generators, and there are none when the relations are fewer; the predicate is stated for a knot of any Hausdorff manifold, and where the first homology group of `Y` is infinite, outside the source's rational homology spheres, the value at `1` is asked to be `0`. -/
def IsRationalAlexanderPolynomial (K : Knot.Link I Y 1) (Δ : ℚ[T;T⁻¹]) : Prop :=
  PathConnectedSpace K.complement ∧
    ∃ (x : K.complement) (φ : FundamentalGroup K.complement x →* Multiplicative ℤ)
      (hφ : Function.Surjective φ),
      (∀ g, φ g = 1 ↔ IsOfFinOrder (Abelianization.of g)) ∧
      (∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]),
        Module.IsPresentationMatrix ℚ[T;T⁻¹] (Alexander.rationalModule φ hφ) P ∧
          Ideal.span {Δ} = Ideal.map Alexander.squareVariable
            (Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det})) ∧
      invert Δ = Δ ∧
      eval₂ (RingHom.id ℚ) 1 Δ = Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y)

end Knot.Link
