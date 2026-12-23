/-
The coefficients of the Kauffman polynomial of a knot, in its Dubrovnik form, as a power series.
-/
import Canon.Knot.KauffmanPolynomial
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The coefficients `p_{k,l}` of the Kauffman polynomial

The Dubrovnik form of the two-variable Kauffman polynomial of an oriented link is read off a
diagram `D` of the link: it is `a ^ (-w(D)) * Λ(D)`, where `w(D)` is the writhe of the diagram
and `Λ` is the Dubrovnik form of Kauffman's invariant of regular isotopy of unoriented diagrams,
whose rules are `LinkPoly.IsDubrovnik`.  Putting `a = e ^ h` turns this Laurent polynomial in `a`
and `z` into a series in `h` and `z`, and the numbers `p_{k,l}` are its coefficients.

## Main definitions

* `Knot.Link.dubrovnikPolynomial`: the Dubrovnik form of the Kauffman polynomial of a
  parametrized link in `ℝ³`, a Laurent polynomial in `a` and `z` over `ℤ`.
* `Knot.Link.kauffmanCoefficient`: the coefficient `p_{k,l}` of `h ^ k * z ^ l` in this
  polynomial at `a = e ^ h`, a rational number.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- The Dubrovnik form of Kauffman's invariant of regular isotopy exists over the Laurent
polynomials in `a` and `z` with integer coefficients: there `a - a⁻¹` is the multiple
`z * ((a - a⁻¹) z⁻¹)` of `z`. -/
theorem exists_isDubrovnik_kauffmanA :
    ∃ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹], IsDubrovnik kauffmanA (T 1) Λ :=
  exists_isDubrovnik kauffmanA (T 1)
    (((kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) - ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) *
      T (-1))
    (by rw [mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one])

end LinkPoly

namespace Knot

namespace Link

/-- The Dubrovnik form `DK(L)` of the Kauffman polynomial of an oriented link `L` in `ℝ³`, a
Laurent polynomial in `a` and `z` with integer coefficients: `a ^ (-w(D)) * Λ(D)` for an
oriented diagram `D` of `L`, where `w(D)` is the writhe of `D` and `Λ` is the Dubrovnik form of
Kauffman's invariant of regular isotopy of unoriented diagrams with the parameters `a` and `z`.
Every link has an oriented diagram (`Diagram.PD.exists_isDiagramOf_link`) and the invariant `Λ`
exists (`LinkPoly.exists_isDubrovnik_kauffmanA`); the diagram and the function used here are
ones that these theorems provide.  The empty link gets the value `1`. -/
noncomputable def dubrovnikPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ℤ[T;T⁻¹][T;T⁻¹] :=
  if n = 0 then 1
  else
    ((LinkPoly.kauffmanA ^ (-(Diagram.PD.exists_isDiagramOf_link L).choose.writhe
      (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) :
        ℤ[T;T⁻¹][T;T⁻¹]) *
      LinkPoly.exists_isDubrovnik_kauffmanA.choose
        (Diagram.PD.exists_isDiagramOf_link L).choose

/-- The coefficient `p_{k,l}(L)` of the Kauffman polynomial of an oriented link `L` in `ℝ³`, for
natural numbers `k` and `l`: the coefficient of `h ^ k * z ^ l` in the series
`DK(L)(e ^ h, z)` obtained from the Dubrovnik form `DK(L)(a, z)` of the Kauffman polynomial of
`L` by putting `a = e ^ h`.  It is computed as the coefficient of `h ^ k` in the power series
that the coefficient of `z ^ l` of `DK(L)`, a Laurent polynomial in `a`, becomes at `a = e ^ h`,
and is a rational number.

See more: zhang-gauss-diagram-kauffman p.11
Convention: the Dubrovnik form given by the skein rules is used, so the coefficients are rational; the empty link, outside the source, has the polynomial 1; a is C (T 1) and z is T 1, Laurent polynomials in z over those in a; links are parametrized links in ℝ³ of any number of components, knots having one. -/
noncomputable def kauffmanCoefficient {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (k l : ℕ) : ℚ :=
  PowerSeries.coeff k
    (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
      (L.dubrovnikPolynomial.coeff (l : ℤ)))

end Link

end Knot
