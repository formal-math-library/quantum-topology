/-
The two-variable Kauffman polynomial of an oriented link in `ℝ³`.
-/
import Canon.Diagram.Presents
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman polynomial of a link

The two-variable Kauffman polynomial of an oriented link is read off a diagram `D` of the link:
it is `a ^ (-w(D)) * Λ(D)`, where `w(D)` is the writhe of the diagram and `Λ` is Kauffman's
invariant of regular isotopy of unoriented diagrams.  The rules of `Λ` are
`LinkPoly.IsKauffmanLambda`; here they are used over the Laurent polynomials in `a` and `z` with
integer coefficients, and the polynomial becomes a function of the link.

## Main definitions

* `LinkPoly.kauffmanA`: the variable `a` of the Laurent polynomials in `a` and `z`, as a unit.
* `Knot.Link.kauffmanPolynomial`: the Kauffman polynomial of a parametrized link in `ℝ³`, a
  Laurent polynomial in `a` and `z` over `ℤ`.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- The variable `a` of the Laurent polynomials in the two variables `a` and `z` with integer
coefficients, as a unit of this ring.  These are the Laurent polynomials in `z` whose
coefficients are Laurent polynomials in `a`, so that `a` is the constant `C (T 1)` and `z` is
`T 1`. -/
noncomputable def kauffmanA : (ℤ[T;T⁻¹][T;T⁻¹])ˣ where
  val := C (T 1)
  inv := C (T (-1))
  val_inv := by rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  inv_val := by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

/-- Kauffman's invariant of regular isotopy exists over the Laurent polynomials in `a` and `z`
with integer coefficients: there `a + a⁻¹` is the multiple `z * ((a + a⁻¹) z⁻¹)` of `z`. -/
theorem exists_isKauffmanLambda_kauffmanA :
    ∃ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanLambda kauffmanA (T 1) Λ :=
  exists_isKauffmanLambda kauffmanA (T 1)
    (((kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) + ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) *
      T (-1) - 1)
    (by rw [sub_add_cancel, mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one])

end LinkPoly

namespace Knot

namespace Link

/-- The two-variable Kauffman polynomial `F(L)` of an oriented link `L` in `ℝ³`, a Laurent
polynomial in `a` and `z` with integer coefficients: `a ^ (-w(D)) * Λ(D)` for an oriented
diagram `D` of `L`, where `w(D)` is the writhe of `D` and `Λ` is Kauffman's invariant of regular
isotopy of unoriented diagrams with the parameters `a` and `z`.  Every link has an oriented
diagram (`Diagram.PD.exists_isDiagramOf_link`) and the invariant `Λ` exists
(`LinkPoly.exists_isKauffmanLambda_kauffmanA`); the diagram and the function used here are ones
that these theorems provide.

See more: ohtsuki-problems-invariants p.18
See more: ohtsuki-problems-invariants p.19
Convention: the empty link, which the source does not consider, gets the value 1; Laurent polynomials in a and z are Laurent polynomials in z over the Laurent polynomials in a, so a is C (T 1) and z is T 1; links are parametrized links in ℝ³, directed by their parametrization, with numbered components. -/
noncomputable def kauffmanPolynomial {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ℤ[T;T⁻¹][T;T⁻¹] :=
  if n = 0 then 1
  else
    ((LinkPoly.kauffmanA ^ (-(Diagram.PD.exists_isDiagramOf_link L).choose.writhe
      (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) :
        ℤ[T;T⁻¹][T;T⁻¹]) *
      LinkPoly.exists_isKauffmanLambda_kauffmanA.choose
        (Diagram.PD.exists_isDiagramOf_link L).choose

end Link

end Knot
