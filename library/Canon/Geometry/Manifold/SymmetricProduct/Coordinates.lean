/-
The points of an unordered tuple, and the coordinates that the coefficients of polynomials give
on the symmetric product of the complex plane.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Basic
import Canon.Lemmas.SymmetricProduct.Monic

/-!
# Polynomial coordinates on the symmetric product

An unordered `d`-tuple of complex numbers is the tuple of the roots of one monic polynomial of
degree `d`, and is given by the `d` lower coefficients of this polynomial.  For a function `f`
from `S` to the complex numbers this gives the coordinates of the unordered tuples of points of
`S`: the coefficients of the product of the factors `X - f x`.

## Main definitions

* `SymmetricProductSpace.points s`: the multiset of the points of the unordered tuple `s`.
* `SymmetricProductSpace.map f s`: the unordered tuple of the images of the points of `s`.
* `SymmetricProductSpace.coefficients f s`: the lower coefficients of the product of the
  polynomials `X - f x` over the points `x` of the unordered tuple `s`.
* `SymmetricProductSpace.ofCoefficients g e`: the unordered tuple of the images under `g` of
  the roots of the monic polynomial with the lower coefficients `e`.
-/

open Polynomial

universe u

namespace SymmetricProductSpace

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The multiset of the `d` points of an unordered tuple. -/
def points (s : SymmetricProductSpace S d) : Multiset S :=
  Subtype.val (show Sym S d from s)

/-- The unordered tuple of the images under `f` of the points of an unordered tuple. -/
def map {T : Type*} [TopologicalSpace T] (f : S → T) (s : SymmetricProductSpace S d) :
    SymmetricProductSpace T d :=
  Sym.map f (show Sym S d from s)

/-- The monic complex polynomial of degree `d` with the lower coefficients `e`: the polynomial
`X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_1 X + e_0`. -/
noncomputable def monicPolynomial (e : Fin d → ℂ) : ℂ[X] :=
  X ^ d + ∑ i : Fin d, C (e i) * X ^ (i : ℕ)

/-- The coordinates of the unordered tuple `s` of points of `S` for the complex function `f` on
`S`: the coefficients of `1, X, …, X ^ (d-1)` in the product of the polynomials `X - f x` over
the points `x` of `s`.  Up to signs they are the elementary symmetric functions of the numbers
`f x`. -/
noncomputable def coefficients (f : S → ℂ) (s : SymmetricProductSpace S d) : Fin d → ℂ :=
  fun i => (((points s).map fun x => X - C (f x)).prod).coeff i

/-- The unordered tuple of the images under `g` of the `d` roots, counted with multiplicity, of
the monic polynomial of degree `d` with the lower coefficients `e`. -/
noncomputable def ofCoefficients (g : ℂ → S) (e : Fin d → ℂ) : SymmetricProductSpace S d :=
  ⟨(monicPolynomial e).roots.map g,
    (Multiset.card_map g _).trans (card_roots_X_pow_add_sum_fin e)⟩

end SymmetricProductSpace
