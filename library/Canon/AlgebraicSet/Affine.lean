import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Adjoin.FG

/-!
# Affine algebraic sets

An affine algebraic set over a field `k` is given here without a choice of coordinates, by its
points and its regular functions: a type of points and a finitely generated algebra of functions
from the points to `k`, such that the points are the homomorphisms of `k`-algebras from this
algebra to `k`.  A set of common zeros of polynomials in an affine space `k^m`, with the
polynomial functions, is an affine algebraic set, and every affine algebraic set is of this
kind: any finite family of generators of the regular functions embeds the points in an affine
space, with an image cut out by polynomial equations.

## Main definition

* `AffineAlgebraicSet k`: an affine algebraic set over the field `k`.
-/

universe u v

/-- An affine algebraic set over a field `k`, given without a choice of coordinates: a type of
points together with a finitely generated algebra of functions on the points with values in
`k`, the regular functions, such that evaluation at the points is a bijection from the points
onto the homomorphisms of `k`-algebras from the regular functions to `k`.

A set of common zeros of polynomials in `k^m`, with the polynomial functions, is of this kind,
and every affine algebraic set is so given, by any finite family of generators of the regular
functions.

See more: standard textbooks -/
structure AffineAlgebraicSet (k : Type v) [Field k] where
  /-- The points of the algebraic set. -/
  Point : Type u
  /-- The regular functions, a subalgebra of the algebra of all functions from the points to
  the field. -/
  regularFunctions : Subalgebra k (Point → k)
  /-- The algebra of regular functions is finitely generated. -/
  fg : regularFunctions.FG
  /-- Every homomorphism of `k`-algebras from the regular functions to `k` is the evaluation at
  exactly one point. -/
  bijective_eval : Function.Bijective fun x : Point =>
    (Pi.evalAlgHom k (fun _ : Point => k) x).comp regularFunctions.val
