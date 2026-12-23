import Mathlib.Geometry.RingedSpace.SheafedSpace
import Mathlib.Algebra.Category.Ring.Basic

/-!
# Ringed spaces

A ringed space is a topological space together with a sheaf of rings on it. Mathlib has the
notion for sheaves with values in any category, `AlgebraicGeometry.SheafedSpace`, and names the
case of commutative rings `AlgebraicGeometry.RingedSpace`; here the sheaf takes its values in
all rings.
-/

universe u

namespace Geometry

/-- A ringed space `(X, O_X)`: a topological space `X` with a sheaf of rings `O_X` on `X`, so that
the sections over each open set form a ring and the restriction maps are ring homomorphisms.
With the morphisms of sheafed spaces, a continuous map together with a morphism of sheaves over
it, ringed spaces are the objects of a category.

Convention: the rings need not be commutative; `AlgebraicGeometry.RingedSpace` of Mathlib is the
case of sheaves of commutative rings.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.91.
See more: Stacks Project, Tag 0090, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes 2021),
Ch. 4, Definition 4.1
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.16.
See more: Stacks Project, Tag 0090, Definition 6.25.1; Gathmann, Algebraic Geometry (class notes 2021),
Ch. 4, Definition 4.1 -/
abbrev RingedSpace : Type (u + 1) :=
  AlgebraicGeometry.SheafedSpace.{u + 1, u, u} RingCat.{u}

end Geometry
