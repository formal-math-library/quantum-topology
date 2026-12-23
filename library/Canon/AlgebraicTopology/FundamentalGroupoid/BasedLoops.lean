/-
The fundamental group of a space at a base point, by loops and concatenation.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The fundamental group at a base point, by loops and concatenation

The fundamental group `π₁(X, x)` of a space `X` at a point `x` is the set of classes of loops
based at `x`, two loops being identified when they are homotopic with fixed end points.  The
product of the classes of `f` and `g` is the class of the concatenation that runs through `f`
first and then through `g`.

Mathlib's `FundamentalGroup X x` is the group of endomorphisms of `x` in the fundamental
groupoid, where the product of `f` and `g` runs through `g` first.  The group defined here is
its opposite; the tests of the companion file give the isomorphisms with Mathlib's group, with
`FundamentalGroup.Concat` and with the group of a path-connected space without base point.

## Main definitions

* `Topology.BasedLoopClass X x`: the set of classes of loops based at `x`, with its group
  structure by concatenation, and `Topology.BasedLoopClass.mk f`, the class of a loop `f`.
* `Topology.fundamentalGroupAt X x`: the fundamental group `π₁(X, x)`, as a bundled group.
-/

universe u

namespace Topology

variable (X : Type u) [TopologicalSpace X]

/-- The set of classes of loops of `X` based at `x`: the paths from `x` to `x`, up to homotopy
with fixed end points. -/
def BasedLoopClass (x : X) : Type u :=
  Path.Homotopic.Quotient x x

namespace BasedLoopClass

variable {X} {x : X}

/-- The class `[f]` of a loop `f` based at `x`. -/
def mk (f : Path x x) : BasedLoopClass X x :=
  Path.Homotopic.Quotient.mk f

/-- The classes of loops based at `x` form a group: the product of two classes is the class of
the concatenation that runs through a loop of the first class and then through a loop of the
second, the unit is the class of the constant loop, and the inverse of a class is the class of
the reversed loop. -/
noncomputable instance instGroup : Group (BasedLoopClass X x) where
  mul a b := Path.Homotopic.Quotient.trans a b
  one := Path.Homotopic.Quotient.refl x
  inv a := Path.Homotopic.Quotient.symm a
  mul_assoc a b c := Path.Homotopic.Quotient.trans_assoc a b c
  one_mul a := Path.Homotopic.Quotient.refl_trans a
  mul_one a := Path.Homotopic.Quotient.trans_refl a
  inv_mul_cancel a := Path.Homotopic.Quotient.symm_trans a

end BasedLoopClass

/-- The fundamental group `π₁(X, x)` of the topological space `X` at the base point `x`, as a
bundled group.  Its elements are the classes of loops based at `x`, that is of paths from `x` to
`x`, two loops being identified when they are homotopic with both end points fixed.  The product
of the classes of `f` and `g` is the class of the concatenation `f · g`, which runs through `f`
on the first half of the interval and through `g` on the second half; the unit is the class of
the constant loop, and the inverse of a class is the class of the reversed loop.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Lackenby, Topology and Groups, Definition / Theorem III.3; Møller, The fundamental group and
covering spaces, arXiv:1106.5650, Definition 1.4; Perrone, Notes on Category Theory,
arXiv:1912.10642
Original citation: Poonen (2017), Rational points on varieties, p.90.
See more: Lackenby, Topology and Groups, Definition / Theorem III.3; May, A Concise Course in Algebraic
Topology; Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 1.4
Convention: no hypothesis is put on the space, where a standard treatment takes it path-connected and semi-locally simply connected; the definition uses neither hypothesis. -/
noncomputable abbrev fundamentalGroupAt (x : X) : GrpCat.{u} :=
  GrpCat.of (BasedLoopClass X x)

end Topology
