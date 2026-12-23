import Canon.Bordism.Circle
import Canon.Bordism.Cylinder
import Canon.Bordism.Morse
import Canon.Bordism.TwoDim
import Canon.Manifold.Morse

/-!
# Elementary cobordisms

A Morse function `f` on a surface `Σ` cuts it, along regular levels, into parts
`f⁻¹ [a, b]` that contain one critical point each.  Such a part is an elementary cobordism: a
union of cylinders together with one further connected component, which is a disc or a pair of
pants.

## Main definitions

* `BordismB.IsTrivialBetween W f a b`: the part `f⁻¹ [a, b]` of the two-dimensional bordism `W` is
  a union of cylinders, each joining a circle of the level `a` to a circle of the level `b`.
* `BordismB.IsElementaryOfIndex f a b x k`: for a Morse function `f` adapted to the
  two-dimensional bordism `W` and levels `0 ≤ a` and `b ≤ 1`, the point `x` is the only critical
  point of `f` in the part `f⁻¹ [a, b]`, it lies strictly between the two levels and has index
  `k`, and the part is a union of cylinders, except for the connected component of `x`, which
  has the form that belongs to the index: a disc with outgoing boundary (`k = 0`), a disc with
  incoming boundary (`k = 2`) or a pair of pants (`k = 1`).
* `BordismB.IsElementaryOfKind W f a b x k`: the same condition on the part `f⁻¹ [a, b]` alone, the
  number `k` naming the form of the component of the point `x`.
* `BordismB.IsElementaryBetween W f a b x E`: the part `f⁻¹ [a, b]` is a union of cylinders,
  except for the connected component of the point `x`, which has the form of the bordism `E`.
* `BordismB.HasFormBetween W f a b x E`: the connected component of `x` in `f⁻¹ [a, b]` has the
  form of the bordism `E`.
-/

open scoped Manifold
open Set

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 1}

/-- The connected component of the point `x` in the part `f⁻¹ [a, b]` of the bordism `W` has the
form of the bordism `E`: there is a homeomorphism of this component onto `E` that carries its
points of the level `a` onto the incoming boundary of `E` and its points of the level `b` onto
the outgoing boundary of `E`. -/
def HasFormBetween (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) (x : W.carrier)
    (E : BordismB M' N') : Prop :=
  ∃ e : connectedComponentIn (f ⁻¹' Icc a b) x ≃ₜ E.carrier,
    e '' {y | f y = a} = E.inCollar '' {p | p.1.1 0 = 0} ∧
      e '' {y | f y = b} = E.outCollar '' {p | p.1.1 0 = 0}

/-- The part `f⁻¹ [a, b]` of the two-dimensional bordism `W`, between the levels `a` and `b` of
the function `f`, is a **trivial cobordism** from the level `a` to the level `b`, that is, a union
of cylinders: each of its connected components is a cylinder over a circle, which joins one circle
of the level `a` to one circle of the level `b`.

See more: moore-segal-dbranes-ktheory-2d-tft p.69
Convention: a cylinder is a homeomorphic copy of the cylinder over the circle, its two ends being the parts of the component on the levels `a` and `b`. -/
def IsTrivialBetween (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) : Prop :=
  ∀ x, f x ∈ Icc a b → HasFormBetween W f a b x (cylinder circle)

/-- The part `f⁻¹ [a, b]` of the two-dimensional bordism `W`, between the levels `a` and `b` of
the function `f`, is a union of cylinders except for the connected component of the point `x`,
which has the form of the bordism `E`; each cylinder joins a circle of the level `a` to a circle
of the level `b`. -/
def IsElementaryBetween (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) (x : W.carrier)
    (E : BordismB M' N') : Prop :=
  f x ∈ Icc a b ∧ HasFormBetween W f a b x E ∧
    ∀ y, f y ∈ Icc a b → y ∉ connectedComponentIn (f ⁻¹' Icc a b) x →
      HasFormBetween W f a b y (cylinder circle)

/-- The part `f⁻¹ [a, b]` of the two-dimensional bordism `W`, between the levels `a` and `b` of
the function `f`, is a union of cylinders except for the connected component of the point `x`,
and the number `k` names the form of this component: a disc with outgoing boundary for `k = 0`,
a disc with incoming boundary for `k = 2`, and for `k = 1` a pair of pants with two incoming
circles and one outgoing circle or a pair of pants with one incoming circle and two outgoing
circles.  No part is of the kind `k` for `k ≥ 3`. -/
def IsElementaryOfKind (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) (x : W.carrier)
    (k : ℕ) : Prop :=
  (k = 0 ∧ IsElementaryBetween W f a b x disc) ∨ (k = 2 ∧ IsElementaryBetween W f a b x cap) ∨
    (k = 1 ∧ (IsElementaryBetween W f a b x pants ∨ IsElementaryBetween W f a b x copants))

/-- The part `f⁻¹ [a, b]` of the two-dimensional bordism `W`, between the levels `a` and `b` of
the Morse function `f` adapted to `W`, is an **elementary cobordism** of index `k` at the point
`x`.  The levels satisfy `0 ≤ a` and `b ≤ 1`.  The point `x` is a critical point of `f` with
`a < f x < b`, and no other critical point of `f` has its value in `[a, b]`: the part contains
one critical point, and the two levels are regular.  The index of `x`, the number of negative
eigenvalues of the Hessian of `f` at `x`, is `k`.  The part is a cobordism from the level `a` to
the level `b` which is trivial, that is, a union of cylinders, except for one connected
component, the component of `x`, which has the one of four forms that belongs to the index.  It
is a disc with outgoing boundary for `k = 0`, a disc with incoming boundary for `k = 2`, and for
`k = 1` a pair of pants with two incoming circles and one outgoing circle or a pair of pants with
one incoming circle and two outgoing circles.

See more: moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the exceptional component is the component of the critical point `x` and has its form up to a homeomorphism matching the two ends; the Hessian is read in the preferred chart at `x`; nothing is elementary of index `k ≥ 3`. -/
def IsElementaryOfIndex {W : BordismB M N} (f : AdaptedMorseFunction W) (a b : ℝ)
    (x : W.carrier) (k : ℕ) : Prop :=
  0 ≤ a ∧ b ≤ 1 ∧ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ f.toFun x ∈ Ioo a b ∧
    (∀ y, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun y → f.toFun y ∈ Icc a b → y = x) ∧
    Manifold.morseIndexB (𝓡∂ 2) f.toFun x = k ∧ IsElementaryOfKind W f.toFun a b x k

end BordismB
