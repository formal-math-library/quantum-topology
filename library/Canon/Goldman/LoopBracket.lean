/-
Free homotopy classes of loops on a surface and Goldman's bracket of transversal curves.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Path

/-!
# Goldman's bracket of closed curves

A surface is a manifold modelled on `J : ModelWithCorners ℝ ℝ² H`, with or without boundary, and
a closed curve is a smooth map of the circle into it.  Where two curves cross transversally at
`p = α s = β t` the crossing has a sign and the loops of the two curves at `p` have a product,
whose free homotopy class enters Goldman's bracket.

## Main definitions

* `Goldman.FreeLoopClass S`: free homotopy classes of loops.
* `Goldman.IsGenericPair α β`, `Goldman.MeetsInGeneralPosition α β`: two notions of position.
* `Goldman.intersectionSign o α β s t`: the sign of a crossing.
* `Goldman.productLoop α β s t h`: the product of the two loops at a crossing.
* `Goldman.loopBracket o α β`: the sum over the crossings of sign times class of the product.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Goldman

/-- The set of free homotopy classes of loops in a space `S`: continuous maps of the circle up to
homotopy.  For a path-connected `S` they correspond to the conjugacy classes of the fundamental
group (`Goldman.exists_freeLoopClass_equiv_conjClasses`).

See more: goldman-invariant-functions p.28 -/
def FreeLoopClass (S : Type*) [TopologicalSpace S] : Type _ :=
  Quotient (⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ : Setoid C(Circle, S))

/-- The free homotopy class of a loop. Two loops have one class exactly when they are freely
homotopic (`Goldman.FreeLoopClass.mk_eq_mk_iff`). In a path-connected space it is the conjugacy
class of the loop in the fundamental group (`Goldman.exists_freeLoopClass_equiv_conjClasses`).

See more: goldman-invariant-functions p.28 -/
def FreeLoopClass.mk {S : Type*} [TopologicalSpace S] (c : C(Circle, S)) : FreeLoopClass S :=
  Quotient.mk _ c

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity at `s` of a closed curve run counterclockwise, in the plane that models the
tangent space at the point of the curve. -/
def circleVelocity (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    EuclideanSpace ℝ (Fin 2) :=
  show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ => α (s * Circle.exp u)) 0 (1 : ℝ)

/-- The closed curves `α` and `β` form a generic pair: both are immersions and `α ⊔ β`, a map of
two circles, has no multiple points except transverse double points, those of each curve with
itself included. Any two free classes have a generic pair of representatives
(`Goldman.exists_isGenericPair`).

See more: goldman-invariant-functions p.28 -/
def IsGenericPair (α β : C^∞⟮𝓡 1, Circle; J, S⟯) : Prop :=
  (∀ s, circleVelocity α s ≠ 0) ∧ (∀ t, circleVelocity β t ≠ 0) ∧
    (∀ p : S, (Sum.elim α β ⁻¹' {p}).encard ≤ 2) ∧
    ∀ a b : Circle ⊕ Circle, a ≠ b → Sum.elim α β a = Sum.elim α β b →
      LinearIndependent ℝ
        ![Sum.elim (circleVelocity α) (circleVelocity β) a,
          Sum.elim (circleVelocity α) (circleVelocity β) b]

/-- The closed curves `α` and `β` are in general position: both are immersions, they meet at
finitely many points, transversally, and each point where they meet is a simple point of both. Any
two free homotopy classes have representatives that do (`Goldman.exists_meetsInGeneralPosition`). On
a Hausdorff surface the finiteness of the crossings follows from the other conditions
(`Goldman.meetsInGeneralPosition_iff`).

See more: goldman-invariant-functions p.20
Convention: neither curve is restricted away from the points where the two meet, and minimal intersection is not asked. -/
def MeetsInGeneralPosition (α β : C^∞⟮𝓡 1, Circle; J, S⟯) : Prop :=
  (∀ s, circleVelocity α s ≠ 0) ∧ (∀ t, circleVelocity β t ≠ 0) ∧
    {st : Circle × Circle | α st.1 = β st.2}.Finite ∧
    ∀ s t, α s = β t →
      LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t] ∧
        (∀ s', α s' = α s → s' = s) ∧ ∀ t', β t' = β t → t' = t

variable [IsManifold J ∞ S]

/-- The sign at `α s = β t` of the intersection of `α` and `β` in the oriented surface: `1` when
the velocity of `α` followed by that of `β` is a positive basis, `-1` when it is a negative one. It
is the intersection sign of the two curves as maps of the circle, with its counterclockwise
orientation, to the surface: `Goldman.intersectionSign_eq_manifold`.

See more: goldman-invariant-functions p.28
Convention: the value is `0` when the two velocities are dependent; it is meant for `α s = β t`, both velocities being read in the tangent space at that point. -/
def intersectionSign (o : Manifold.Orientation J S) (α β : C^∞⟮𝓡 1, Circle; J, S⟯)
    (s t : Circle) : ℤ :=
  (SignType.sign ((Module.Ray.someVector (o.toFun (α s))) fun i =>
    ![circleVelocity α s, circleVelocity β t] (Fin.cast finrank_euclideanSpace_fin i)) : SignType)

omit [IsManifold J ∞ S] in
/-- The loop at `α s` that runs once around the curve `α` from `s`, counterclockwise. -/
def loopFrom (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) : Path (α s) (α s) where
  toFun u := α (s * Circle.exp (2 * π * u))
  continuous_toFun := α.contMDiff.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

omit [IsManifold J ∞ S] in
/-- The map of the circle that runs through a loop once, from the point `1`. -/
def circleMapOfLoop {p : S} (L : Path p p) : C(Circle, S) :=
  ⟨AddCircle.liftIco 1 0 L.extend ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    (AddCircle.liftIco_zero_continuous (by rw [L.extend_zero, L.extend_one])
      L.continuous_extend.continuousOn).comp
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩

omit [IsManifold J ∞ S] in
/-- The product at a common point `α s = β t` of the two curves, each taken as a loop based
there: the loop that runs once around `α` and then once around `β`.  In the fundamental group of the
surface at this point it is the product of the two loops, up to conjugation
(`Goldman.representsLoop_productLoop_iff`).  Its free homotopy class does not depend on the order of
the curves, by `Goldman.mk_productLoop_swap`; on the torus the curves of slopes `(m, n)` and
`(m', n')` have the product `(m + m', n + n')`, by `Goldman.Torus.mk_productLoop_line`.

See more: goldman-invariant-functions p.28 -/
def productLoop (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) (h : α s = β t) : C(Circle, S) :=
  circleMapOfLoop ((loopFrom α s).trans ((loopFrom β t).cast h h))

/-- Goldman's bracket of two closed curves with finitely many crossings: the sum over the
crossings `p` of `ε(p)` times the free homotopy class of the product at `p` of the two curves,
an element of the free abelian group on the free homotopy classes. For a generic pair it is the sum
over the points `p` at which the curves cross, with the product taken in `π₁(S, p)`
(`Goldman.loopBracket_eq_finsum_inter`). On a connected surface generic pairs of homotopic curves
have the same bracket: `Goldman.loopBracket_eq_of_isGenericPair`.

See more: goldman-invariant-functions p.28
Convention: the value is `0` when the curves meet with non-zero signs at infinitely many pairs of parameters; it is used for generic pairs and for curves in general position. -/
def loopBracket (o : Manifold.Orientation J S) (α β : C^∞⟮𝓡 1, Circle; J, S⟯) :
    FreeLoopClass S →₀ ℤ :=
  ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
    Finsupp.single (FreeLoopClass.mk (productLoop α β st.1.1 st.1.2 st.2))
      (intersectionSign o α β st.1.1 st.1.2)

end Goldman
