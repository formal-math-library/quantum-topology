/-
The choice of points induced on a pull-back of a principal bundle.
-/
import Canon.FiniteGauge.Pullback

/-!
# The choice of points induced on a pull-back

A choice of a point in every fibre of a principal bundle `P` over a space `X` induces one for
every pull-back of `P`, in particular for the restriction of `P` to a surface in `X`, a part of
the boundary of a manifold or a summand of a disjoint union.  The values of the elements of
the lines of the restrictions at the induced choices are the coordinates in which the action
of a bundle on a manifold with boundary and the products of sections over a disjoint union are
written.

## Main definitions

* `FiniteGauge.PrincipalBundleB.pullbackPoints P f S`: the choice of a point in every fibre of
  the pull-back `f^*P` that a choice `S` of a point in every fibre of `P` induces.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **choice of points induced on a pull-back**: for a principal `Γ`-bundle `P` over `X`,
a map `f` from `Y` to `X` and a choice `S` of a point in every fibre of `P`, the choice of a
point in every fibre of the pull-back `f^*P` which takes, over `y`, the point `(y, S (f y))`.
A choice of a point in every fibre is a classifying map of the bundle, in the simplicial model
of the classifying space, and the induced choice is its composition with `f`.  When `f` is the
inclusion of a subspace, it is the restriction of the choice `S` to the restriction of `P`.
A choice of points is any function that picks a point in every fibre, with no condition of
continuity; the points of the pull-back `FiniteGauge.PrincipalBundleB.pullback` over `y` are the
pairs `(y, e)` with `e` in the fibre of `P` over `f y`. -/
def pullbackPoints (P : PrincipalBundleB Γ X) (f : C(Y, X)) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∀ y, (P.pullback f).proj ⁻¹' {y} :=
  fun y => ⟨(⟨(y, (S (f y)).1), (S (f y)).2.symm⟩ :
    {q : Y × P.TotalSpace // f q.1 = P.proj q.2}), rfl⟩

end PrincipalBundleB

end FiniteGauge
