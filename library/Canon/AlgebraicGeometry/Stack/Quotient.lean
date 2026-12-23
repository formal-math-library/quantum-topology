/-
The quotient stack of a group scheme acting on a scheme.
-/
import Canon.AlgebraicGeometry.Stack.ActionPrestack
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Over

/-!
# Quotient stacks

For a group scheme `G` over `S` acting on a scheme `X` over `S`, the action groupoid
`G ×_S X ⇉ X` has as its `T`-points the category whose objects are the points `x : T ⟶ X` and
whose morphisms `x ⟶ y` are the `g : T ⟶ G` with `g • x = y`.  As `T` varies these categories
form the prestack `AlgebraicGeometry.actionPrestack`.  The quotient stack `X/G` is
its stackification for the étale topology: a stack together with a map from the prestack that is
fully faithful and locally essentially surjective.

## Main definitions

* `AlgebraicGeometry.IsQuotientStack G X φ`: the map `φ` from the action prestack exhibits its
  target as the quotient stack of `G` acting on `X`.
-/

universe w u

open CategoryTheory Bicategory Opposite CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- `φ` exhibits `F` as the **quotient stack** `X/G` of the action of the smooth group scheme `G`
on the scheme `X` over `S`: `F` is a stack in groupoids for the étale topology on `S`-schemes,
and `φ`, a map from the prestack of action groupoids `G ×_S X ⇉ X` to `F`, is the stackification
map: over every `T` it is fully faithful, and every object of `F` over `T` is, on the members of
an étale covering of `T`, isomorphic to the image of a point of `X`.

The last two conditions say that `φ` becomes an equivalence after stackification, so that `F` is
the geometric realization of the action groupoid in stacks: its realization among prestacks, the
groupoid of points over each `T`, followed by stackification.

See more: gaitsgory-rozenblyum-vol1 p.171
See more: gaitsgory-rozenblyum-vol1 p.170
See more: gaitsgory-rozenblyum-vol1 p.171
Convention: schemes are ordinary schemes; their groupoids of points are 1-truncated, so stacks are étale stacks in groupoids on `S`-schemes, equivalently 1-truncated étale sheaves of spaces; left action, source the projection, target the action, later arrow first in products. -/
structure IsQuotientStack {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
    (φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F) : Prop where
  /-- The group scheme is smooth. -/
  smooth : Smooth G.hom
  /-- The target satisfies étale descent. -/
  isStack : F.IsStack (Scheme.etaleTopology.over S)
  /-- The target takes values in groupoids. -/
  isGroupoid (T : Over S) : IsGroupoid (F.obj (.mk (op T)))
  /-- The map is full. -/
  full (T : Over S) : (φ.app (.mk (op T))).toFunctor.Full
  /-- The map is faithful. -/
  faithful (T : Over S) : (φ.app (.mk (op T))).toFunctor.Faithful
  /-- Every object of the target comes from a point of `X` locally. -/
  locally_exists (T : Over S) (y : F.obj (.mk (op T))) :
    ∃ R ∈ (Scheme.etaleTopology.over S) T, ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f →
      ∃ x : T' ⟶ X, Nonempty
        ((φ.app (.mk (op T'))).toFunctor.obj (.of x) ≅ (F.map f.op.toLoc).toFunctor.obj y)

end AlgebraicGeometry
