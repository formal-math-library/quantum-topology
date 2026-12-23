import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Invertible arrows of a simplicial space, through its homotopy category

An arrow of a simplicial space `X`, a point of its level `1`, has a class in the homotopy
category of `X`: a morphism from the source of the arrow to its target. The arrow is invertible
when that class is an isomorphism, and the invertible arrows span a simplicial subset of the
level `1`.

## Main definitions

* `HigherCat.hoClass X f`: the class of the arrow `f` in the homotopy category of `X`.
* `HigherCat.IsHoInvertible X f`: the class of `f` is an isomorphism of the homotopy category.
* `HigherCat.hoInvertibles X`: the simplicial subset of the level `1` on the invertible arrows.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable (X : SimplicialObject SSet.{u})

/-- The class of an arrow `f` of a simplicial space `X` in the homotopy category of `X`: the
morphism from the source of `f` to the target of `f` given by the point of the space of arrows
that consists of `f` and two constant paths. Here `X` is regarded as a 1-uple simplicial space,
whose objects are the points of `X_0`. -/
noncomputable def hoClass (f : (X _⦋1⦌) _⦋0⦌) :
    hoCat.mk (X := ofSimplicial.obj X) (edgeSource X f) ⟶ hoCat.mk (edgeTarget X f) :=
  hoCat.homOfEdge (X := ofSimplicial.obj X) f (ofSimplicial_objZero X _).symm
    (ofSimplicial_objZero X _).symm

/-- An arrow `f` of a simplicial space `X`, a point of the space `X_1`, is invertible when its
class in the homotopy category of `X`, a morphism from the source of `f` to the target of `f`,
is an isomorphism.

See more: lurie-classification-tft-cobordism-hypothesis p.30
See more: calaque-scheimbauer-infinity-n-cobordisms p.7
See more: lurie-classification-tft-cobordism-hypothesis p.30
Convention: stated for every simplicial space, with the homotopy category given by generators and relations; for a Segal space its morphisms are the path components of the spaces of arrows, and the condition says that the class of `f` has a left inverse and a right inverse. -/
def IsHoInvertible (f : (X _⦋1⦌) _⦋0⦌) : Prop :=
  IsIso (hoClass X f)

/-- The subspace of invertible elements of a simplicial space `X`: the simplicial subset of the
space `X_1` of the simplices all of whose vertices are invertible arrows. Its points are the
invertible points of `X_1`.

See more: lurie-classification-tft-cobordism-hypothesis p.31
See more: lurie-classification-tft-cobordism-hypothesis p.30
See more: lurie-classification-tft-cobordism-hypothesis p.31
Convention: a subspace is the full simplicial subset on a set of points, and it is stated for every simplicial space; for a Segal space invertibility is constant on the path components of `X_1`, so that this is a union of path components. -/
def hoInvertibles : (X _⦋1⦌).Subcomplex where
  obj n := {s | ∀ i : Fin (n.unop.len + 1),
    IsHoInvertible X ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s)}
  map {n m} f s hs i := by
    have h := hs (f.unop.toOrderHom i)
    rw [← SimplexCategory.const_comp, op_comp, Functor.map_comp_apply] at h
    exact h

end HigherCat
