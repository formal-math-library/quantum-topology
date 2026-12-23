import Canon.HigherCat.HoCat
import Canon.TensorCat.TC.Presentation

/-!
# Identities and composites of 1-morphisms up to equivalence

In an `(∞, n)`-category with `n ≥ 2` the 1-morphisms from one object to another are the objects of
the homotopy category of an `(∞, n-1)`-category of morphisms, and identities and composites of
1-morphisms are determined up to equivalence only.  They are recorded here as a property and a
relation of objects of these homotopy categories, so that functors out of these categories can be
asked to respect them.

## Main definitions

* `CobordismGeneral.IsIdentityArrow X a`: the 1-morphism `a` is equivalent to the identity of its
  object.
* `CobordismGeneral.IsCompositeArrow X f g h`: the 1-morphism `h` is, up to equivalence, a
  composite of `f` followed by `g`.
-/

universe u

open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismGeneral

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- A 1-morphism from an object `x` to itself, given as an object of the homotopy category of the
morphisms from `x` to `x`, is an identity when it is equivalent, as an object of the (n+1)-uple
simplicial space of these morphisms, to the degenerate arrow on `x`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: identities are taken up to equivalence of 1-morphisms, the equality of morphisms of the homotopy category; stated for every (n+2)-uple simplicial space, the source's being (n+2)-fold Segal spaces, so that there are 2-morphisms. -/
def IsIdentityArrow {x : X.Obj} (a : hoCat (X.homSpace x x)) : Prop :=
  IsEquivalentObj (X.homSpace x x) a.as (X.idHom x)

/-- The 1-morphism `h` from `x` to `z` is a composite of the 1-morphism `f` from `x` to `y` and the
1-morphism `g` from `y` to `z`, `f` coming first, all three given as objects of the homotopy
categories of morphisms: there is a composition witness over the three objects whose first side
is equivalent to `f`, whose second side is equivalent to `g` and whose composite side is
equivalent to `h`.  In an (n+2)-fold Segal space every composable pair has a composite, and its
class is the composite of the two classes in the homotopy category of the space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.15
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: composition is a relation, written in the order of travel and taken up to equivalence of 1-morphisms; stated for every (n+2)-uple simplicial space, the source's being (n+2)-fold Segal spaces. -/
def IsCompositeArrow {x y z : X.Obj} (f : hoCat (X.homSpace x y)) (g : hoCat (X.homSpace y z))
    (h : hoCat (X.homSpace x z)) : Prop :=
  TensorCat.IsCompositeArrow X f.as g.as h.as

end CobordismGeneral
