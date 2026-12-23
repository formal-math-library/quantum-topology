import Canon.HigherCat.HomSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Condensations in n-uple simplicial spaces

A condensation of an object `x` onto an object `y` is defined by recursion on the number of
directions. Without any direction it is a path from `x` to `y`, so an equivalence, and in a
homotopically discrete space an equality. In `n + 1` directions it consists of two arrows
`f : x ⟶ y` and `g : y ⟶ x`, a composite `f ∘ g` of them, and a condensation of this composite
onto the identity arrow of `y` in the n-uple space of arrows from `y` to `y`. So for one
direction it is a retraction, and one direction more replaces every equation by a retraction.

## Main definitions

* `HigherFusion.Condensation X x y`: the type of condensations of `x` onto `y`.
* `HigherFusion.Condenses X x y`: some condensation of `x` onto `y` exists.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- A condensation of the object `x` onto the object `y` of an n-uple simplicial space `X`, by
recursion on `n`. For `n = 0` it is an edge from `x` to `y` in the space `X`. For `n + 1` it is a
composition witness `t` over the objects `y`, `x`, `y`, whose first side is `g : y ⟶ x`, whose
second side is `f : x ⟶ y` and whose long side is the composite `f ∘ g`, together with a
condensation of this composite onto the identity arrow of `y` in the n-uple simplicial space of
arrows from `y` to `y`.

See more: gaiotto-johnson-freyd-condensations-higher-categories p.11
Convention: weak n-categories and (∞,n)-categories are complete n-fold Segal spaces, where an edge is an equivalence and, in a homotopically discrete space, joins equal objects up to homotopy; the same formula serves for every n-uple simplicial space; a composite is given by its witness. -/
def Condensation : {n : ℕ} → (X : NUpleSimplicialSpace.{u} n) → X.Obj → X.Obj → Type u
  | 0, _, x, y => SSet.Edge x y
  | _ + 1, X, x, y =>
      Σ t : (X.compSpace y x y).Obj,
        Condensation (X.homSpace y y) (objMap (X.compComposite y x y) t) (X.idHom y)

namespace Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}

/-- The arrow `f : x ⟶ y` of a condensation of `x` onto `y`. -/
noncomputable def projection (c : Condensation X x y) : (X.homSpace x y).Obj :=
  objMap (X.compSecond y x y) c.1

/-- The arrow `g : y ⟶ x` of a condensation of `x` onto `y`. -/
noncomputable def inclusion (c : Condensation X x y) : (X.homSpace y x).Obj :=
  objMap (X.compFirst y x y) c.1

/-- The composite `f ∘ g : y ⟶ y` of the two arrows of a condensation of `x` onto `y`. -/
noncomputable def composite (c : Condensation X x y) : (X.homSpace y y).Obj :=
  objMap (X.compComposite y x y) c.1

/-- The condensation of the composite onto the identity arrow of `y` that a condensation of `x`
onto `y` contains. -/
noncomputable def inner (c : Condensation X x y) :
    Condensation (X.homSpace y y) c.composite (X.idHom y) :=
  c.2

end Condensation

/-- The object `x` condenses onto the object `y`, written `x ↠ y` in the sources: there is a
condensation of `x` onto `y`.

See more: gaiotto-johnson-freyd-condensations-higher-categories p.11 -/
def Condenses {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x y : X.Obj) : Prop :=
  Nonempty (Condensation X x y)

end HigherFusion
