import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.PresentableCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Cartesian fibrations and presentable fibrations

A Cartesian fibration transports objects of the fibres against the edges of the base, a
coCartesian one along them.  A presentable fibration does both and has presentable fibres.

## Main definitions

* `InfinityCat.IsCartesianFibration p`: every edge of the base has Cartesian lifts.
* `InfinityCat.IsPresentableFibration p`: a Cartesian and coCartesian fibration with presentable
  fibres.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {X S : SSet.{u}}

/-- A map `p : X ⟶ S` is a *Cartesian fibration* if it is an inner fibration and every edge of
`S` whose target is the image of a vertex `y` of `X` lifts to a `p`-Cartesian edge with
target `y`, that is to an edge whose opposite is coCartesian for the opposite of `p`.

See more: lurie-htt p.139 ; lurie-htt p.134
Convention: an edge is `p`-Cartesian when its opposite is coCartesian for the opposite map, which is the horn-filling description of Cartesian edges read in the opposite. -/
def IsCartesianFibration (p : X ⟶ S) : Prop :=
  InnerFibration p ∧ ∀ (y : X _⦋0⦌) (f : S _⦋1⦌), S.δ 0 f = p.app _ y →
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f ∧
      IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm e)

/-- A map `p : X ⟶ S` is a *presentable fibration* if it is a Cartesian and a coCartesian
fibration and each of its fibres is a presentable infinity-category.

See more: lurie-htt p.485
Convention: the fibre over a vertex is the simplices over its degeneracies; presentable is meant with respect to `w`-small simplicial sets. -/
structure IsPresentableFibration (p : X ⟶ S) : Prop where
  /-- Objects of the fibres are transported against the edges of the base. -/
  isCartesianFibration : IsCartesianFibration p
  /-- Objects of the fibres are transported along the edges of the base. -/
  isCoCartesianFibration : IsCoCartesianFibration p
  /-- The fibres are presentable. -/
  isPresentable : ∀ s, ∃ _ : Quasicategory (fibre p s : SSet.{u}),
    IsPresentable.{w} (fibre p s : SSet.{u})

end InfinityCat
