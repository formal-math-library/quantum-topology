import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence

/-!
# CoCartesian fibrations with lifts up to equivalence

A functor `π` of infinity-categories is a coCartesian fibration when every morphism out of the
image of an object `x` lifts, up to equivalence, to a `π`-coCartesian morphism out of `x`.
Here the lift need not lie over the given morphism on the nose: its image is the given
morphism up to an invertible morphism at the target.

The functor is any map of quasicategories; it need not be an inner fibration.  Horn filling
describes the coCartesian morphisms of an inner fibration only, and it is not invariant under
equivalence for other maps.  A morphism is therefore called coCartesian for `π` when it becomes
a coCartesian edge for an inner fibration through which `π` factors by an equivalence out of
its source.

## Main definitions

* `InfinityCat.IsCoCartesianEdgeOfFunctor π f`: the edge `f` is coCartesian for the map `π`.
* `InfinityCat.IsCoCartesianFibrationUpToEquivalence π`: the map `π` of quasicategories is a
  coCartesian fibration, with lifts taken up to equivalence.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C D : SSet.{u}}

/-- An edge `f` of `C` is *coCartesian for a map `π : C ⟶ D`*, which need not be an inner
fibration, if `π` is the composite of an equivalence of infinity-categories `j : C ⟶ C'` and an
inner fibration `p : C' ⟶ D` for which the image of `f` under `j` is a `p`-coCartesian edge. -/
def IsCoCartesianEdgeOfFunctor (π : C ⟶ D) (f : C _⦋1⦌) : Prop :=
  ∃ (C' : SSet.{u}) (j : C ⟶ C') (p : C' ⟶ D),
    IsEquivalence j ∧ j ≫ p = π ∧ InnerFibration p ∧ IsCoCartesianEdge p (j.app _ f)

/-- A map `π : C ⟶ D` of quasicategories is a *coCartesian fibration, with lifts taken up to
equivalence*, if for every object `x` of `C` and every morphism `f` of `D` from `π x` to an
object `d` there are a morphism `f'` of `C` from `x` to some object `y` that is coCartesian for
`π`, and an invertible morphism `e` of `D` from `π y` to `d`, such that `f` is a composite of
`π f'` followed by `e`.

See more: lurie-classification-tft-cobordism-hypothesis p.63
See more: lurie-classification-tft-cobordism-hypothesis p.64
See more: lurie-classification-tft-cobordism-hypothesis p.64
Convention: infinity-categories are quasicategories, functors are maps of simplicial sets, inner fibrations or not; a morphism is coCartesian for a map when its image is a coCartesian edge of an inner fibration equivalent to the map; for simplicial sets that are not quasicategories the predicate is false. -/
def IsCoCartesianFibrationUpToEquivalence (π : C ⟶ D) : Prop :=
  Quasicategory C ∧ Quasicategory D ∧
    ∀ (x : C _⦋0⦌) (d : D _⦋0⦌) (f : Edge (π.app _ x) d),
      ∃ (y : C _⦋0⦌) (f' : Edge x y) (e : Edge (π.app _ y) d),
        IsCoCartesianEdgeOfFunctor π f'.edge ∧ IsInvertibleEdge e ∧
          Nonempty (Edge.CompStruct (f'.map π) e f)

end InfinityCat
