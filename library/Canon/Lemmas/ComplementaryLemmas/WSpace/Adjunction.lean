import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable
import Canon.Lemmas.ComplementaryLemmas.WSpace.FreeUnbased

/-!
# The left adjoint of the evaluation of W-spaces

A W-space is a continuous functor from the category `W` of finite based CW-spaces to based spaces.
For `A` in `W` the evaluation at `A`, as a functor from W-spaces to topological spaces, has a left
adjoint: it sends a topological space `X` to the free continuous functor on `X`.

## Main statements

* `ComplementaryLemmas.WSpace.freeContinuous`: the free continuous functor on a topological space.
* `ComplementaryLemmas.WSpace.freeW`: the functor from topological spaces to W-spaces.
* `ComplementaryLemmas.WSpace.freeWAdjunction`: it is left adjoint to the evaluation at `A`.
* `ComplementaryLemmas.WSpace.freeW_map_app`: its effect on maps.
-/

universe u v

open CategoryTheory PointedTop

noncomputable section

namespace ComplementaryLemmas.WSpace

/-- The free continuous functor on a topological space `X`, for the evaluation at `A`. -/
def freeContinuous {P : ObjectProperty PointedTop.{u}} (A : P.FullSubcategory) (X : Type v)
    [TopologicalSpace X] : ContinuousFunctorOn.{u, max u v} P where
  toFunctor := freeOnSpace A X
  continuous_map K L T _ _ _ f hf := freeOnSpace_continuous A K L T f hf
  map_const K L := freeOnSpace_const A K L

/-- The maps of W-spaces from the free one on `X` to `Y` correspond to the continuous maps from `X`
to `Y(A)`. -/
def freeWHomEquiv (A : FiniteCW.{0}) (X : TopCat.{0})
    (Y : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) :
    InducedCategory.Hom (freeContinuous A X) Y ≃ (X ⟶ (WSpace.eval A).obj Y) :=
  Equiv.ofBijective (fun φ => TopCat.ofHom ((φ.hom.app A).1.comp (freeOnSpaceUnit A X))) <|
    (Function.bijective_iff_existsUnique _).2 fun g => by
      obtain ⟨φ, hφ, h⟩ := existsUnique_hom A Y.toFunctor
        (fun K L _ _ _ _ => Y.continuous_map K L) Y.map_const g.hom
      exact ⟨⟨φ⟩, TopCat.ext hφ, fun ψ hψ => InducedCategory.hom_ext
        (h ψ.hom (ConcreteCategory.congr_hom hψ))⟩

/-- The functor from topological spaces to W-spaces which sends `X` to the free W-space on `X`, for
the evaluation at `A`. -/
def freeW (A : FiniteCW.{0}) : TopCat.{0} ⥤ InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)) :=
  Adjunction.leftAdjointOfEquiv (G := WSpace.eval A) (F_obj := fun X => freeContinuous A X)
    (freeWHomEquiv A) fun _ _ _ _ _ => rfl

/-- The free functor is left adjoint to the evaluation at `A`. -/
def freeWAdjunction (A : FiniteCW.{0}) : freeW A ⊣ WSpace.eval A :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The free functor on a continuous map `f` sends the class of `(g, x)` to the class of
`(g, f x)`. -/
theorem freeW_map_app (A B : FiniteCW.{0}) {X Y : TopCat.{0}} (f : X ⟶ Y) (g : A.obj ⟶ B.obj)
    (x : X) : (((freeW A).map f).hom.app B).1 (freeMk g x) = freeMk g (f x) := by
  have h := ConcreteCategory.congr_hom ((freeWAdjunction A).unit.naturality f) x
  have n := ((freeW A).map f).hom.naturality (ObjectProperty.homMk g : A ⟶ B)
  exact (congrArg (fun k : freeValue A.obj X A.obj ⟶ freeValue A.obj Y B.obj =>
    k.1 (freeOnSpaceUnit A X x)) n).trans (congrArg (freeMap g).1 h.symm)

end ComplementaryLemmas.WSpace
