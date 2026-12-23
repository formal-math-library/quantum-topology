import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.AltSlice

/-!
# The left fibration classified by a functor to spaces

The universal left fibration is the projection to spaces of the slice of spaces under the point:
the fibre over a space is the space itself.  A functor `F : B ⟶ Spaces` classifies the base change
of the universal left fibration along `F`, whose fibre over `b` is the space `F b`.

## Main definitions

* `InfinityFoundations.pointedSpacesProjection`: the universal left fibration.
* `InfinityFoundations.classifiedFibration F`: the total space of its base change along `F`.
* `InfinityFoundations.classifiedFibration.proj F`: the projection of this base change to the base.
-/

universe w

open CategoryTheory Limits Simplicial SSet

noncomputable section

namespace InfinityFoundations

/-- The universal left fibration `Spaces_{*/} ⟶ Spaces`: the objects are spaces with a map from
the point, and the projection forgets the map. It is, up to an equivalence over the
infinity-category of spaces, the projection of the slice under the point:
`InfinityFoundations.isEquivalence_comparison_pointedSpaces`.

See more: lurie-htt p.231
Convention: the slice under the point is the alternative (fat) slice, which is equivalent over Spaces to the join slice. -/
def pointedSpacesProjection :
    InfinityCat.altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
      kanComplexNerve.{w}) ⟶ kanComplexNerve.{w} :=
  InfinityCat.altSlice.forget _

variable {B B' : SSet.{w + 1}}

/-- The total space of the left fibration classified by `F : B ⟶ Spaces`: the fibre product of
`B` with the slice of spaces under the point.

See more: lurie-htt p.231
Convention: `B` is any simplicial set of the universe of Spaces; the source's small ones are among them. -/
def classifiedFibration (F : B ⟶ kanComplexNerve.{w}) : SSet.{w + 1} :=
  pullback F pointedSpacesProjection

/-- The projection to `B` of the left fibration classified by `F : B ⟶ Spaces`.

See more: lurie-htt p.231 -/
def classifiedFibration.proj (F : B ⟶ kanComplexNerve.{w}) : classifiedFibration F ⟶ B :=
  pullback.fst _ _

/-- The map over `G : B' ⟶ B` from the left fibration classified by `G ≫ F` to the one
classified by `F`. -/
def classifiedFibration.baseChange (G : B' ⟶ B) (F : B ⟶ kanComplexNerve.{w}) :
    classifiedFibration (G ≫ F) ⟶ classifiedFibration F :=
  pullback.map _ _ _ _ G (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)

end InfinityFoundations
