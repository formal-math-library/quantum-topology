/-
The pair of pants cobordism as a morphism of the oriented bordism category.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.PantsPlacement

/-!
# The pair of pants cobordism

The pair of pants `P` is the closed unit disc of the complex plane with the open discs of radius
`1 / 4` about `-1 / 2` and `1 / 2` removed, with the orientation of the plane.  As a cobordism
from two circles to one circle, the circles of its two holes are the first and the second
incoming circle, through `z ↦ -1 / 2 + z / 4` and `z ↦ 1 / 2 + z / 4`, and the unit circle is its
outgoing circle, through `z ↦ z`.

## Main definitions

* `BordismB.pantsCobordism.IsModel W ι`: the map `ι` identifies the bordism `W` with `P`, its
  ends going to the three boundary circles as above.
* `BordismB.pantsCobordism`: the morphism from two circles to one circle of the oriented bordism
  category which the bordisms with this model represent.

## Implementation notes

A bordism (`BordismB`) carries collars of its ends, and `P` with its boundary identifications
does not fix them.  The definition therefore takes the class of a bordism that has the model,
picked by `Classical.choose`: a bordism with the model exists
(`BordismB.pantsCobordism.exists_model`), and the bordisms that have the model are one class of
the bordism category, whatever their collars.  The theorem is stated with the five properties
written out, and the definition names it for the case, which does not occur, that no bordism has
`BordismB.pantsCobordism.IsModel`.
-/

open CategoryTheory

noncomputable section

namespace BordismB

/-- The map `ι` identifies the bordism `W` from two circles to one circle with the pair of pants
`P` and its boundary identifications: it embeds `W` in the plane preserving orientation, its
image is the closed unit disc with the open discs of radius `1 / 4` about `-1 / 2` and `1 / 2`
removed, the first and the second incoming circle go to the circles of the two holes by
`z ↦ -1 / 2 + z / 4` and `z ↦ 1 / 2 + z / 4`, and the outgoing circle goes to the unit circle by
`z ↦ z`. -/
def pantsCobordism.IsModel (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧
    Set.range ι =
      Metric.closedBall 0 1 \ (Metric.ball (-1 / 2) (1 / 4) ∪ Metric.ball (1 / 2) (1 / 4)) ∧
    (∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4) ∧
    (∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4) ∧
    ∀ z : Circle, ι (W.outCollar (Manifold.halfLineMk 0, z)) = z

/-- A bordism from two circles to one circle with the model of the pair of pants `P` exists: a
bordism `W` and a map `ι` with the five properties that `BordismB.pantsCobordism.IsModel W ι`
asks for.  They are written out, so that the statement does not depend on that definition. -/
theorem pantsCobordism.exists_model :
    ∃ (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ), W.IsPlanarEmbedding ι ∧
      Set.range ι =
        Metric.closedBall 0 1 \ (Metric.ball (-1 / 2) (1 / 4) ∪ Metric.ball (1 / 2) (1 / 4)) ∧
      (∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4) ∧
      (∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4) ∧
      ∀ z : Circle, ι (W.outCollar (Manifold.halfLineMk 0, z)) = z :=
  ⟨pants, exists_isPlanarEmbedding_pants_quarter⟩

/-- The pair of pants cobordism, a morphism from the disjoint union of two circles to the circle
in the oriented bordism category: the class of a bordism identified with the pair of pants `P`
(`BordismB.pantsCobordism.IsModel`), the closed unit disc of the plane with the open discs of radius
`1 / 4` about `-1 / 2` and `1 / 2` removed, with the orientation of the plane.  The circles of
the two holes are the first and the second incoming circle, through `z ↦ -1 / 2 + z / 4` and
`z ↦ 1 / 2 + z / 4`, and the unit circle is the outgoing circle, through `z ↦ z`.

See more: bcgp-non-semisimple-tqft p.26
See more: bcgp-non-semisimple-tqft p.26
Convention: a bordism carries collars, which these data do not fix; a bordism with the model exists and all of them are one class, whatever the collars, so nothing depends on the one chosen. The co-pants of the source is the class of their reverses (`BordismB.reverse`), from one circle to two. -/
def pantsCobordism : circle.sum circle ⟶ circle :=
  open Classical in
  Hom.mk (if h : ∃ (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ),
      pantsCobordism.IsModel W ι then Classical.choose h
    else Classical.choose pantsCobordism.exists_model)

end BordismB
