/-
The circle as a balanced pseudomonoid of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.CircleCells
import Canon.Bordism.SignatureBicategory

/-!
# The circle pseudomonoid of the componentwise-signature bordism bicategory

In the componentwise-signature bordism bicategory the circle, bounded by a disc, is a balanced
pseudomonoid: the balanced part of the presentation of that bicategory by generators and
relations, with the geometric meaning of the generators.  Forgetting the bounding manifolds it is
the circle pseudomonoid of the oriented bordism bicategory
(`BordismB.MonoidalCells.IsCirclePseudomonoid`).  The bounding manifolds are the simplest ones: a
disc, two balls, and 4-manifolds of signature zero.  Discs and balls are recognised by their
underlying spaces, so no model of them is chosen.

## Main definitions

* `Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid B P`: the balanced
  pseudomonoid `P` of the componentwise-signature bordism bicategory `B` is the circle.
* `…IsCirclePseudomonoid.IsDiscBounded A`: the bounding surface of the object `A` is a disc.
* `…IsCirclePseudomonoid.IsBallBounded f`: the bounding 3-manifold of the 1-morphism `f` is a
  ball.
* `…IsCirclePseudomonoid.StructureCells P φ`: each of the five invertible 2-cells of the
  balanced pseudomonoid `P` has the property `φ`.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace Bordism

open BordismB

/-- The bounding surface of the object `A` is a disc: it is homeomorphic to the closed unit disc
of the plane. -/
def ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid.IsDiscBounded (A : CSig.Obj) :
    Prop :=
  Nonempty (A.bounding.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)

/-- The bounding 3-manifold of the 1-morphism `f` is a ball: it is homeomorphic to the closed
unit ball of Euclidean 3-space.  Its closed-up surface is then a sphere. -/
def ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid.IsBallBounded {A B : CSig.Obj}
    (f : CSig.Hom A B) : Prop :=
  Nonempty (f.bounding.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Each of the five invertible 2-cells of the balanced pseudomonoid `P` of a symmetric monoidal
bicategory, which are the associator, the left unitor, the right unitor, the braiding and the
twist, has the property `φ` of 2-cells. -/
def ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid.StructureCells
    {M : SymMonBicat.{w, v, u}} (P : BalancedPseudomonoid M)
    (φ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop) : Prop :=
  φ P.assoc.hom ∧ φ P.leftUnit.hom ∧ φ P.rightUnit.hom ∧ φ P.braid.hom ∧ φ P.twist.hom

/-- The balanced pseudomonoid `P` of a componentwise-signature bordism bicategory `B` is the
*circle*: it realises the balanced presentation, a braided monoidal object with a compatible
twist, by the geometric bordisms of its generators.

* Forgetting the bounding manifolds, `P` is the circle pseudomonoid of the oriented bordism
  bicategory: its object is the circle, its multiplication is the pair of pants, its unit is
  the disc, its associator and its unitors are the classes induced by isotopies of these
  surfaces, and its braiding and twist are the mapping cylinders of the half twist and of the
  Dehn twist (`BordismB.MonoidalCells.IsCirclePseudomonoid`).
* The bounding surface of its object is a disc (`IsDiscBounded`).
* The closed-up surfaces of the pair of pants and of the disc are then spheres, and their
  bounding 3-manifolds are balls (`IsBallBounded`).
* The associator, the two unitors, the braiding and the twist have signature weight zero
  (`StructureCells`, for the property `BordismB.CSig.TwoClass.HasZeroSignature` of the classes
  of the 2-cells).

The weights are no further choice.  The laws of a balanced pseudomonoid force those of the
associator, the braiding and the twist and make those of the two unitors equal, and an
automorphism of the unit brings these to zero.

This is a predicate on `P` only; that every `B` has such a pseudomonoid is part of the
classification theorem.

See more: bdsv-modular-categories-bordism p.16
See more: bdsv-extended-3d-bordism-modular-objects p.6
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: the balanced presentation of p.16, realised as on p.6 (so only circle, pants, cup, α, λ, ρ, β, θ occur); the sources leave the bounding manifolds open: they are a disc, two balls, recognised up to homeomorphism, and 4-manifolds of signature zero. The laws force zero, up to a change of the unit. -/
def ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
    (B : ComponentwiseSignatureBordismBicategory)
    (P : BalancedPseudomonoid B.toSymMonBicat) : Prop :=
  B.cells.IsCirclePseudomonoid P ∧
    IsCirclePseudomonoid.IsDiscBounded (B.obj P.carrier) ∧
    IsCirclePseudomonoid.IsBallBounded (B.hom P.mul) ∧
    IsCirclePseudomonoid.IsBallBounded (B.hom P.one) ∧
    IsCirclePseudomonoid.StructureCells P fun η => (B.hom₂ η).HasZeroSignature

end Bordism
