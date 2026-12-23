import Canon.DerivedGeometry.Descent
import Canon.DerivedGeometry.Etale
import Canon.InfinityCat.AugmentedCechNerve
import Canon.InfinityCat.PowerFunctor
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Derived stacks

A prestack is a derived stack if it takes finite products of animated algebras to products of
spaces and satisfies descent along étale faithfully flat maps. Both conditions say that the
points over a cone in animated algebras are the points over its base.

## Main definitions

* `DerivedGeometry.IsProductDiagram`: a finite product cone.
* `DerivedGeometry.PreservesFiniteProductsOfPoints`, `DerivedGeometry.HasEtaleDescent`: the two
  conditions.
* `DerivedGeometry.IsDerivedStack`: derived stacks.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

/-- The discrete category on `n` objects with a terminal object added. -/
abbrev ProductShape (n : ℕ) : Type (u + 1) :=
  WithTerminal (Discrete (ULift.{u + 1} (Fin n)))

/-- The cofan of the `n` objects of `ProductShape n` under the added terminal object. -/
noncomputable def productShapeCofan (n : ℕ) :
    Cofan fun i : ULift.{u + 1} (Fin n) ↦
      (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n) :=
  Cofan.mk WithTerminal.star fun _ ↦ WithTerminal.starTerminal.from _

/-- A diagram on `n` objects with an initial object added exhibits the value at the added object
as the product of the others: its cone, read in the opposite, is a colimit cocone.

See more: standard textbooks
Convention: a product in `B` is a coproduct in `B.op`; for `n = 0` it is a terminal object. -/
def IsProductDiagram {B : SSet.{u + 1}} {n : ℕ}
    (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B) : Prop :=
  InfinityCat.IsColimitCocone
    (nerveCocone (productShapeCofan.{u} n) ≫ nerveReverse _ ≫ opFunctor.map F)
    (opObjEquiv.symm (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n)))))

variable {k : Type u} [CommRing k]

/-- The points of `Y` over a finite product of animated algebras are the families of points over
the factors.

See more: standard textbooks -/
def PreservesFiniteProductsOfPoints (Y : Over (animatedAlgebras k)) : Prop :=
  ∀ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k), IsProductDiagram F →
    IsLocalAlong
      (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
        Over.mk (nerveMap (WithTerminal.incl
          (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F) ⟶ Over.mk F) Y

/-- The inclusion of the simplex category in the augmented one, as a map of index simplicial
sets. -/
noncomputable abbrev cosimplicialInclusion :
    nerve (AsSmall.{u + 1} SimplexCategory) ⟶ nerve (AsSmall.{u + 1} AugmentedSimplexCategory) :=
  nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)

/-- The covering condition of étale descent for the simplicial set `Y` over animated algebras:
for every étale faithfully flat map of animated algebras and every augmented Čech conerve of it,
the points of `Y` over the augmentation are the limit of the points over the conerve. The
conditions on finite products are `PreservesFiniteProductsOfPoints`. -/
def HasEtaleDescent (Y : Over (animatedAlgebras k)) : Prop :=
  ∀ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
    animatedAlgebras.IsEtale f.edge → animatedAlgebras.IsFaithfullyFlat f.edge →
    ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k,
      IsAugmentedCechConerve f X →
        IsLocalAlong (Over.homMk cosimplicialInclusion rfl :
          Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X) Y

/-- A *derived stack* is a prestack that takes finite products of animated algebras to products
of spaces and satisfies descent along étale faithfully flat maps.

See more: gaitsgory-rozenblyum-vol1 p.149
Convention: a prestack is given by the left fibration of its points; the points over a diagram are the maps over animated algebras from it to `Y`, which for left fibrations form the limit of the spaces of points along it; finite products include the empty one, so the points over the zero algebra form a contractible space. -/
def IsDerivedStack : ObjectProperty (Over (animatedAlgebras k)) := fun Y =>
  leftFibrations Y.hom ∧ PreservesFiniteProductsOfPoints Y ∧ HasEtaleDescent Y

end DerivedGeometry
