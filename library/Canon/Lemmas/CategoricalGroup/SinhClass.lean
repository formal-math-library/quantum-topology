/-
The Sinh class does not depend on the choices made in its definition.
-/
import Canon.Lemmas.CategoricalGroup.ObstructionClass

/-!
# The Sinh class from any system of representatives

The Sinh class of a categorical group is defined with chosen representatives of the isomorphism
classes and chosen isomorphisms between their products. Two cochains of discrepancies differ by a
coboundary, so that all choices give the same class.

* `CategoryTheory.IsCategoricalGroup.sinhClass_eq`: the theorem.
-/

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory groupCohomology

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

attribute [local instance] commGroupAutUnit groupSkeleton

/-- The Sinh class is the class of the discrepancies of any system of representatives `x g` with
any isomorphisms `φ g h : x g ⊗ x h ≅ x (g * h)`. -/
theorem sinhClass_eq {x : Skeleton C → C} (hx : ∀ g, toSkeleton (x g) = g)
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) :
    sinhClass C = groupCohomology.π (unitAutModule C) 3
      (cocyclesMk (discrepancyCochain φ) (d_discrepancyCochain hx φ)) :=
  (π_cocyclesMk_eq _ _).2 (familyCochain_sub (MonoidHom.id (Skeleton C)) φ skeletonTensorIso hx
    fun g => Quotient.out_eq g)

end CategoryTheory.IsCategoricalGroup
