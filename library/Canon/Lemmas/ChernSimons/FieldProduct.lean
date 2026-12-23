/-
The product fields of a group of units.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Gauge.ProductUnitsBundle

/-!
# Product fields

For a group of units the product connection gives a field on every closed oriented surface and on
every compact oriented three-manifold with a given boundary surface, in particular on the cylinder
over a surface, whose boundary field is on two copies of the surface with opposite orientations.

## Main results

* `ChernSimons.UnitsProduct.surfaceField`, `ChernSimons.UnitsProduct.threeField`
* `ChernSimons.UnitsProduct.surfaceHom`
* `ChernSimons.UnitsProduct.cylinderField`
* `ChernSimons.UnitsProduct.surfaceField_connection_ne_zero`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UnitsProduct

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The product field of the units on a closed surface. -/
@[reducible] def surfaceField (M : BordismB.ClosedOrientedManifold 2) :
    SurfaceField 𝓘(ℝ, R) Rˣ where
  surface := M
  EQ := EuclideanSpace ℝ (Fin 2) × R
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) R
  IQ := (𝓡 2).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits M.carrier R
  isSmooth := PrincipalBundle.isSmooth_productUnits M.carrier R (𝓡 2)
  connection := PrincipalBundle.productUnitsForm M.carrier R (𝓡 2)
  isConnection := PrincipalBundle.isConnection_productUnitsForm (𝓡 2)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- The product field of the units on a three-manifold with the boundary surface `M`. -/
@[reducible] def threeField (o : Manifold.Orientation (𝓡∂ 3) X)
    (M : BordismB.ClosedOrientedManifold 2) (j : M.carrier → X)
    (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : M.orientation.IsBoundary j o) :
    ThreeManifoldField 𝓘(ℝ, R) Rˣ where
  carrier := X
  orientation := o
  EP := EuclideanSpace ℝ (Fin 3) × R
  HP := ModelProd (EuclideanHalfSpace 3) R
  IP := (𝓡∂ 3).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits X R
  isSmooth := PrincipalBundle.isSmooth_productUnits X R (𝓡∂ 3)
  connection := PrincipalBundle.productUnitsForm X R (𝓡∂ 3)
  isConnection := PrincipalBundle.isConnection_productUnitsForm (𝓡∂ 3)
  boundary := surfaceField R M
  incl := j
  contMDiff_incl := hj
  isBoundary := hbd
  restriction := Prod.map j id
  mem_connectionMaps := PrincipalBundle.prodMap_pullback_productUnitsForm (𝓡 2) (𝓡∂ 3) hj
  proj_restriction _ := rfl

/-- A smooth injective orientation-preserving map of surfaces gives a map of product fields. -/
@[reducible] def surfaceHom {M N : BordismB.ClosedOrientedManifold 2}
    {f : M.carrier → N.carrier} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hi : Function.Injective f)
    (ho : M.orientation.Preserves N.orientation f) :
    SurfaceField.Hom (surfaceField R M) (surfaceField R N) where
  base := f
  contMDiff_base := hf
  injective_base := hi
  preserves := ho
  map := Prod.map f id
  mem_connectionMaps := PrincipalBundle.prodMap_pullback_productUnitsForm (𝓡 2) (𝓡 2) hf
  proj_map _ := rfl

/-- The product field on the cylinder `[0, 1] × M`, whose boundary field is on `M ⊔ -M`. -/
@[reducible] def cylinderField (M : BordismB.ClosedOrientedManifold 2) :
    ThreeManifoldField 𝓘(ℝ, R) Rˣ :=
  threeField R (BordismB.cylinder M).bendIn.orientation (M.sum M.reverse)
    (BordismB.cylinder M).bendIn.outEnd (BordismB.cylinder M).bendIn.contMDiff_outEnd
    (BordismB.cylinder M).bendIn.isBoundary_outEnd_of_empty

/-- The connection of a product field on a non-empty surface is not zero. -/
theorem surfaceField_connection_ne_zero [Nontrivial R] (M : BordismB.ClosedOrientedManifold 2)
    [Nonempty M.carrier] : (surfaceField R M).connection ≠ 0 := fun h =>
  PrincipalBundle.productUnitsForm_ne_zero (R := R) (𝓡 2) ((Classical.arbitrary M.carrier), 1)
    (congrFun h _)

end ChernSimons.UnitsProduct
