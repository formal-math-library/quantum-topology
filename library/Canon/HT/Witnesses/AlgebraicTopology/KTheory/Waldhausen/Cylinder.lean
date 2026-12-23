import Canon.AlgebraicTopology.KTheory.Waldhausen.Cylinder
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Real.Lemmas

open CategoryTheory HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.Cylinder

/-- The cylinder endofunctor `X ↦ X × [0, 1]` of `TopCat`. -/
def intervalProd : TopCat.{0} ⥤ TopCat.{0} where
  obj X := TopCat.of (X × unitInterval)
  map f := TopCat.ofHom (f.hom.prodMap (ContinuousMap.id unitInterval))

/-- The classical cylinder of topological spaces: `IX = X × [0, 1]`, with the inclusions
`x ↦ (x, 0)`, `x ↦ (x, 1)` and the collapse the projection to `X`. -/
def topCylinder : CylinderData TopCat.{0} where
  I := intervalProd
  i₁ := { app X := TopCat.ofHom ⟨fun x => (x, 0), by fun_prop⟩ }
  i₂ := { app X := TopCat.ofHom ⟨fun x => (x, 1), by fun_prop⟩ }
  p := { app X := TopCat.ofHom (ContinuousMap.fst) }
  i₁_p _ := rfl
  i₂_p _ := rfl

/-- The functor `X ↦ X × ℝ` of `TopCat`. -/
def prodReal : TopCat.{0} ⥤ TopCat.{0} where
  obj X := TopCat.of (X × ℝ)
  map f := TopCat.ofHom (f.hom.prodMap (ContinuousMap.id ℝ))

/-- The shuffle homeomorphism `(X × [0, 1]) × ℝ ≃ₜ (X × ℝ) × [0, 1]`. -/
def shuffle (X : TopCat.{0}) : (X × unitInterval) × ℝ ≃ₜ (X × ℝ) ×
    unitInterval where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The functor `X ↦ X × ℝ` preserves the classical cylinder: `(X × [0, 1]) × ℝ` is naturally
homeomorphic to `(X × ℝ) × [0, 1]`, compatibly with the ends and the collapse. -/
def prodReal_preservesCylinders : topCylinder.PreservesCylinders topCylinder prodReal where
  α := NatIso.ofComponents (fun X => TopCat.isoOfHomeo (shuffle X)) (fun _ => rfl)
  i₁_α _ := rfl
  i₂_α _ := rfl
  α_p _ := rfl

end HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.Cylinder

