import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

namespace AlgebraicGeometry.GroupScheme.WideningProbe

open CategoryTheory
open scoped MonObj

/-- Over the base `Spec ℤ`, the multiplicative group `G = Spec ℤ[ℤ]` is its own center, and
`Spec ℤ` lies over no field: there is no morphism `Spec ℤ ⟶ Spec k` for a field `k`. -/
theorem center_spec_int_laurent :
    center ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ))) = ⊤ ∧
    ∀ (k : Type) [Field k], IsEmpty (Spec (.of ℤ) ⟶ Spec (.of k)) := by
  refine ⟨top_le_iff.mp fun _ _ _ _ _ _ => Commute.all _ _, fun k _ => ⟨fun f => ?_⟩⟩
  let φ : k →+* ℤ := (Spec.preimage f).hom
  have h2 : (2 : k) ≠ 0 := fun h => by
    have := congrArg φ h
    rw [map_ofNat, map_zero] at this
    omega
  have h1 := congrArg φ (mul_inv_cancel₀ h2)
  rw [map_mul, map_ofNat, map_one] at h1
  omega

end AlgebraicGeometry.GroupScheme.WideningProbe
