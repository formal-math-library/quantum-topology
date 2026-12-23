import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial

/-!
# An affine is smooth over itself

* `DerivedGeometry.Prestack.Spec.dgIdentityPoint_mem_smoothPoints`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (R : (DGAlgebra k) _⦋0⦌)

/-- An affine is smooth over itself. -/
theorem Spec.dgIdentityPoint_mem_smoothPoints :
    Spec.dgIdentityPoint R ∈ (smoothPoints (Spec ((toAnimated k).app _ R))).obj (op ⦋0⦌) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Spec ((toAnimated k).app _ R)).points :=
    inferInstanceAs (Quasicategory (altSlice (SSet.const _ : Δ[0] ⟶ animatedAlgebras k)))
  exact mem_smoothPoints_of_isSmoothPoint (isSmoothPoint_of_isHomInitial _
    (HomInitial.isStronglyInitial_identity ((toAnimated k).app _ R)).isHomInitial)

end DerivedGeometry.Prestack
