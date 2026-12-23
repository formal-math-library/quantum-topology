/-
Quasi-ribbon elements of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Quasitriangular

/-!
# Quasi-ribbon elements

Let `A` be a Hopf algebra with a universal R-matrix `R` and Drinfeld element `u`. A quasi-ribbon
element of `(A, R)` satisfies the equations of a ribbon element, but it need not lie in the centre
of `A`. Kauffman and Radford find the ribbon elements of a Drinfeld double among its quasi-ribbon
elements.

## Main definitions

* `FurtherTheorems.IsQuasiRibbon k R v`: the element `v` is a quasi-ribbon element of `(A, R)`.

The name `Hopf.IsQuasiRibbonElement` belongs to another notion, the ribbon elements of a
quasi-Hopf algebra, which are central.
-/

open TensorProduct Hopf

namespace FurtherTheorems

/-- A **quasi-ribbon element** of a Hopf algebra `A` with universal R-matrix `R`: an invertible
element `v` of `A` with `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `R₂₁ R Δ(v) = v ⊗ v`, that is,
`Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`, where `u` is the Drinfeld element of `R` and `R₂₁` is the flip of `R`.
These are the conditions on a ribbon element other than that it is central.

See more: szl-ribbon-elements-drinfeld p.7
See more: szl-ribbon-elements-drinfeld p.4 -/
structure IsQuasiRibbon (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (R : A ⊗[k] A) (v : A) : Prop extends IsUniversalRMatrix k R where
  /-- `v` is invertible. -/
  isUnit_quasiRibbon : IsUnit v
  /-- `v² = u S(u)`. -/
  sq : v * v = drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R)
  /-- `S(v) = v`. -/
  antipode_eq : HopfAlgebra.antipode k v = v
  /-- `ε(v) = 1`. -/
  counit_eq : Coalgebra.counit (R := k) v = 1
  /-- `R₂₁ R Δ(v) = v ⊗ v`. -/
  mul_comul_eq : TensorProduct.comm k A A R * R * Coalgebra.comul (R := k) v = v ⊗ₜ[k] v

end FurtherTheorems
