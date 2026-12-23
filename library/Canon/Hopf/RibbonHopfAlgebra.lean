/-
Ribbon Hopf algebras as triples `(H, R, v)`.
-/
import Canon.Hopf.Quasitriangular

/-!
# Ribbon Hopf algebras

A ribbon Hopf algebra is a quasitriangular Hopf algebra `(H, R)` with an invertible central
element `v` of `H` such that `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` and `S(v) = v`.

## Main definitions

* `Hopf.IsRibbonHopfAlgebra k R v`: the triple `(H, R, v)` is a ribbon Hopf algebra.

`Sanity.lean` proves that this is the same as `Hopf.IsRibbonElement k R v`, the form of the
notion that also lists the consequences `v² = u S(u)` and `ε(v) = 1`.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The triple `(H, R, v)` is a ribbon Hopf algebra over `k`: `(H, R)` is a quasitriangular
Hopf algebra, that is, `R` is a universal R-matrix for the Hopf algebra `H`, and `v` is an
invertible central element of `H` with `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` and `S(v) = v`. Here `Δ` is
the comultiplication, `S` the antipode, and `R₂₁` is `R` with its two tensor factors
exchanged. The ground ring `k` is any commutative ring; in the source it is a field.

Convention: `(R₂₁ R)⁻¹` is written `Ring.inverse (R₂₁ R)`; this is the inverse, because `R₂₁ R` is invertible in `H ⊗ H` when `R` is a universal R-matrix.

See more: egno-tensor-categories p.238
See more: egno-tensor-categories p.238 -/
structure IsRibbonHopfAlgebra (R : H ⊗[k] H) (v : H) : Prop extends IsUniversalRMatrix k R where
  /-- `v` is invertible. -/
  isUnit_ribbon : IsUnit v
  /-- `v` is central. -/
  central : ∀ x : H, v * x = x * v
  /-- `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`. -/
  comul_eq : Coalgebra.comul (R := k) v =
    (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R)
  /-- `S(v) = v`. -/
  antipode_eq : HopfAlgebra.antipode k v = v

end Hopf
