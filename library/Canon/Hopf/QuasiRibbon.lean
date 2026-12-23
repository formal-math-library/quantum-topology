/-
The Drinfel'd element and the ribbon elements of a weak quasi-triangular quasi-Hopf algebra.
-/
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Drinfel'd element and ribbon elements of quasi-Hopf algebras

In a quasi-triangular Hopf algebra with antipode `S` and universal R-matrix `R = ∑ r¹ ⊗ r²`,
Drinfel'd's element is `∑ S(r²) r¹`. In a quasi-triangular quasi-Hopf algebra the antipode comes
with two elements `α`, `β`, and coassociativity holds up to an associator; writing
`ϕ = ∑ ϕ¹ ⊗ ϕ² ⊗ ϕ³` for the inverse of the associator (in the weak case, where the coproduct
need not preserve the unit: its quasi-inverse), the element becomes
`u = ∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹`. A ribbon element is a central element `v` with
`v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `Δ(v) = R⁻¹ (R⁻¹)' (v ⊗ v)`, where the prime is the flip
of the two factors.

## Main definitions

* `Hopf.quasiDrinfeldElement S α β ϕ R`: the element `u`.
* `Hopf.IsQuasiRibbonElement Δ ε S α β ϕ R R⁻¹ v`: `v` is a ribbon element.

Both are written on the data that enter them. Triple tensors are bracketed to the left,
`(H ⊗ H) ⊗ H`.
-/

open TensorProduct

namespace Hopf

universe u v

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The Drinfel'd element of a weak quasi-triangular quasi-Hopf algebra `H` with antipode
`(S, α, β)`, universal R-matrix `R = ∑ r¹ ⊗ r²` and quasi-inverse `ϕ = ∑ ϕ¹ ⊗ ϕ² ⊗ ϕ³` of the
associator: the element `u = ∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` of `H`.

The formula is taken for an arbitrary linear map `S`, elements `α`, `β` and tensors `ϕ`, `R`:
none of the laws of a quasi-Hopf algebra enters the definition.

See more: alekseev-grosse-schomerus-i p.37
See more: alekseev-grosse-schomerus-i p.38
See more: alekseev-grosse-schomerus-i p.16 -/
def quasiDrinfeldElement (S : H →ₗ[k] H) (α β : H) (ϕ : (H ⊗[k] H) ⊗[k] H) (R : H ⊗[k] H) : H :=
  mulInsertTwo S (mulInsertTwo S α LinearMap.id (TensorProduct.comm k H H R)) LinearMap.id
    (TensorProduct.comm k H H
      ((mulInsertTwo LinearMap.id β S).lTensor H (TensorProduct.assoc k H H H ϕ)))

/-- A ribbon element of a weak quasi-triangular quasi-Hopf algebra `H` with coproduct `Δ`,
counit `ε`, antipode `(S, α, β)`, quasi-inverse `ϕ` of the associator and universal R-matrix `R`
with quasi-inverse `R⁻¹`: an element `v` in the centre of `H` with `v² = u S(u)`, `S(v) = v`,
`ε(v) = 1` and `Δ(v) = R⁻¹ (R⁻¹)' (v ⊗ v)`, where `u` is the Drinfel'd element and `(R⁻¹)'` is
the flip of `R⁻¹`; the product `R⁻¹ (R⁻¹)'` stands for `(R' R)⁻¹`.

The conditions are taken for arbitrary linear maps `Δ`, `ε`, `S`, elements `α`, `β` and
tensors `ϕ`, `R`, `R⁻¹`: none of the laws of a quasi-Hopf algebra enters the definition.

See more: alekseev-grosse-schomerus-i p.38 -/
structure IsQuasiRibbonElement (Δ : H →ₗ[k] H ⊗[k] H) (ε : H →ₗ[k] k) (S : H →ₗ[k] H)
    (α β : H) (ϕ : (H ⊗[k] H) ⊗[k] H) (R RInv : H ⊗[k] H) (v : H) : Prop where
  /-- `v` lies in the centre of `H`. -/
  central : ∀ x : H, v * x = x * v
  /-- `v² = u S(u)`. -/
  sq : v * v = quasiDrinfeldElement S α β ϕ R * S (quasiDrinfeldElement S α β ϕ R)
  /-- `S(v) = v`. -/
  antipode_eq : S v = v
  /-- `ε(v) = 1`. -/
  counit_eq : ε v = 1
  /-- `Δ(v) = R⁻¹ (R⁻¹)' (v ⊗ v)`. -/
  comul_eq : Δ v = RInv * TensorProduct.comm k H H RInv * v ⊗ₜ[k] v

end Hopf
