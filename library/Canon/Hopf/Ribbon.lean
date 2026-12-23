/-
Ribbon Hopf algebras: ribbon elements, the balancing element and factorizability.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Ribbon elements

For a Hopf algebra `A` over a commutative ring `k` with a universal R-matrix `R`, a ribbon
element is an invertible central element `v` with `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and
`Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`, where `u` is the Drinfeld element of `R`. The triple
`(A, R, v)` is then a ribbon Hopf algebra.

## Main definitions

* `Hopf.IsRibbonElement k R v`: `R` is a universal R-matrix and `v` is a ribbon element
  for it.
* `Hopf.balancingElement k R v`: the element `g = u v⁻¹`.
* `Hopf.IsFactorizable k R`: `R` is a universal R-matrix and the Drinfeld–Reshetikhin map
  `f ↦ (id ⊗ f)(R₂₁ R)` from the dual of `A` to `A` is bijective.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- A ribbon element for a Hopf algebra `A` with universal R-matrix `R`: an invertible
central element `v` of `A` such that `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and
`Δ(v) (R₂₁ R) = v ⊗ v` (that is, `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`), where `u` is the Drinfeld
element of `R` and `R₂₁` is the flip of `R`. The triple `(A, R, v)` is a ribbon Hopf
algebra.

Convention: the conditions are Habiro–Le's, with `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` multiplied out; the shorter lists of other sources (without invertibility, or without `v² = u S(u)` and `ε(v) = 1`) give the same notion, as the omitted conditions follow from the others.

See more: habiro-le-unified-simple-lie p.15
See more: habiro-bottom-tangles p.42
See more: egno-tensor-categories p.238 -/
structure IsRibbonElement (R : A ⊗[k] A) (v : A) : Prop extends IsUniversalRMatrix k R where
  /-- `v` is invertible. -/
  isUnit_ribbon : IsUnit v
  /-- `v` is central. -/
  central : ∀ x : A, v * x = x * v
  /-- `v² = u S(u)`. -/
  sq : v * v = drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R)
  /-- `S(v) = v`. -/
  antipode_eq : HopfAlgebra.antipode k v = v
  /-- `ε(v) = 1`. -/
  counit_eq : Coalgebra.counit (R := k) v = 1
  /-- `Δ(v) (R₂₁ R) = v ⊗ v`. -/
  comul_mul : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v

/-- The balancing (balanced, pivotal) element `g = u v⁻¹` attached to a two-tensor `R` with
Drinfeld element `u` and to an element `v`. When `v` is a ribbon element for the universal
R-matrix `R`, it is group-like and `g x g⁻¹ = S²(x)`.

Convention: `v⁻¹` is `Ring.inverse v`, which is `0` when `v` is not invertible; a ribbon element is invertible.

See more: habiro-le-unified-simple-lie p.15
See more: habiro-bottom-tangles p.42 -/
noncomputable def balancingElement (R : A ⊗[k] A) (v : A) : A :=
  drinfeldElement k R * Ring.inverse v

/-- The Hopf algebra `A` with the universal R-matrix `R` is factorizable: `R` is a universal
R-matrix and the Drinfeld–Reshetikhin map `f ↦ (id ⊗ f)(R₂₁ R)`, from the linear dual of `A`
to `A`, is bijective. In the sources `A` is finite-dimensional over a field.

Convention: the linear form is applied to the second leg of `R₂₁ R`, as in Etingof–Gelaki–Nikshych–Ostrik; in finite dimension contracting the first leg gives the same notion, both saying that `R₂₁ R` is a non-degenerate tensor.

See more: egno-tensor-categories p.216 -/
structure IsFactorizable (R : A ⊗[k] A) : Prop extends IsUniversalRMatrix k R where
  /-- The Drinfeld–Reshetikhin map `f ↦ (id ⊗ f)(R₂₁ R)` is bijective. -/
  bijective : Function.Bijective fun f : Module.Dual k A =>
    TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))

end Hopf
