import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.FurtherTheorems.QuasitriangularStructure

/-!
# The product of the Drinfeld double is determined by its R-matrix: statement

Let `H` be a finite-dimensional Hopf algebra over a field.  On the coalgebra `H*cop ⊗ H` there is
one product only that extends the products of the two factors and for which the canonical tensor
`R` is a universal R-matrix, the product of the Drinfeld double.

* `FurtherTheorems.DoubleProduct.map_mul_iff`: this theorem.
-/

open TensorProduct

universe u v w

namespace FurtherTheorems.DoubleProduct

open Hopf

/-- **The product of the Drinfeld double is unique.**  Let `H` be a finite-dimensional Hopf algebra
over a field `k`.  As a coalgebra, `D(H)` is the tensor product of `H*cop` and `H`.  Let
`R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` for a basis `eᵢ` of `H` with dual basis `eⁱ`.  An associative product on
this coalgebra is given as an algebra `A` that is also a coalgebra, where the two need not fit
together, with an isomorphism of coalgebras `e` from `D(H)` to `A`.  (That `A` has a unit is no
restriction, since the first two conditions make `ε ⊗ 1` one.)  It is the product of `D(H)` if and
only if

* with it, `f ↦ f ⊗ 1` and `a ↦ ε ⊗ a` are embeddings of the algebras `H*` and `H`,
* it sends `f ⊗ 1` and `ε ⊗ a` to `f ⊗ a`, and
* it makes `R` a quasitriangular structure for the coproduct.

Convention: an associative product with unit on the coalgebra `H*cop ⊗ H` is given as an algebra `A` that is also a coalgebra, with an isomorphism `e` of coalgebras, and is that of `D(H)` if `e` is multiplicative.
Catalogue: qt-thm-w-part-drinfeld-double-1 -/
theorem map_mul_iff (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (A : Type w) [Ring A] [Algebra k A] [Coalgebra k A]
    (e : DrinfeldDouble k H ≃ₗc[k] A) :
    (∀ x y : DrinfeldDouble k H, e (x * y) = e x * e y) ↔
      (∃ i : Dual k H →ₐ[k] A, Function.Injective i ∧ ∀ f : Dual k H, i f = e (f ⊗ₜ[k] (1 : H))) ∧
      (∃ j : H →ₐ[k] A, Function.Injective j ∧ ∀ a : H, j a = e ((1 : Dual k H) ⊗ₜ[k] a)) ∧
      (∀ (f : Dual k H) (a : H),
        e (f ⊗ₜ[k] (1 : H)) * e ((1 : Dual k H) ⊗ₜ[k] a) = e (f ⊗ₜ[k] a)) ∧
      IsQuasitriangularStructure k
        (TensorProduct.map (e : DrinfeldDouble k H →ₗ[k] A) (e : DrinfeldDouble k H →ₗ[k] A)
          (DrinfeldDouble.rMatrix k H)) :=
  sorry

end FurtherTheorems.DoubleProduct
