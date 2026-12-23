/-
Drinfeld doubles of a finite-dimensional Hopf algebra, characterised by their embeddings and
their R-matrix.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Cop
import Mathlib.LinearAlgebra.Coevaluation

/-!
# Drinfeld doubles

Let `A` be a finite-dimensional Hopf algebra over a field `k` and let `A°` be its dual with the
coproduct reversed, `Hopf.Cop k (Hopf.Dual k A)`.  A quasitriangular Hopf algebra `(D, R)` with
morphisms `iA : A → D` and `iDual : A° → D` of Hopf algebras is a Drinfeld double of `A` when
`R` is the image of the canonical element of `A ⊗ A°` and `a ⊗ f ↦ iA a * iDual f` is bijective.

## Main definitions

* `HopfAlgebra.IsDrinfeldDouble R iA iDual`: `(D, R)` is a Drinfeld double of `A`.
-/

open scoped TensorProduct

namespace HopfAlgebra

variable {k A D : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring D] [HopfAlgebra k D]

/-- The quasitriangular Hopf algebra `(D, R)` is a **Drinfeld double** `D(A)` of the
finite-dimensional Hopf algebra `A` through the morphisms `iA : A → D` and `iDual : A° → D`, for
the dual `A°` whose product is dual to the coproduct of `A` and whose coproduct is the opposite
of the transpose of the product of `A`:

* `R` is a universal R-matrix of `D`;
* `R = ∑ j, iA (e j) ⊗ iDual (e' j)` is the image of the canonical element of `A ⊗ A°`, for a
  basis `e` of `A` with dual basis `e'`;
* the linear map `A ⊗ A° → D`, `a ⊗ f ↦ iA a * iDual f`, is bijective, so that `iA` and `iDual`
  embed `A` and `A°` as Hopf subalgebras.

See more: standard textbooks
Convention: `A` is finite-dimensional over a field, the ordinary setting; the antipode of `A` is then invertible, and `A°` is `Hopf.Cop k (Hopf.Dual k A)`. -/
structure IsDrinfeldDouble (R : D ⊗[k] D) (iA : A →ₐc[k] D)
    (iDual : Hopf.Cop k (Hopf.Dual k A) →ₐc[k] D) : Prop where
  /-- `(D, R)` is quasitriangular. -/
  isUniversalRMatrix : Hopf.IsUniversalRMatrix k R
  /-- `R` is the image of the canonical element `∑ j, e j ⊗ e' j`. -/
  rMatrix_eq : R = TensorProduct.map (iA : A →ₗ[k] D)
    ((iDual : Hopf.Cop k (Hopf.Dual k A) →ₗ[k] D) ∘ₗ
      (Hopf.Dual.linearEquiv k A).symm.toLinearMap) (coevaluation k A 1)
  /-- `a ⊗ f ↦ iA a * iDual f` is bijective. -/
  bijective : Function.Bijective (LinearMap.mul' k D ∘ₗ TensorProduct.map (iA : A →ₗ[k] D)
    (iDual : Hopf.Cop k (Hopf.Dual k A) →ₗ[k] D))

end HopfAlgebra
