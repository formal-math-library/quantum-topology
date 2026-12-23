/-
Symmetric monoidal modifications between symmetric monoidal transformations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic

/-!
# Symmetric monoidal modifications

`SymmetricMonoidalTransformation.Modification θ θ'` is the type of symmetric monoidal
modifications between two symmetric monoidal transformations `θ, θ' : H₁ → H₂` of symmetric
monoidal homomorphisms: the 2-morphisms of the bicategory `SymBicat(M, M′)`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}

/-- A *symmetric monoidal modification* `m : θ → θ'` between symmetric monoidal
transformations `θ, θ' : H₁ → H₂`: a modification `(m_a : θ_a ⇒ θ'_a)` of the underlying
transformations, with no further data, which is compatible with the tensor constraints `Π`,
`Π'` of `θ`, `θ'` (for all objects `a`, `b`, the 2-cell `Π'_{a,b}` after `m_a ⊗ m_b` equals
`m_{a ⊗ b}` after `Π_{a,b}`) and with their unit constraints.

See more: schommer-pries-thesis-2d-extended-tqft p.120
Convention: composition is written in diagrammatic order; the unit constraint of a transformation is stored as a 2-cell from `θ_1 ∘ ι₁` to `ι₂`, so the unit equation reads: the unit constraint of `θ'` after `m_1` equals the unit constraint of `θ`. -/
structure SymmetricMonoidalTransformation.Modification
    (θ θ' : SymmetricMonoidalTransformation H₁ H₂) extends
    Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans where
  tensor_comm (a b : M.carrier) :
    M'.monoidal.tensor.map₂ (app a ×ₘ app b) ▷ H₂.χ.hom.app (a, b) ≫ (θ'.tensorMod a b).hom =
      (θ.tensorMod a b).hom ≫ H₁.χ.hom.app (a, b) ◁ app (M.monoidal.tensorObj a b)
  unit_comm : H₁.ι.hom ◁ app M.monoidal.tensorUnit.unit ≫ θ'.unitMod.hom = θ.unitMod.hom

end CategoryTheory.Bicategory
