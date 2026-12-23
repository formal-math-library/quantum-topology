/-
Symmetric monoidal modifications, bundled and unbundled.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Transformation
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification

/-!
# Symmetric monoidal modifications as unbundled modifications

The symmetric monoidal modifications between two bundled transformations are, with the same
components, those between the transformations read unbundled.

## Main definitions

* `Canon.Bridge.Hom.modEquiv`: the bijection of modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge.Hom

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMonData

variable {H₁ H₂ : Bicategory.SymmetricMonoidalHomomorphism M N}
  {θ θ' : Bicategory.SymmetricMonoidalTransformation H₁ H₂}

/-- The bundled modifications between two transformations are the modifications between the
transformations read unbundled. -/
def modEquiv : θ.Modification θ' ≃ Canon.SymmetricMonoidalModification (trans θ) (trans θ') where
  toFun m :=
    { toModification := m.toModification
      tensorCell_compatible := fun a b => (m.tensor_comm a b).symm
      unitCell_compatible := m.unit_comm.symm }
  invFun m :=
    { toModification := m.toModification
      tensor_comm := fun a b => (m.tensorCell_compatible a b).symm
      unit_comm := m.unitCell_compatible.symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reading unbundled keeps the components of a modification. -/
@[simp]
theorem modEquiv_app (m : θ.Modification θ') (a : M.carrier) : (modEquiv m).app a = m.app a :=
  rfl

end Canon.Bridge.Hom
