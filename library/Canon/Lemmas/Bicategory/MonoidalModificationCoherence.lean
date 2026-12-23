/-
The associator and unitor modifications of composites of monoidal transformation data.
-/
import Canon.Lemmas.Bicategory.SymBicatGeneral

/-!
# Associator and unitor modifications

For monoidal transformation data `θ`, `θ'`, `θ''` between monoidal homomorphism data, the
associators and unitors of the target bicategory are the components of monoidal modifications
between the composites `compMTD` and the identities `idMTD`, in both directions.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace SymBicatGeneral

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ H₄ : MonoidalHomomorphismData U U'}

/-- The associator `(θ ≫ θ') ≫ θ'' → θ ≫ (θ' ≫ θ'')` as a monoidal modification. -/
def assocMod (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (θ'' : MonoidalTransformationData H₃ H₄) :
    MonoidalModification (compMTD (compMTD θ θ') θ'') (compMTD θ (compMTD θ' θ'')) where
  app A := (α_ (θ.app A) (θ'.app A) (θ''.app A)).hom
  naturality f := (assocIso θ θ' θ'').hom.as.naturality f
  tensor_comm := law_associator_tensor_comm θ θ' θ''
  unit_comm := law_associator_unit_comm θ θ' θ''

/-- The inverse associator `θ ≫ (θ' ≫ θ'') → (θ ≫ θ') ≫ θ''` as a monoidal modification. -/
def assocInvMod (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (θ'' : MonoidalTransformationData H₃ H₄) :
    MonoidalModification (compMTD θ (compMTD θ' θ'')) (compMTD (compMTD θ θ') θ'') where
  app A := (α_ (θ.app A) (θ'.app A) (θ''.app A)).inv
  naturality f := (assocIso θ θ' θ'').inv.as.naturality f
  tensor_comm := law_inv_tensor_comm _ (law_associator_tensor_comm θ θ' θ'')
  unit_comm := law_inv_unit_comm _ (law_associator_unit_comm θ θ' θ'')

/-- The left unitor `𝟙 ≫ θ → θ` as a monoidal modification. -/
def leftUnitorMod (θ : MonoidalTransformationData H₁ H₂) :
    MonoidalModification (compMTD (idMTD H₁) θ) θ where
  app A := (λ_ (θ.app A)).hom
  naturality f := (leftUnitorIso θ).hom.as.naturality f
  tensor_comm := law_leftUnitor_tensor_comm θ
  unit_comm := law_leftUnitor_unit_comm θ

/-- The inverse left unitor `θ → 𝟙 ≫ θ` as a monoidal modification. -/
def leftUnitorInvMod (θ : MonoidalTransformationData H₁ H₂) :
    MonoidalModification θ (compMTD (idMTD H₁) θ) where
  app A := (λ_ (θ.app A)).inv
  naturality f := (leftUnitorIso θ).inv.as.naturality f
  tensor_comm := law_inv_tensor_comm _ (law_leftUnitor_tensor_comm θ)
  unit_comm := law_inv_unit_comm _ (law_leftUnitor_unit_comm θ)

/-- The right unitor `θ ≫ 𝟙 → θ` as a monoidal modification. -/
def rightUnitorMod (θ : MonoidalTransformationData H₁ H₂) :
    MonoidalModification (compMTD θ (idMTD H₂)) θ where
  app A := (ρ_ (θ.app A)).hom
  naturality f := (rightUnitorIso θ).hom.as.naturality f
  tensor_comm := law_rightUnitor_tensor_comm θ
  unit_comm := law_rightUnitor_unit_comm θ

/-- The inverse right unitor `θ → θ ≫ 𝟙` as a monoidal modification. -/
def rightUnitorInvMod (θ : MonoidalTransformationData H₁ H₂) :
    MonoidalModification θ (compMTD θ (idMTD H₂)) where
  app A := (ρ_ (θ.app A)).inv
  naturality f := (rightUnitorIso θ).inv.as.naturality f
  tensor_comm := law_inv_tensor_comm _ (law_rightUnitor_tensor_comm θ)
  unit_comm := law_inv_unit_comm _ (law_rightUnitor_unit_comm θ)

end SymBicatGeneral
