/-
The bicategory of symmetric monoidal homomorphisms between two symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.MonoidalModificationCoherence

/-!
# The bicategory `SymBicat(M, M′)`

For symmetric monoidal bicategories `M`, `M′` the symmetric monoidal homomorphisms `M → M′`,
the symmetric monoidal transformations between them and the symmetric monoidal modifications
between those form a bicategory.

## Main definitions

* `SymmetricMonoidalTransformation.id`, `SymmetricMonoidalTransformation.vcomp`: the identity
  and the composite as symmetric monoidal transformations. That their pasted data satisfy the
  axioms (MBTA1)–(MBTA3) again is proved for arbitrary `M`, `M′`.
* `SymMonBicat.homBicategory`: the bicategory `SymBicat(M, M′)`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

namespace SymmetricMonoidalTransformation

variable {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}

/-- The identity symmetric monoidal transformation of `H`: its components are the identity
1-cells `𝟙 (H a)`, its naturality 2-cells are built from the unitors, and its tensor and unit
constraints are the canonical ones. -/
def id (H : SymmetricMonoidalHomomorphism M M') : SymmetricMonoidalTransformation H H where
  toStrongTrans := Pseudofunctor.StrongTrans.id H.toPseudofunctor
  tensorMod A B :=
    whiskerRightIso (M'.monoidal.tensorIdIso (H.obj A) (H.obj B)) (H.χ.hom.app (A, B)) ≪≫
      λ_ _ ≪≫ (ρ_ _).symm
  tensorMod_naturality :=
    SymBicatGeneral.law_id_tensorMod_naturality H.toMonoidalHomomorphismData
  unitMod := ρ_ H.ι.hom
  mbta1 := SymBicatGeneral.idMTD_mbta1 H.toMonoidalHomomorphismData
  mbta2 := SymBicatGeneral.idMTD_mbta2 H.toMonoidalHomomorphismData
  mbta3 := SymBicatGeneral.idMTD_mbta3 H.toMonoidalHomomorphismData
  bta1 := SymBicatGeneral.law_id_bta1 (Sm := M.symmetric) (Sm' := M'.symmetric)
    H.toSyllepticMonoidalHomomorphismData

/-- The tensor constraint of a composite of transformations: split the tensor product of the
composites by the tensorator, then apply the two tensor constraints in turn. -/
def vcompTensorMod (θ : SymmetricMonoidalTransformation H₁ H₂)
    (θ' : SymmetricMonoidalTransformation H₂ H₃) (A B : M.carrier) :
    M'.monoidal.tensorHom (θ.app A ≫ θ'.app A) (θ.app B ≫ θ'.app B) ≫ H₃.χ.hom.app (A, B) ≅
      H₁.χ.hom.app (A, B) ≫ θ.app (M.monoidal.tensorObj A B) ≫
        θ'.app (M.monoidal.tensorObj A B) :=
  whiskerRightIso (tensorator M'.monoidal.tensor _ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (θ'.tensorMod A B) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (θ.tensorMod A B) _ ≪≫ α_ _ _ _

/-- The composite of two symmetric monoidal transformations `θ : H₁ → H₂` and `θ' : H₂ → H₃`:
the composite of the underlying transformations, whose components are `θ_a ≫ θ'_a`, with the
tensor constraint pasted from the tensorator of `M′` and the tensor constraints of `θ'` and
`θ`, and with the unit constraint pasted from the unit constraints of `θ` and `θ'`.

See more: schommer-pries-thesis-2d-extended-tqft p.122
Convention: composition is written in diagrammatic order, `θ` first. -/
def vcomp (θ : SymmetricMonoidalTransformation H₁ H₂)
    (θ' : SymmetricMonoidalTransformation H₂ H₃) : SymmetricMonoidalTransformation H₁ H₃ where
  toStrongTrans := Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans θ'.toStrongTrans
  tensorMod := vcompTensorMod θ θ'
  tensorMod_naturality :=
    SymBicatGeneral.law_comp_tensorMod_naturality θ.toMonoidalTransformationData
      θ'.toMonoidalTransformationData
  unitMod := (α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod _ ≪≫ θ'.unitMod
  mbta1 := SymBicatGeneral.compMTD_mbta1 θ.toMonoidalTransformationData
    θ'.toMonoidalTransformationData θ.mbta1 θ'.mbta1
  mbta2 := SymBicatGeneral.compMTD_mbta2 θ.toMonoidalTransformationData
    θ'.toMonoidalTransformationData θ.mbta2 θ'.mbta2
  mbta3 := SymBicatGeneral.compMTD_mbta3 θ.toMonoidalTransformationData
    θ'.toMonoidalTransformationData θ.mbta3 θ'.mbta3
  bta1 := SymBicatGeneral.law_comp_bta1 (Sm := M.symmetric)
    (Sm' := M'.symmetric) (H₁ := H₁.toSyllepticMonoidalHomomorphismData)
    (H₂ := H₂.toSyllepticMonoidalHomomorphismData) (H₃ := H₃.toSyllepticMonoidalHomomorphismData)
    θ.toBraidedMonoidalTransformationData θ'.toBraidedMonoidalTransformationData

end SymmetricMonoidalTransformation

namespace SymmetricMonoidalTransformation.Modification

variable {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
  {θ θ' : SymmetricMonoidalTransformation H₁ H₂}

/-- The monoidal modification of the underlying transformation data that a symmetric monoidal
modification is. -/
def toMonoidalModification (μ : θ.Modification θ') :
    MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData :=
  ⟨μ.toModification, μ.tensor_comm, μ.unit_comm⟩

/-- A monoidal modification of the underlying transformation data, as a symmetric monoidal
modification. -/
def ofMonoidalModification
    (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData) :
    θ.Modification θ' :=
  ⟨m.toModification, m.tensor_comm, m.unit_comm⟩

end SymmetricMonoidalTransformation.Modification

namespace SymMonBicat

open SymBicatGeneral

/-- Two symmetric monoidal modifications with the same components are equal. -/
theorem modification_ext {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
    {θ θ' : SymmetricMonoidalTransformation H₁ H₂} {μ μ' : θ.Modification θ'}
    (h : ∀ a, μ.app a = μ'.app a) : μ = μ' := by
  obtain ⟨μ, _, _⟩ := μ
  obtain ⟨μ', _, _⟩ := μ'
  obtain rfl : μ = μ' := Pseudofunctor.StrongTrans.Modification.ext (funext h)
  rfl

/-- The category of symmetric monoidal transformations `H₁ → H₂` and symmetric monoidal
modifications between them, with identities and composites taken componentwise in `M′`. -/
@[instance_reducible]
def homCategory (H₁ H₂ : SymmetricMonoidalHomomorphism M M') :
    Category.{max u₁ w₂} (SymmetricMonoidalTransformation H₁ H₂) where
  Hom θ θ' := θ.Modification θ'
  id θ := ⟨Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans,
    law_idMod_tensor_comm θ.toMonoidalTransformationData,
    law_idMod_unit_comm θ.toMonoidalTransformationData⟩
  comp μ μ' := ⟨μ.toModification.vcomp μ'.toModification,
    law_vcompMod_tensor_comm μ.toMonoidalModification μ'.toMonoidalModification,
    law_vcompMod_unit_comm μ.toMonoidalModification μ'.toMonoidalModification⟩
  id_comp _ := modification_ext fun _ => Category.id_comp _
  comp_id _ := modification_ext fun _ => Category.comp_id _
  assoc _ _ _ := modification_ext fun _ => Category.assoc _ _ _

/-- The bicategory `SymBicat(M, M′)` of two symmetric monoidal bicategories. Its objects are
the symmetric monoidal homomorphisms `M → M′`. A 1-morphism from `H₁` to `H₂` is a symmetric
monoidal transformation; the identities are the identity transformations and the composite is
the composite of transformations, whose constraints are pasted from those of the factors. A
2-morphism from `θ` to `θ'` is a symmetric monoidal modification; identities, vertical
composites and whiskerings of modifications are taken componentwise in `M′`, and the
components of the associator and of the unitors are the associators and unitors of `M′`.

See more: schommer-pries-thesis-2d-extended-tqft p.123
See more: schommer-pries-thesis-2d-extended-tqft p.122
See more: bdsv-modular-categories-bordism p.8
Convention: composition is written in diagrammatic order. -/
instance homBicategory :
    Bicategory.{max u₁ w₂, max u₁ v₁ v₂ w₂} (SymmetricMonoidalHomomorphism M M') where
  Hom H₁ H₂ := SymmetricMonoidalTransformation H₁ H₂
  id H := SymmetricMonoidalTransformation.id H
  comp θ θ' := SymmetricMonoidalTransformation.vcomp θ θ'
  homCategory := homCategory
  whiskerLeft {H₁ H₂ H₃} θ θ' θ'' μ :=
    ⟨(Pseudofunctor.StrongTrans.whiskerLeft (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
        (H := H₃.toPseudofunctor) θ.toStrongTrans (θ := θ'.toStrongTrans) (ι := θ''.toStrongTrans)
        (Pseudofunctor.StrongTrans.Hom.of μ.toModification)).as,
      law_whiskerLeftMod_tensor_comm θ.toMonoidalTransformationData μ.toMonoidalModification,
      law_whiskerLeftMod_unit_comm θ.toMonoidalTransformationData μ.toMonoidalModification⟩
  whiskerRight {H₁ H₂ H₃ θ θ'} μ θ'' :=
    ⟨(Pseudofunctor.StrongTrans.whiskerRight (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
        (H := H₃.toPseudofunctor) (η := θ.toStrongTrans) (θ := θ'.toStrongTrans)
        (Pseudofunctor.StrongTrans.Hom.of μ.toModification) θ''.toStrongTrans).as,
      law_whiskerRightMod_tensor_comm μ.toMonoidalModification θ''.toMonoidalTransformationData,
      law_whiskerRightMod_unit_comm μ.toMonoidalModification θ''.toMonoidalTransformationData⟩
  associator θ θ' θ'' := @Iso.mk _ (homCategory _ _) _ _
    ({ app := fun A => (α_ (θ.app A) (θ'.app A) (θ''.app A)).hom
       naturality := fun f => (assocIso θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData).hom.as.naturality f
       tensor_comm := law_associator_tensor_comm θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData
       unit_comm := law_associator_unit_comm θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData })
    ({ app := fun A => (α_ (θ.app A) (θ'.app A) (θ''.app A)).inv
       naturality := fun f => (assocIso θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData).inv.as.naturality f
       tensor_comm := law_inv_tensor_comm _ (law_associator_tensor_comm θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData)
       unit_comm := law_inv_unit_comm _ (law_associator_unit_comm θ.toMonoidalTransformationData θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData) })
    (modification_ext fun _ => Iso.hom_inv_id _) (modification_ext fun _ => Iso.inv_hom_id _)
  leftUnitor θ := @Iso.mk _ (homCategory _ _) _ _
    ({ app := fun A => (λ_ (θ.app A)).hom
       naturality := fun f => (leftUnitorIso θ.toMonoidalTransformationData).hom.as.naturality f
       tensor_comm := law_leftUnitor_tensor_comm θ.toMonoidalTransformationData
       unit_comm := law_leftUnitor_unit_comm θ.toMonoidalTransformationData })
    ({ app := fun A => (λ_ (θ.app A)).inv
       naturality := fun f => (leftUnitorIso θ.toMonoidalTransformationData).inv.as.naturality f
       tensor_comm := law_inv_tensor_comm _ (law_leftUnitor_tensor_comm θ.toMonoidalTransformationData)
       unit_comm := law_inv_unit_comm _ (law_leftUnitor_unit_comm θ.toMonoidalTransformationData) })
    (modification_ext fun _ => Iso.hom_inv_id _) (modification_ext fun _ => Iso.inv_hom_id _)
  rightUnitor θ := @Iso.mk _ (homCategory _ _) _ _
    ({ app := fun A => (ρ_ (θ.app A)).hom
       naturality := fun f => (rightUnitorIso θ.toMonoidalTransformationData).hom.as.naturality f
       tensor_comm := law_rightUnitor_tensor_comm θ.toMonoidalTransformationData
       unit_comm := law_rightUnitor_unit_comm θ.toMonoidalTransformationData })
    ({ app := fun A => (ρ_ (θ.app A)).inv
       naturality := fun f => (rightUnitorIso θ.toMonoidalTransformationData).inv.as.naturality f
       tensor_comm := law_inv_tensor_comm _ (law_rightUnitor_tensor_comm θ.toMonoidalTransformationData)
       unit_comm := law_inv_unit_comm _ (law_rightUnitor_unit_comm θ.toMonoidalTransformationData) })
    (modification_ext fun _ => Iso.hom_inv_id _) (modification_ext fun _ => Iso.inv_hom_id _)
  whiskerLeft_id := by intros; exact modification_ext fun _ => Bicategory.whiskerLeft_id _ _
  whiskerLeft_comp := by intros; exact modification_ext fun _ => Bicategory.whiskerLeft_comp _ _ _
  id_whiskerLeft := by intros; exact modification_ext fun _ => Bicategory.id_whiskerLeft _
  comp_whiskerLeft := by intros; exact modification_ext fun _ => Bicategory.comp_whiskerLeft _ _ _
  id_whiskerRight := by intros; exact modification_ext fun _ => Bicategory.id_whiskerRight _ _
  comp_whiskerRight := by intros; exact modification_ext fun _ => Bicategory.comp_whiskerRight _ _ _
  whiskerRight_id := by intros; exact modification_ext fun _ => Bicategory.whiskerRight_id _
  whiskerRight_comp := by intros; exact modification_ext fun _ => Bicategory.whiskerRight_comp _ _ _
  whisker_assoc := by intros; exact modification_ext fun _ => Bicategory.whisker_assoc _ _ _
  whisker_exchange := by intros; exact modification_ext fun _ => Bicategory.whisker_exchange _ _
  pentagon := by intros; exact modification_ext fun _ => Bicategory.pentagon _ _ _ _
  triangle := by intros; exact modification_ext fun _ => Bicategory.triangle _ _

end SymMonBicat

end CategoryTheory.Bicategory
