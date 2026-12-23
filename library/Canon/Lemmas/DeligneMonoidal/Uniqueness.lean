/-
The Deligne symmetric monoidal structure on finite semisimple linear categories is unique.
-/
import Canon.Lemmas.Bicategory.SymBicatInverse
import Canon.Lemmas.DeligneMonoidal.Uniqueness.Composite

/-!
# Uniqueness of the Deligne symmetric monoidal structure

Any two Deligne symmetric monoidal structures on the bicategory of finite semisimple linear
categories are equivalent over the identity: the comparison that takes `x ⊠ y` to `x ⊠ y` and `1` to
`1` is an equivalence of symmetric monoidal bicategories, with the comparison back as its inverse.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat.exists_isEquivalence`.
-/

universe w v u

open CategoryTheory Bicategory TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat

namespace Uniqueness

open DeligneBox DeligneSymMonBicat

variable {k : Type w} [Field k] (V V' : DeligneSymMonBicat.{w, v, u} k)

variable (k) in
/-- The transformation with identity components from the identity composed with itself. -/
def idTrans :
    Pseudofunctor.StrongTrans (idComp k) (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)) where
  app C := 𝟙 C
  naturality F := idNat F
  naturality_naturality η := SymBicatId.core_natNat η
  naturality_id C := SymBicatId.core_natId _ _ (Category.comp_id (𝟙 (𝟙 C)))
  naturality_comp F G := SymBicatId.core_natComp _ _ (Category.comp_id (𝟙 (F ≫ G)))

/-- The comparison of the products there and back is the identity. -/
theorem exists_tensorCell (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : V.monoidal.tensorHom (𝟙 C) (𝟙 D) ≫ 𝟙 (V.monoidal.tensorObj C D) ≅
        (compare V V' C D ≫ compare V' V C D) ≫ 𝟙 (V.monoidal.tensorObj C D),
      ∀ x y, IsCanonical (V.box.pure x y) e.hom :=
  exists_canonical V.box

/-- The cell that compares the products there and back with the identity. -/
noncomputable def tensorCell (C D : FinSemisimpleLinCat.{w, v, u} k) :
    V.monoidal.tensorHom (𝟙 C) (𝟙 D) ≫ 𝟙 (V.monoidal.tensorObj C D) ≅
      (compare V V' C D ≫ compare V' V C D) ≫ 𝟙 (V.monoidal.tensorObj C D) :=
  (exists_tensorCell V V' C D).choose

instance canonical_tensorCell {C D : FinSemisimpleLinCat.{w, v, u} k} (x : C) (y : D) :
    IsCanonical (V.box.pure x y) (tensorCell V V' C D).hom :=
  (exists_tensorCell V V' C D).choose_spec x y

/-- The cell that compares the units there and back with the identity. -/
noncomputable def unitCell : (compareUnit V V' ≫ compareUnit V' V) ≫ 𝟙 V.monoidal.tensorUnit.unit ≅
    𝟙 V.monoidal.tensorUnit.unit :=
  ρ_ _ ≪≫ (exists_compareUnitInv V V').choose.symm

instance canonical_unitCell : IsCanonical V.unitObj (unitCell V V').hom :=
  have : IsCanonical V.unitObj (exists_compareUnitInv V V').choose.hom :=
    (exists_compareUnitInv V V').choose_spec
  canonical_trans

section Laws

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

/-- The comparison of the products there and back is natural. -/
theorem tensorCell_pasteNat {A B A' B' : FinSemisimpleLinCat.{w, v, u} k} (F : A ⟶ A')
    (G : B ⟶ B') :
    V.monoidal.tensorHom F G ◁ (tensorCell V V' A' B').hom ≫
        (pasteNat (backNat V V' F G) (idNat (V.monoidal.tensorHom F G))).hom =
      (pasteNat (V.monoidal.tensorNat (idNat F) (idNat G)) (idNat (V.monoidal.tensorHom F G))).hom ≫
        (tensorCell V V' A B).hom ▷ V.monoidal.tensorHom F G := by
  delta backNat Pseudofunctor.mapSquare pasteNat TensorAssociator.tensorNat idNat Pseudofunctor.id
    PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id PrelaxFunctor.map₂Iso Functor.mapIso
    PrelaxFunctor.mapFunctor
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  refine cell_ext (generates_pure V.box) ?_ ?_ <;> infer_instance

/-- The comparison of the products there and back with the identity is a modification. -/
theorem tensorCell_natural : TensorModNatural (S := V.monoidal.toTensorAssociator)
    (S' := V.monoidal.toTensorAssociator) (χ₁ := backHom V V')
    (χ₂ := SymBicatId.chiHom V.monoidal.toTensorAssociator) (idTrans k) (tensorCell V V') :=
  fun F G => tensorCell_pasteNat V V' F G

/-- The axiom (MBTA1) of the comparison of the composite with the identity. -/
theorem back_mbta1 : MBTA1 (S := V.monoidal.toTensorAssociator)
    (S' := V.monoidal.toTensorAssociator) (χ₁ := backHom V V')
    (χ₂ := SymBicatId.chiHom V.monoidal.toTensorAssociator) (idTrans k) (tensorCell V V')
    (backAssoc V V') SymBicatId.omega :=
  fun A B C => by
    delta mbta1a mbta1b splitTensorMod TensorAssociator.tensorIso3 SymBicatId.omega backHom backNat
      SymBicatId.chiHom SymBicatId.lhs SymBicatId.rhs idTrans idComp Pseudofunctor.mapSquare
      pasteNat TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id
      PrelaxFunctorStruct.id Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure₃ V.box) (fun p => ?_) fun p => ?_
    all_goals
      repeat' with_reducible refine Canonical.trans ?_ ?_
      all_goals infer_instance

/-- The axiom (MBTA2) of the comparison of the composite with the identity. -/
theorem back_mbta2 : MBTA2 (S := V.monoidal.toTensorAssociator)
    (S' := V.monoidal.toTensorAssociator) (U := V.monoidal.tensorUnit)
    (U' := V.monoidal.tensorUnit) (χ₁ := backHom V V')
    (χ₂ := SymBicatId.chiHom V.monoidal.toTensorAssociator)
    (ι₁ := compareUnit V V' ≫ compareUnit V' V) (ι₂ := 𝟙 V.monoidal.tensorUnit.unit) (idTrans k)
    (tensorCell V V') (unitCell V V') (backLeft V V') SymBicatId.gamma :=
  fun A => by
    delta mbta2a mbta2b splitTensorMod SymBicatId.gamma backHom backNat SymBicatId.chiHom
      SymBicatId.lhs SymBicatId.rhs idTrans idComp Pseudofunctor.mapSquare pasteNat
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V.box (generates_unitObj V) generatesSummands_id) ?_ ?_ <;>
      infer_instance

/-- The axiom (MBTA3) of the comparison of the composite with the identity. -/
theorem back_mbta3 : MBTA3 (S := V.monoidal.toTensorAssociator)
    (S' := V.monoidal.toTensorAssociator) (U := V.monoidal.tensorUnit)
    (U' := V.monoidal.tensorUnit) (χ₁ := backHom V V')
    (χ₂ := SymBicatId.chiHom V.monoidal.toTensorAssociator)
    (ι₁ := compareUnit V V' ≫ compareUnit V' V) (ι₂ := 𝟙 V.monoidal.tensorUnit.unit) (idTrans k)
    (tensorCell V V') (unitCell V V') (backRight V V') SymBicatId.delta :=
  fun A => by
    delta mbta3a mbta3b splitTensorMod SymBicatId.delta backHom backNat SymBicatId.chiHom
      SymBicatId.lhs SymBicatId.rhs idTrans idComp Pseudofunctor.mapSquare pasteNat
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V.box generatesSummands_id (generates_unitObj V)) ?_ ?_ <;>
      infer_instance

/-- The axiom (BTA1) of the comparison of the composite with the identity. -/
theorem back_bta1 : BraidingCompatible (S := V.monoidal.toTensorAssociator)
    (S' := V.monoidal.toTensorAssociator) (χ₁ := backHom V V')
    (χ₂ := SymBicatId.chiHom V.monoidal.toTensorAssociator)
    (Br := V.symmetric.toBraidedMonoidalBicategory)
    (Br' := V.symmetric.toBraidedMonoidalBicategory) (idTrans k) (tensorCell V V') (backBraid V V')
    fun A B => idNat (V.symmetric.braiding.bApp A B) :=
  fun A B => by
    delta backHom backNat SymBicatId.chiHom SymBicatId.lhs SymBicatId.rhs idTrans idComp
      Pseudofunctor.mapSquare pasteNat idNat Pseudofunctor.id PrelaxFunctor.id
      PrelaxFunctorStruct.id Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure V.box) ?_ ?_ <;> infer_instance

end Laws

/-- The comparison there and back is the identity. -/
theorem comp_isEquivalentTo : ((compareHom V V').comp (compareHom V' V)).IsEquivalentTo
    (SymMonBicat.idHom V.toSymMonBicat) := by
  let θ : SymmetricMonoidalTransformation ((compareHom V V').comp (compareHom V' V))
      (SymMonBicat.idHom V.toSymMonBicat) :=
    { toStrongTrans := idTrans k
      tensorMod := tensorCell V V'
      tensorMod_naturality := tensorCell_natural V V'
      unitMod := unitCell V V'
      mbta1 := back_mbta1 V V'
      mbta2 := back_mbta2 V V'
      mbta3 := back_mbta3 V V'
      bta1 := back_bta1 V V' }
  exact ⟨θ, (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).2
    fun C => ⟨Bicategory.Equivalence.id C, rfl⟩⟩

end Uniqueness

/-- **The Deligne symmetric monoidal structure is unique**: between the symmetric monoidal
bicategories of any two of them there is an equivalence whose underlying pseudofunctor is the
identity of the bicategory of finite semisimple linear categories. -/
theorem DeligneSymMonBicat.exists_isEquivalence {k : Type w} [Field k]
    (V V' : DeligneSymMonBicat.{w, v, u} k) :
    ∃ H : SymmetricMonoidalHomomorphism V.toSymMonBicat V'.toSymMonBicat,
      H.IsEquivalence ∧ H.toPseudofunctor = Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k) :=
  ⟨Uniqueness.compareHom V V', ⟨Uniqueness.compareHom V' V, Uniqueness.comp_isEquivalentTo V V',
    Uniqueness.comp_isEquivalentTo V' V⟩, rfl⟩

end CategoryTheory.FinSemisimpleLinCat
