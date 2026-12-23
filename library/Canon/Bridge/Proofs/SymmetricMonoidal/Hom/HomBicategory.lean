/-
The two bicategories of symmetric monoidal homomorphisms.
-/
import Canon.Bridge.Proofs.Biequivalence
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Homomorphism
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Modification
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory

/-!
# The two bicategories of symmetric monoidal homomorphisms are equivalent

The symmetric monoidal homomorphisms between two bundled symmetric monoidal bicategories, their
transformations and their modifications are, read unbundled, those between `Canon.Bridge.symMon M`
and `Canon.Bridge.symMon N`, and identities and composites of transformations agree up to
modifications with identity components.

## Main definitions and results

* `Canon.Bridge.Hom.toHomBicategory M N`: the homomorphism of bicategories.
* `Canon.Bridge.Hom.isBiequivalence_toHomBicategory`,
  `Canon.Bridge.Hom.isEquivalence_toHomBicategory`: it is an equivalence of bicategories.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMon

variable {H₁ H₂ H₃ : Bicategory.SymmetricMonoidalHomomorphism M N}

/-- The identity transformation, read unbundled, is the identity. -/
def transIdIso (H : Bicategory.SymmetricMonoidalHomomorphism M N) :
    trans (Bicategory.SymmetricMonoidalTransformation.id H) ≅
      Canon.SymmetricMonoidalTransformation.id (hom H) :=
  SymmetricMonoidalModification.isoMk (fun _ => Iso.refl _)
    (fun {a b} f => by
      change H.map f ◁ 𝟙 (𝟙 (H.obj b)) ≫ (BicatSquare.id (H.map f)).hom =
        ((Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality f).hom ≫
          𝟙 (𝟙 (H.obj a)) ▷ H.map f
      simp [Pseudofunctor.StrongTrans.id])
    (fun a b => by
      change (SymBicatGeneral.idTensorMod H.toMonoidalHomomorphismData a b).hom ≫
          _ ◁ 𝟙 _ = _ ▷ _ ≫ _
      have e : SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (H.obj a)))
          (𝟙 (𝟙 (H.obj b))) = 𝟙 _ :=
        SymmetricMonoidalBicategoryData.tensor.map₂_id _
      erw [e]
      simp [Canon.SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id]
      erw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]
      rfl)
    (by
      change (ρ_ H.ι.hom).hom = H.ι.hom ◁ 𝟙 _ ≫ (ρ_ H.ι.hom).hom
      simp)

/-- A composite of transformations, read unbundled, is the composite. -/
def transCompIso (θ : Bicategory.SymmetricMonoidalTransformation H₁ H₂)
    (θ' : Bicategory.SymmetricMonoidalTransformation H₂ H₃) :
    trans (θ.vcomp θ') ≅ (trans θ).comp (trans θ') :=
  SymmetricMonoidalModification.isoMk (fun _ => Iso.refl _)
    (fun {a b} f => by
      change H₁.map f ◁ 𝟙 _ ≫ (BicatSquare.paste (θ.naturality f) (θ'.naturality f)).hom =
        ((θ.toStrongTrans.vcomp θ'.toStrongTrans).naturality f).hom ≫ 𝟙 _ ▷ H₃.map f
      rw [strongTrans_comp_naturality]
      simp
      erw [Category.comp_id])
    (fun a b => by
      change (MonoidalTransformationData.compTensorMod θ.toMonoidalTransformationData
          θ'.toMonoidalTransformationData a b).hom ≫ _ ◁ 𝟙 _ = _ ▷ _ ≫ _
      have e : SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (θ.app a ≫ θ'.app a))
          (𝟙 (θ.app b ≫ θ'.app b)) = 𝟙 _ :=
        SymmetricMonoidalBicategoryData.tensor.map₂_id _
      erw [e]
      simp [Canon.SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        MonoidalTransformationData.compTensorMod, tensorator]
      erw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]
      rfl)
    (by
      change ((α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod _ ≪≫ θ'.unitMod).hom = _ ◁ 𝟙 _ ≫ _
      simp [Canon.SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp]
      erw [Category.id_comp]
      rfl)

variable (M N)

/-- The homomorphism from the bundled symmetric monoidal homomorphisms to the unbundled ones. -/
def toHomBicategory : Bicategory.SymmetricMonoidalHomomorphism M N ⥤ᵖ
    Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier where
  obj H := hom H
  map θ := trans θ
  map₂ m := modEquiv m
  map₂_id _ := SymmetricMonoidalModification.ext (funext fun _ => rfl)
  map₂_comp _ _ := SymmetricMonoidalModification.ext (funext fun _ => rfl)
  mapId H := transIdIso H
  mapComp θ θ' := transCompIso θ θ'
  map₂_whisker_left {_ _ _} θ {_ _} m := SymmetricMonoidalModification.ext (funext fun a => by
    change θ.app a ◁ m.app a = 𝟙 _ ≫ θ.app a ◁ m.app a ≫ 𝟙 _
    simp)
  map₂_whisker_right {_ _ _ _ _} m θ := SymmetricMonoidalModification.ext (funext fun a => by
    change m.app a ▷ θ.app a = 𝟙 _ ≫ m.app a ▷ θ.app a ≫ 𝟙 _
    simp)
  map₂_associator {_ _ _ _} θ θ' θ'' := SymmetricMonoidalModification.ext (funext fun a => by
    change (α_ (θ.app a) (θ'.app a) (θ''.app a)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ''.app a ≫
      (α_ (θ.app a) (θ'.app a) (θ''.app a)).hom ≫ θ.app a ◁ 𝟙 _ ≫ 𝟙 _
    simp)
  map₂_left_unitor θ := SymmetricMonoidalModification.ext (funext fun a => by
    change (λ_ (θ.app a)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ.app a ≫ (λ_ (θ.app a)).hom
    simp)
  map₂_right_unitor θ := SymmetricMonoidalModification.ext (funext fun a => by
    change (ρ_ (θ.app a)).hom = 𝟙 _ ≫ θ.app a ◁ 𝟙 _ ≫ (ρ_ (θ.app a)).hom
    simp)

/-- The homomorphism between the two bicategories of homomorphisms is a biequivalence: it is
bijective on objects, 1-morphisms and 2-morphisms. -/
theorem isBiequivalence_toHomBicategory : IsBiequivalence (toHomBicategory M N) where
  essSurj T := ⟨ofHom T, by
    change AreEquivalentObjects (hom (ofHom T)) T
    rw [hom_ofHom]
    exact ⟨𝟙 T, 𝟙 T, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩⟩
  isEquivalence_mapFunctor H H' :=
    { faithful := ⟨fun {_ _ _ _} h => modEquiv.injective h⟩
      full := ⟨fun {_ _} m => ⟨modEquiv.symm m, modEquiv.apply_symm_apply m⟩⟩
      essSurj := ⟨fun θ => ⟨ofTrans θ, ⟨Iso.refl _⟩⟩⟩ }

/-- The two bicategories of symmetric monoidal homomorphisms are equivalent. -/
theorem isEquivalence_toHomBicategory : (toHomBicategory M N).IsEquivalence :=
  isEquivalence_of_isBiequivalence (isBiequivalence_toHomBicategory M N)

end Canon.Bridge.Hom
