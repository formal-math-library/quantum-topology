/-
Whiskering of symmetric monoidal transformations and modifications with symmetric monoidal
homomorphisms, and the composition homomorphisms of their hom bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.WhiskeredTransformation

/-!
# Whiskering, and composition of hom bicategories

A symmetric monoidal transformation `θ` can be whiskered with a symmetric monoidal homomorphism
on either side: `θ.postWhisker K` has components `K(θ_a)` and `θ.preWhisker H` has components
`θ_{Ha}`. Both are symmetric monoidal transformations, all axioms included, over arbitrary
symmetric monoidal bicategories.

The horizontal composite of `θ : H → H′` and `θ′ : K → K′` is `Kθ` followed by `θ′H′`, and
modifications are composed in the same way. With the composite of homomorphisms on objects this
is a homomorphism of bicategories

  `SymMonBicat.composition : SymBicat(M, M′) × SymBicat(M′, M″) ⥤ᵖ SymBicat(M, M″)`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}}

namespace SymmetricMonoidalTransformation

/-- The *whiskering* `Kθ : KG → KG′` of a symmetric monoidal transformation `θ : G → G′` with a
symmetric monoidal homomorphism `K` after it: its component at `a` is `K(θ_a)`, its tensor
constraint is pasted from the image under `K` of that of `θ` and a naturality cell of `χ_K`,
and its unit constraint from the image under `K` of that of `θ`.

See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order, so `G.comp K` is `KG`. -/
def postWhisker {G G' : SymmetricMonoidalHomomorphism M M'}
    (θ : SymmetricMonoidalTransformation G G') (K : SymmetricMonoidalHomomorphism M' M'') :
    SymmetricMonoidalTransformation (G.comp K) (G'.comp K) where
  toStrongTrans := Pseudofunctor.StrongTrans.postWhisker θ.toStrongTrans K.toPseudofunctor
  tensorMod := MonoidalTransformationData.postWhiskerTensorMod θ.toMonoidalTransformationData
    K.toMonoidalHomomorphismData
  tensorMod_naturality := SymBicatTri.law_post_tensorMod_naturality θ.toMonoidalTransformationData
    K.toMonoidalHomomorphismData
  unitMod := MonoidalTransformationData.postWhiskerUnitMod θ.toMonoidalTransformationData
    K.toMonoidalHomomorphismData
  mbta1 := θ.toMonoidalTransformationData.postMTD_mbta1 K.toMonoidalHomomorphismData θ.mbta1
  mbta2 := θ.toMonoidalTransformationData.postMTD_mbta2 K.toMonoidalHomomorphismData θ.mbta2
  mbta3 := θ.toMonoidalTransformationData.postMTD_mbta3 K.toMonoidalHomomorphismData θ.mbta3
  bta1 := SymBicatTri.law_post_bta1 (Sm := M.symmetric) (Sm' := M'.symmetric)
    (Sm'' := M''.symmetric) (G := G.toSyllepticMonoidalHomomorphismData)
    (G' := G'.toSyllepticMonoidalHomomorphismData) θ.toBraidedMonoidalTransformationData
    K.toSyllepticMonoidalHomomorphismData

/-- The *whiskering* `θF : GF → G′F` of a symmetric monoidal transformation `θ : G → G′` with a
symmetric monoidal homomorphism `F` before it: its component at `a` is `θ_{Fa}`, and its
constraints are pasted from those of `θ` and the naturality cells of `θ` at `χ_F` and `ι_F`.

See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order, so `F.comp G` is `GF`. -/
def preWhisker (F : SymmetricMonoidalHomomorphism M M')
    {G G' : SymmetricMonoidalHomomorphism M' M''} (θ : SymmetricMonoidalTransformation G G') :
    SymmetricMonoidalTransformation (F.comp G) (F.comp G') where
  toStrongTrans := Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ.toStrongTrans
  tensorMod := MonoidalTransformationData.preWhiskerTensorMod F.toMonoidalHomomorphismData
    θ.toMonoidalTransformationData
  tensorMod_naturality := SymBicatTri.law_pre_tensorMod_naturality F.toMonoidalHomomorphismData
    θ.toMonoidalTransformationData
  unitMod := MonoidalTransformationData.preWhiskerUnitMod F.toMonoidalHomomorphismData
    θ.toMonoidalTransformationData
  mbta1 := θ.toMonoidalTransformationData.preMTD_mbta1 F.toMonoidalHomomorphismData θ.mbta1
  mbta2 := θ.toMonoidalTransformationData.preMTD_mbta2 F.toMonoidalHomomorphismData θ.mbta2
  mbta3 := θ.toMonoidalTransformationData.preMTD_mbta3 F.toMonoidalHomomorphismData θ.mbta3
  bta1 := SymBicatTri.law_pre_bta1 (Sm := M.symmetric) (Sm' := M'.symmetric)
    (Sm'' := M''.symmetric) F.toSyllepticMonoidalHomomorphismData
    (G := G.toSyllepticMonoidalHomomorphismData) (G' := G'.toSyllepticMonoidalHomomorphismData)
    θ.toBraidedMonoidalTransformationData

/-- The horizontal composite `KH → K′H′` of `θ : H → H′` and `θ′ : K → K′`: the whiskering `Kθ`
followed by the whiskering `θ′H′`. -/
def hcomp {H H' : SymmetricMonoidalHomomorphism M M'} {K K' : SymmetricMonoidalHomomorphism M' M''}
    (θ : SymmetricMonoidalTransformation H H') (θ' : SymmetricMonoidalTransformation K K') :
    SymmetricMonoidalTransformation (H.comp K) (H'.comp K') :=
  (θ.postWhisker K).vcomp (preWhisker H' θ')

/-- An isomorphism of symmetric monoidal transformations from one of the underlying
transformations that is compatible with the tensor and unit constraints. -/
def isoMk {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
    {θ θ' : SymmetricMonoidalTransformation H₁ H₂}
    (e : SymBicatGeneral.STIso θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (ht : SymBicatGeneral.TensorComm θ.toMonoidalTransformationData
      θ'.toMonoidalTransformationData e.hom.as)
    (hu : SymBicatGeneral.UnitComm θ.toMonoidalTransformationData
      θ'.toMonoidalTransformationData e.hom.as) :
    @Iso _ (SymMonBicat.homCategory H₁ H₂) θ θ' :=
  @Iso.mk _ (SymMonBicat.homCategory H₁ H₂) _ _
    ⟨e.hom.as, ht, hu⟩
    ⟨e.inv.as, SymBicatGeneral.law_inv_tensor_comm e ht, SymBicatGeneral.law_inv_unit_comm e hu⟩
    (SymMonBicat.modification_ext fun a => congrArg (fun m => m.as.app a) e.hom_inv_id)
    (SymMonBicat.modification_ext fun a => congrArg (fun m => m.as.app a) e.inv_hom_id)

/-- The horizontal composite of modifications `m : θ₁ → θ₂` and `m′ : θ₁′ → θ₂′`: `Km` beside
`θ₁′H′`, followed by `Kθ₂` beside `m′H′`. -/
def Modification.hcomp {H H' : SymmetricMonoidalHomomorphism M M'}
    {K K' : SymmetricMonoidalHomomorphism M' M''}
    {θ₁ θ₂ : SymmetricMonoidalTransformation H H'}
    {θ₁' θ₂' : SymmetricMonoidalTransformation K K'}
    (m : θ₁.Modification θ₂) (m' : θ₁'.Modification θ₂') :
    (θ₁.hcomp θ₁').Modification (θ₂.hcomp θ₂') where
  toModification := Pseudofunctor.StrongTrans.Modification.hcomp
    (Pseudofunctor.StrongTrans.Modification.postWhisker m.toModification K.toPseudofunctor)
    (Pseudofunctor.StrongTrans.Modification.preWhisker H'.toPseudofunctor m'.toModification)
  tensor_comm := SymBicatTri.law_hcompMod_tensor_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
    (Sm'' := M''.symmetric) (H := H.toSyllepticMonoidalHomomorphismData)
    (H' := H'.toSyllepticMonoidalHomomorphismData) (K := K.toSyllepticMonoidalHomomorphismData)
    (K' := K'.toSyllepticMonoidalHomomorphismData)
    (θ₁ := θ₁.toBraidedMonoidalTransformationData) (θ₂ := θ₂.toBraidedMonoidalTransformationData)
    (θ₁' := θ₁'.toBraidedMonoidalTransformationData)
    (θ₂' := θ₂'.toBraidedMonoidalTransformationData)
    ⟨m.toModification, m.tensor_comm, m.unit_comm⟩
    ⟨m'.toModification, m'.tensor_comm, m'.unit_comm⟩
  unit_comm := SymBicatTri.law_hcompMod_unit_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
    (Sm'' := M''.symmetric) (H := H.toSyllepticMonoidalHomomorphismData)
    (H' := H'.toSyllepticMonoidalHomomorphismData) (K := K.toSyllepticMonoidalHomomorphismData)
    (K' := K'.toSyllepticMonoidalHomomorphismData)
    (θ₁ := θ₁.toBraidedMonoidalTransformationData) (θ₂ := θ₂.toBraidedMonoidalTransformationData)
    (θ₁' := θ₁'.toBraidedMonoidalTransformationData)
    (θ₂' := θ₂'.toBraidedMonoidalTransformationData)
    ⟨m.toModification, m.tensor_comm, m.unit_comm⟩
    ⟨m'.toModification, m'.tensor_comm, m'.unit_comm⟩

end SymmetricMonoidalTransformation

namespace SymMonBicat

open SymmetricMonoidalTransformation

/-- The unit constraint of `composition` at `(H, K)`: its components are `K(1) ≫ 1 ≅ 1`. -/
def compositionMapId (H : SymmetricMonoidalHomomorphism M M')
    (K : SymmetricMonoidalHomomorphism M' M'') :
    @Iso _ (homCategory (H.comp K) (H.comp K))
      ((SymmetricMonoidalTransformation.id H).hcomp (SymmetricMonoidalTransformation.id K))
      (SymmetricMonoidalTransformation.id (H.comp K)) :=
  isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun A => ρ_ _ ≪≫ K.mapId (H.obj A))
      (SymBicatTri.law_mapIdApp_naturality (Sm := M.symmetric) (Sm' := M'.symmetric)
        (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
        K.toSyllepticMonoidalHomomorphismData))
    (SymBicatTri.law_mapId_tensor_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData)
    (SymBicatTri.law_mapId_unit_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
      K.toSyllepticMonoidalHomomorphismData)

/-- The composition constraint of `composition`, pasted from the constraints of `K` and the
naturality cells of `θ′`. -/
def compositionMapComp {H H' H'' : SymmetricMonoidalHomomorphism M M'}
    {K K' K'' : SymmetricMonoidalHomomorphism M' M''}
    (θ : SymmetricMonoidalTransformation H H') (ψ : SymmetricMonoidalTransformation H' H'')
    (θ' : SymmetricMonoidalTransformation K K') (ψ' : SymmetricMonoidalTransformation K' K'') :
    @Iso _ (homCategory (H.comp K) (H''.comp K''))
      ((θ.vcomp ψ).hcomp (θ'.vcomp ψ')) ((θ.hcomp θ').vcomp (ψ.hcomp ψ')) :=
  isoMk
    (Pseudofunctor.StrongTrans.isoMk
      (fun A => whiskerRightIso (K.mapComp (θ.app A) (ψ.app A)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (θ'.naturality (ψ.app A)) _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm)
      (SymBicatTri.law_mapCompApp_naturality (Sm := M.symmetric) (Sm' := M'.symmetric)
        (Sm'' := M''.symmetric)
        (H := H.toSyllepticMonoidalHomomorphismData) (H' := H'.toSyllepticMonoidalHomomorphismData)
        (H'' := H''.toSyllepticMonoidalHomomorphismData)
        (K := K.toSyllepticMonoidalHomomorphismData) (K' := K'.toSyllepticMonoidalHomomorphismData)
        (K'' := K''.toSyllepticMonoidalHomomorphismData)
        θ.toBraidedMonoidalTransformationData ψ.toBraidedMonoidalTransformationData
        θ'.toBraidedMonoidalTransformationData ψ'.toBraidedMonoidalTransformationData))
    (SymBicatTri.law_mapComp_tensor_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric)
      (H := H.toSyllepticMonoidalHomomorphismData) (H' := H'.toSyllepticMonoidalHomomorphismData)
      (H'' := H''.toSyllepticMonoidalHomomorphismData)
      (K := K.toSyllepticMonoidalHomomorphismData) (K' := K'.toSyllepticMonoidalHomomorphismData)
      (K'' := K''.toSyllepticMonoidalHomomorphismData)
      θ.toBraidedMonoidalTransformationData ψ.toBraidedMonoidalTransformationData
      θ'.toBraidedMonoidalTransformationData ψ'.toBraidedMonoidalTransformationData)
    (SymBicatTri.law_mapComp_unit_comm (Sm := M.symmetric) (Sm' := M'.symmetric)
      (Sm'' := M''.symmetric)
      (H := H.toSyllepticMonoidalHomomorphismData) (H' := H'.toSyllepticMonoidalHomomorphismData)
      (H'' := H''.toSyllepticMonoidalHomomorphismData)
      (K := K.toSyllepticMonoidalHomomorphismData) (K' := K'.toSyllepticMonoidalHomomorphismData)
      (K'' := K''.toSyllepticMonoidalHomomorphismData)
      θ.toBraidedMonoidalTransformationData ψ.toBraidedMonoidalTransformationData
      θ'.toBraidedMonoidalTransformationData ψ'.toBraidedMonoidalTransformationData)

variable (M M' M'') in
/-- The *composition homomorphism* of hom bicategories
`SymBicat(M, M′) × SymBicat(M′, M″) → SymBicat(M, M″)`. It sends homomorphisms `(H, K)` to the
composite `KH`, transformations `(θ, θ′)` to the whiskering `Kθ` followed by the whiskering
`θ′H′`, and modifications `(m, m′)` to the same composite of whiskered modifications; its unit
constraint at `(H, K)` has the components `K(1) ≫ 1 ≅ 1`, and its composition constraint is
pasted from the constraints of `K` and the naturality cells of `θ′`.

See more: schommer-pries-thesis-2d-extended-tqft p.125
See more: schommer-pries-thesis-2d-extended-tqft p.125
See more: schommer-pries-thesis-2d-extended-tqft p.124
Convention: composition is written in diagrammatic order; of the two composites of whiskerings, the one that uses `Kθ` first is taken, as for bicategories. -/
def composition : (SymmetricMonoidalHomomorphism M M' × SymmetricMonoidalHomomorphism M' M'') ⥤ᵖ
    SymmetricMonoidalHomomorphism M M'' where
  obj p := p.1.comp p.2
  map f := SymmetricMonoidalTransformation.hcomp f.1 f.2
  map₂ η := Modification.hcomp η.1 η.2
  map₂_id _ := modification_ext fun _ =>
    SymBicatTri.core_hcomp_id _ _ _
  map₂_comp {p q f g h} η θ := modification_ext fun A =>
    SymBicatTri.core_hcomp_comp p.2.toPseudofunctor (η.1.app A) (θ.1.app A) (η.2.app _)
      (θ.2.app _)
  mapId p := compositionMapId p.1 p.2
  mapComp f g := compositionMapComp f.1 g.1 f.2 g.2
  map₂_whisker_left {p q r} f {g h} η := modification_ext fun A =>
    SymBicatTri.core_whisker_left p.2.toPseudofunctor (f.1.app A) (η.1.app A) _ (η.2.app _)
      (f.2.naturality _) (f.2.naturality _) (f.2.naturality_naturality _)
  map₂_whisker_right {p q r f g} η h := modification_ext fun A =>
    SymBicatTri.core_whisker_right p.2.toPseudofunctor (η.1.app A) (h.1.app A) (η.2.app _)
      (η.2.app _) _ _ (f.2.naturality _) (g.2.naturality _) (η.2.naturality _)
  map₂_associator {p q r s} f g h := modification_ext fun A =>
    SymBicatTri.core_conj _ _ _ _ _ _ _ (SymBicatTri.core_associator f.2.toStrongTrans
      g.2.toStrongTrans h.2.toStrongTrans (f.1.app A) (g.1.app A) (h.1.app A))
  map₂_left_unitor {p q} f := modification_ext fun A =>
    SymBicatTri.core_left_unitor p.2.toPseudofunctor (f.1.app A) _
  map₂_right_unitor {p q} f := modification_ext fun A =>
    SymBicatTri.core_right_unitor f.2.toStrongTrans (f.1.app A)

end SymMonBicat

end CategoryTheory.Bicategory
