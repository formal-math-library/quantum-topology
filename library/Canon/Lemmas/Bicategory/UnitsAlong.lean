import Canon.Lemmas.Bicategory.ConjugateSquare
import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.SymBicatTri

/-!
# Endomorphisms of the units along monoidal transformations

Let `z` be an endomorphism of the unit of the source of two monoidal homomorphisms `H` and `K`, and
`z'` one of the unit of the target. Squares that put `z'` over the images of `z` under `H` and `K`
*correspond* along a monoidal transformation from `H` to `K` when they commute with its square at
`z`.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalTransformationData.UnitsAlong`: corresponding squares.

## Main results

* `unitsAlong_id`, `unitsAlong_comp_iff`, `UnitsAlong.inv`, `unitsAlong_preMTD_iff`: identities,
  composites, inverses and restrictions of monoidal transformations.
* `unitsAlong_iff_of_iso`: isomorphic monoidal transformations.
* `unitsAlong_conjSquare_iff`: the squares of isomorphisms from conjugates.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open SymBicatGeneral (idMTD compMTD STIso UnitComm)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalTransformationData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H K L : MonoidalHomomorphismData U U'} {z : U.unit ⟶ U.unit} {z' : U'.unit ⟶ U'.unit}

/-- Squares that put an endomorphism `z'` of the unit over the images of `z` under `H` and `K`
*correspond* along a monoidal transformation from `H` to `K`. -/
def UnitsAlong (θ : MonoidalTransformationData H K) (s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z)
    (t : z' ≫ K.ι.hom ≅ K.ι.hom ≫ K.map z) : Prop :=
  SquareComm (pasteNat s (θ.naturality z)) t θ.unitMod.hom θ.unitMod.hom

variable {s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z} {t : z' ≫ K.ι.hom ≅ K.ι.hom ≫ K.map z}
  {r : z' ≫ L.ι.hom ≅ L.ι.hom ≫ L.map z}

/-- A square corresponds to itself along the identity. -/
theorem unitsAlong_id (s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z) : (idMTD H).UnitsAlong s s :=
  SquareComm.rightUnitor_hom s

/-- Squares correspond along a composite when they correspond along both factors. -/
theorem unitsAlong_comp_iff {θ : MonoidalTransformationData H K}
    {ψ : MonoidalTransformationData K L} (h : θ.UnitsAlong s t) :
    (compMTD θ ψ).UnitsAlong s r ↔ ψ.UnitsAlong t r := by
  have h₁ : SquareComm (pasteNat s ((compMTD θ ψ).naturality z)) (pasteNat t (ψ.naturality z))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod (ψ.app U.unit)).hom
      ((α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod (ψ.app U.unit)).hom :=
    (SquareComm.associator_inv _ _ _).comp (h.whiskerRight _)
  have e : (compMTD θ ψ).unitMod.hom = ((α_ _ _ _).symm ≪≫
      whiskerRightIso θ.unitMod (ψ.app U.unit)).hom ≫ ψ.unitMod.hom :=
    (Category.assoc _ _ _).symm
  unfold UnitsAlong
  rw [e]
  exact ⟨fun h₂ => SquareComm.of_comp_left h₁ h₂, fun h₂ => h₁.comp h₂⟩

/-- Squares correspond along isomorphic monoidal transformations at the same time. -/
theorem unitsAlong_iff_of_iso {θ θ' : MonoidalTransformationData H K} (e : STIso θ θ')
    (he : UnitComm θ θ' e.hom.as) : θ.UnitsAlong s t ↔ θ'.UnitsAlong s t := by
  have h₁ : SquareComm (pasteNat s (θ.naturality z)) (pasteNat s (θ'.naturality z))
      (whiskerLeftIso _ (e.appIso U.unit)).hom (whiskerLeftIso _ (e.appIso U.unit)).hom :=
    SquareComm.whiskerLeft _ (e.hom.as.naturality z)
  have e' : θ.unitMod.hom = (whiskerLeftIso _ (e.appIso U.unit)).hom ≫ θ'.unitMod.hom := he.symm
  unfold UnitsAlong
  rw [e']
  exact ⟨fun h₂ => SquareComm.of_comp_left h₁ h₂, fun h₂ => h₁.comp h₂⟩

/-- Corresponding squares correspond along an inverse. -/
theorem UnitsAlong.inv {θ : MonoidalTransformationData H K} {ψ : MonoidalTransformationData K H}
    (h : θ.UnitsAlong s t) (e : STIso (idMTD H) (compMTD θ ψ))
    (he : UnitComm (idMTD H) (compMTD θ ψ) e.hom.as) : ψ.UnitsAlong t s :=
  (unitsAlong_comp_iff h).1 ((unitsAlong_iff_of_iso e he).1 (unitsAlong_id s))

/-- The squares of isomorphisms from conjugates correspond along a transformation exactly when it
carries the isomorphisms to one another. -/
theorem unitsAlong_conjSquare_iff (θ : MonoidalTransformationData H K)
    (i : H.ι.hom ≫ H.map z ≫ H.ι.inv ≅ z') (j : K.ι.hom ≫ K.map z ≫ K.ι.inv ≅ z') :
    θ.UnitsAlong (H.ι.conjSquare i) (K.ι.conjSquare j) ↔
      (H.ι.conjIso K.ι θ.unitMod (θ.naturality z)).hom ≫ j.hom = i.hom := by
  have h := H.ι.conjSquare_squareComm K.ι θ.unitMod (θ.naturality z) j
  constructor
  · intro h'
    have hH : IsEquivalence H.ι.hom := ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
    have hK : IsEquivalence K.ι.hom := ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
    obtain ⟨r, ⟨η⟩, -⟩ := hH.of_comp_left (.of_iso θ.unitMod.symm hK)
    have h₁ := SquareComm.comp h' (SquareComm.inv θ.unitMod θ.unitMod h)
    rw [Iso.hom_inv_id, ← id_whiskerRight] at h₁
    have h₂ := SquareComm.of_whiskerRight _ η.symm h₁
    have h₃ : i = H.ι.conjIso K.ι θ.unitMod (θ.naturality z) ≪≫ j :=
      H.ι.conjSquare.injective (Iso.ext (by simpa [SquareComm] using h₂.symm))
    exact (congrArg Iso.hom h₃).symm
  · intro h'
    have e : i = H.ι.conjIso K.ι θ.unitMod (θ.naturality z) ≪≫ j := Iso.ext h'.symm
    rw [e]
    exact h

section Restriction

variable {A : Type u} [Bicategory.{w, v} A] {SA : TensorAssociator A} {UA : TensorUnit SA}
  (P : MonoidalHomomorphismData UA U) {x : UA.unit ⟶ UA.unit}

/-- Squares correspond along a transformation exactly when their pastings with the images of a
square correspond along its restriction. -/
theorem unitsAlong_preMTD_iff (p : z ≫ P.ι.hom ≅ P.ι.hom ≫ P.map x)
    (θ : MonoidalTransformationData H K) :
    (SymBicatTri.preMTD P θ).UnitsAlong (pasteNat s (H.mapSquare p)) (pasteNat t (K.mapSquare p)) ↔
      θ.UnitsAlong s t := by
  have h₁ : SquareComm (pasteNat (pasteNat s (H.mapSquare p)) (θ.naturality (P.map x)))
      (pasteNat (pasteNat s (θ.naturality z)) (K.mapSquare p))
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality P.ι.hom) ≪≫ (α_ _ _ _).symm).hom
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality P.ι.hom) ≪≫ (α_ _ _ _).symm).hom :=
    (SquareComm.associator_hom _ _ _).comp <|
      ((θ.naturality_squareComm p).whiskerLeft _).comp (SquareComm.associator_inv _ _ _)
  have e : (SymBicatTri.preMTD P θ).unitMod.hom = (α_ _ _ _ ≪≫ whiskerLeftIso _
      (θ.naturality P.ι.hom) ≪≫ (α_ _ _ _).symm).hom ≫ θ.unitMod.hom ▷ K.map P.ι.hom := by
    simp only [Iso.trans_hom, Category.assoc]
    rfl
  unfold UnitsAlong
  rw [e]
  constructor
  · intro h
    obtain ⟨r, ⟨η⟩, -⟩ : IsEquivalence (K.map P.ι.hom) :=
      SymBicatGeneral.isEquivalence_pseudofunctor_map _ ⟨P.ι.inv, ⟨P.ι.unit⟩, ⟨P.ι.counit⟩⟩
    exact SquareComm.of_whiskerRight _ η.symm (SquareComm.of_comp_left h₁ h)
  · intro h
    exact h₁.comp (h.whiskerRight _)

end Restriction

end CategoryTheory.Bicategory.MonoidalTransformationData
