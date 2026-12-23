/-
The tensor transformation of a composite of homomorphisms.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.ComparisonPasting

/-!
# The tensor transformation of a composite homomorphism

Let `H : M → M′` and `K : M′ → M″` be homomorphisms between bicategories with tensor products, and
let `χ_H`, `χ_K` be adjoint equivalences that compare the tensor products along them. This file
defines the tensor transformation `χ_{KH}` of the composite in Schommer-Pries's thesis,
Definition 2.12.

* `SymBicatComp.compChi`: the adjoint equivalence `χ_{KH}`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatComp

section Components

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- The component at `a` of an invertible modification. -/
def modIsoApp {η θ : F ⟶ G} (e : η ≅ θ) (a : B) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.inv_hom_id

/-- The component at `a` of a unit isomorphism `1 ≅ η ≫ θ` of transformations. -/
def unitIsoApp {η : F ⟶ G} {θ : G ⟶ F} (e : 𝟙 F ≅ η ≫ θ) (a : B) :
    𝟙 (F.obj a) ≅ η.app a ≫ θ.app a :=
  modIsoApp e a

/-- The component at `a` of a counit isomorphism `η ≫ θ ≅ 1` of transformations. -/
def counitIsoApp {η : F ⟶ G} {θ : G ⟶ F} (e : η ≫ θ ≅ 𝟙 F) (a : B) :
    η.app a ≫ θ.app a ≅ 𝟙 (F.obj a) :=
  modIsoApp e a

end Components

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {H : M ⥤ᵖ M'} {K : M' ⥤ᵖ M''}

/-- The *tensor transformation* `χ_{KH}` of the composite of two homomorphisms `H : M → M′` and
`K : M′ → M″` carrying tensor transformations `χ_H` and `χ_K`: an adjoint equivalence from
`⊗″ ∘ (KH × KH)` to `KH ∘ ⊗`. Its component at `(a, b)` is `χ_K` at `(Ha, Hb)` followed by
`K(χ_H)` at `(a, b)`, that is `KH(a) ⊗″ KH(b) → K(Ha ⊗′ Hb) → KH(a ⊗ b)`. The naturality cells
are those of `χ_K` pasted with the images under `K` of those of `χ_H`. The adjoint inverse has
components `K(χ•_H)` followed by `χ•_K`, the unit is the unit of `χ_K` followed by the image
under `K` of the unit of `χ_H`, and the counit is the image under `K` of the counit of `χ_H` after
the counit of `χ_K`. No axiom of a monoidal homomorphism is needed, so only the homomorphisms and
their tensor transformations are arguments.

See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order; the inverse, the unit and the counit are pasted from those of `χ_K` and the images under `K` of those of `χ_H`. -/
def compChi (χH : Bicategory.Equivalence ((H.prod H).comp S'.tensor) (S.tensor.comp H))
    (χK : Bicategory.Equivalence ((K.prod K).comp S''.tensor) (S'.tensor.comp K)) :
    Bicategory.Equivalence (((H.comp K).prod (H.comp K)).comp S''.tensor)
      (S.tensor.comp (H.comp K)) where
  hom := .mk (fun X => χK.hom.app (H.obj X.1, H.obj X.2) ≫ K.map (χH.hom.app X))
    (fun f => pasteNat (χK.hom.naturality (H.map f.1 ×ₘ H.map f.2))
      (K.mapSquare (χH.hom.naturality f)))
    (law_chiHom_natNat χH.hom χK.hom) (law_chiHom_natId χH.hom χK.hom)
    (law_chiHom_natComp χH.hom χK.hom)
  inv := .mk (fun X => K.map (χH.inv.app X) ≫ χK.inv.app (H.obj X.1, H.obj X.2))
    (fun f => pasteNat (K.mapSquare (χH.inv.naturality f))
      (χK.inv.naturality (H.map f.1 ×ₘ H.map f.2)))
    (law_chiInv_natNat χH.inv χK.inv) (law_chiInv_natId χH.inv χK.inv)
    (law_chiInv_natComp χH.inv χK.inv)
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun X => unitIsoApp χK.unit (H.obj X.1, H.obj X.2) ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫
      whiskerRightIso ((K.mapId _).symm ≪≫ K.map₂Iso (unitIsoApp χH.unit X) ≪≫
        K.mapComp _ _) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (fun f => aux1_unitNat K (χK.unit.hom.as.naturality ((H.prod H).map f))
      (χH.unit.hom.as.naturality f) rfl rfl)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun X => α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      whiskerLeftIso (K.map (χH.inv.app X)) (whiskerRightIso
        (counitIsoApp χK.counit (H.obj X.1, H.obj X.2)) _ ≪≫ λ_ _) ≪≫
      (K.mapComp _ _).symm ≪≫ K.map₂Iso (counitIsoApp χH.counit X) ≪≫ K.mapId _)
    (fun f => aux1_counitNat K (χK.counit.hom.as.naturality ((H.prod H).map f))
      (χH.counit.hom.as.naturality f) rfl rfl)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    congrArg Iso.hom (pasted_leftZigzag K (unitIsoApp χK.unit (H.obj X.1, H.obj X.2))
      (counitIsoApp χK.counit (H.obj X.1, H.obj X.2)) (χK.appAdjunction (H.obj X.1, H.obj X.2))
      (unitIsoApp χH.unit X) (counitIsoApp χH.counit X) (χH.appAdjunction X) rfl rfl rfl rfl))

end SymBicatComp
