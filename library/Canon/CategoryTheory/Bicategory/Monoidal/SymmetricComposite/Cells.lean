/-
The comparison cells of a composite of symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# The cells of a composite of symmetric monoidal homomorphisms

Let `H : M → M′` and `K : M′ → M″` be homomorphisms of bicategories with tensor comparisons `χ_H`
and `χ_K`. The composite `KH` has the tensor comparison `χ_K` followed by `K(χ_H)`
(`SymBicatComp.chiApp`). This file defines the other comparisons of `KH` that Schommer-Pries's
thesis gives in Definition 2.12 and draws in its Figures 2.18–2.21:

* `SymBicatComp.compIota`: the unit comparison `ι_{KH}`, an adjoint equivalence.
* `SymBicatComp.compOmega`: the associativity cell `ω_{KH}`.
* `SymBicatComp.compGamma`, `SymBicatComp.compDelta`: the unit cells `γ_{KH}` and `δ_{KH}`.
* `SymBicatComp.compBraidCell`: the braiding cell `u_{KH}`.

Each is pasted from the cells of `H` and `K` of the same kind, and no law of these cells is used.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatComp

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''} {H : M ⥤ᵖ M'} {K : M' ⥤ᵖ M''}

/-- The *unit comparison* `ι_{KH}` of a composite: the adjoint equivalence `ι_K` followed by
`K(ι_H)`, from `1″` through `K(1′)` to `KH(1)`. Its adjoint inverse is `K(ι•_H)` followed by
`ι•_K`, and its unit is the unit of `ι_K` followed by the image under `K` of the unit of `ι_H`.
Here `ι_H : x → y` and `ι_K : b → K x` may be any adjoint equivalences.

See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order, so `ι_K` comes first. -/
def compIota {x y : M'} {b : M''} (ιH : Bicategory.Equivalence x y)
    (ιK : Bicategory.Equivalence b (K.obj x)) : Bicategory.Equivalence b (K.obj y) :=
  Equivalence.mkOfAdjointifyCounit (f := ιK.hom ≫ K.map ιH.hom)
    (g := K.map ιH.inv ≫ ιK.inv)
    (ιK.unit ≪≫ whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ ((K.mapId _).symm ≪≫
      K.map₂Iso ιH.unit ≪≫ K.mapComp _ _)) _ ≪⊗≫ Iso.refl _)
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (K.map ιH.inv) (whiskerRightIso ιK.counit _ ≪≫ λ_ _) ≪≫
      (K.mapComp _ _).symm ≪≫ K.map₂Iso ιH.counit ≪≫ K.mapId _)

variable (χH : Bicategory.Equivalence ((H.prod H).comp S'.tensor) (S.tensor.comp H))
  (χK : Bicategory.Equivalence ((K.prod K).comp S''.tensor) (S'.tensor.comp K))

/-- The component `χ_K ≫ K(χ_H)` of `χ_{KH}` at a pair of objects. -/
abbrev chiApp (X : M × M) :
    S''.tensorObj (K.obj (H.obj X.1)) (K.obj (H.obj X.2)) ⟶
      K.obj (H.obj (S.tensorObj X.1 X.2)) :=
  χK.hom.app (H.obj X.1, H.obj X.2) ≫ K.map (χH.hom.app X)

/-- The *associativity cell* `ω_{KH}` of a composite at three objects `A`, `B`, `C`, from
`χ ⊗ 1, χ, KH(a)` to `a″, 1 ⊗ χ, χ` for `χ = χ_{KH}`. It splits `χ_{KH} ⊗ 1`, moves `χ_K` past
`K(χ_H) ⊗ 1`, applies the image `K(ω_H)` at `A`, `B`, `C` and the cell `ω_K` at `H A`, `H B`,
`H C`, and moves `K(1 ⊗ χ_H)` back past `χ_K`.

See more: schommer-pries-thesis-2d-extended-tqft p.126
See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order; `ω` has the direction in which this library stores it, inverse to that of the source's figure. -/
def compOmega (ωH : ∀ A B C : M, S'.tensorHom (χH.hom.app (A, B)) (𝟙 (H.obj C)) ≫
      χH.hom.app (S.tensorObj A B, C) ≫ H.map (S.assocApp A B C) ≅
    S'.assocApp (H.obj A) (H.obj B) (H.obj C) ≫ S'.tensorHom (𝟙 (H.obj A)) (χH.hom.app (B, C)) ≫
      χH.hom.app (A, S.tensorObj B C))
    (ωK : ∀ A B C : M', S''.tensorHom (χK.hom.app (A, B)) (𝟙 (K.obj C)) ≫
      χK.hom.app (S'.tensorObj A B, C) ≫ K.map (S'.assocApp A B C) ≅
    S''.assocApp (K.obj A) (K.obj B) (K.obj C) ≫ S''.tensorHom (𝟙 (K.obj A)) (χK.hom.app (B, C)) ≫
      χK.hom.app (A, S'.tensorObj B C))
    (A B C : M) :
    S''.tensorHom (chiApp χH χK (A, B)) (𝟙 _) ≫ chiApp χH χK (S.tensorObj A B, C) ≫
        K.map (H.map (S.assocApp A B C)) ≅
      S''.assocApp _ _ _ ≫ S''.tensorHom (𝟙 _) (chiApp χH χK (B, C)) ≫
        chiApp χH χK (A, S.tensorObj B C) :=
  whiskerRightIso (S''.tensorHomIso (Iso.refl _) (λ_ _).symm ≪≫
    (tensorator S''.tensor _ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (whiskerRightIso (S''.tensorHomIso (Iso.refl _)
    (K.mapId _).symm) _ ≪≫
      χK.hom.naturality (χH.hom.app (A, B) ×ₘ 𝟙 (H.obj C))) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerLeftIso _ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (ωH A B C) ≪≫ K.mapComp₃ _ _ _) ≪≫
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (ωK (H.obj A) (H.obj B) (H.obj C)) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso
    (χK.hom.naturality (𝟙 (H.obj A) ×ₘ χH.hom.app (B, C))).symm _)) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso
    (whiskerLeftIso _ (S''.tensorHomIso (K.mapId _) (Iso.refl _)) ≪≫
      tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (λ_ _) (Iso.refl _)) _)

variable {ιH : Bicategory.Equivalence U'.unit (H.obj U.unit)}
  {ιK : Bicategory.Equivalence U''.unit (K.obj U'.unit)}

/-- The *left unit cell* `γ_{KH}` of a composite at an object `A`, from `l″` to
`ι ⊗ 1, χ, KH(l)` for `ι = ι_{KH}` and `χ = χ_{KH}`. It applies `γ_K` at `H A` and the image
`K(γ_H)` at `A`, moves `K(ι_H ⊗ 1)` past `χ_K` and merges the two tensor products with `1`.

See more: schommer-pries-thesis-2d-extended-tqft p.127
See more: schommer-pries-thesis-2d-extended-tqft p.125
See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: composition is written in diagrammatic order; `γ` has the direction in which this library stores it, inverse to that of the source's figure; the entry on monoidal homomorphisms (p.10098) admits both directions of `γ`. -/
def compGamma (γH : ∀ A : M, U'.lApp (H.obj A) ≅
      S'.tensorHom ιH.hom (𝟙 (H.obj A)) ≫ χH.hom.app (U.unit, A) ≫ H.map (U.lApp A))
    (γK : ∀ A : M', U''.lApp (K.obj A) ≅
      S''.tensorHom ιK.hom (𝟙 (K.obj A)) ≫ χK.hom.app (U'.unit, A) ≫ K.map (U'.lApp A))
    (A : M) : U''.lApp (K.obj (H.obj A)) ≅
      S''.tensorHom (ιK.hom ≫ K.map ιH.hom) (𝟙 _) ≫ chiApp χH χK (U.unit, A) ≫
        K.map (H.map (U.lApp A)) :=
  γK (H.obj A) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (K.map₂Iso (γH A) ≪≫ K.mapComp₃ _ _ _)) ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
    (χK.hom.naturality (ιH.hom ×ₘ 𝟙 (H.obj A))).symm _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
    tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)) _ ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm

/-- The *right unit cell* `δ_{KH}` of a composite at an object `A`, from `1 ⊗ ι, χ, KH(r)` to `r″`
for `ι = ι_{KH}` and `χ = χ_{KH}`. It splits `1 ⊗ ι_{KH}`, moves `χ_K` past `1 ⊗ K(ι_H)`, and
applies the image `K(δ_H)` at `A` and the cell `δ_K` at `H A`.

See more: schommer-pries-thesis-2d-extended-tqft p.127
See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order; `δ` is typed for right unitors `r : a ⊗ 1 → a`. -/
def compDelta (δH : ∀ A : M, S'.tensorHom (𝟙 (H.obj A)) ιH.hom ≫ χH.hom.app (A, U.unit) ≫
      H.map (U.rApp A) ≅ U'.rApp (H.obj A))
    (δK : ∀ A : M', S''.tensorHom (𝟙 (K.obj A)) ιK.hom ≫ χK.hom.app (A, U'.unit) ≫
      K.map (U'.rApp A) ≅ U''.rApp (K.obj A))
    (A : M) : S''.tensorHom (𝟙 _) (ιK.hom ≫ K.map ιH.hom) ≫ chiApp χH χK (A, U.unit) ≫
      K.map (H.map (U.rApp A)) ≅ U''.rApp (K.obj (H.obj A)) :=
  whiskerRightIso (S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
    (tensorator S''.tensor _ _ _ _).symm ≪≫
    whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (χK.hom.naturality (𝟙 (H.obj A) ×ₘ ιH.hom)) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (δH A))) ≪≫
  δK (H.obj A)

/-- The *braiding cell* `u_{KH}` of a composite at two objects `A`, `B`, from `β″, χ` to
`χ, KH(β)` for `χ = χ_{KH}`: the cell `u_K` at `H A`, `H B`, followed by the image `K(u_H)` at
`A`, `B`.

See more: schommer-pries-thesis-2d-extended-tqft p.128
See more: schommer-pries-thesis-2d-extended-tqft p.125
Convention: composition is written in diagrammatic order; `u` has the direction in which this library stores it, inverse to that of the source's figure. -/
def compBraidCell {β : Braiding S} {β' : Braiding S'} {β'' : Braiding S''}
    (uH : ∀ A B : M, β'.bApp (H.obj A) (H.obj B) ≫ χH.hom.app (B, A) ≅
      χH.hom.app (A, B) ≫ H.map (β.bApp A B))
    (uK : ∀ A B : M', β''.bApp (K.obj A) (K.obj B) ≫ χK.hom.app (B, A) ≅
      χK.hom.app (A, B) ≫ K.map (β'.bApp A B))
    (A B : M) : β''.bApp (K.obj (H.obj A)) (K.obj (H.obj B)) ≫ chiApp χH χK (B, A) ≅
      chiApp χH χK (A, B) ≫ K.map (H.map (β.bApp A B)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (uK (H.obj A) (H.obj B)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (K.mapSquare (uH A B)) ≪≫ (α_ _ _ _).symm

end SymBicatComp
