import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Endomorphism
import Canon.CategoryTheory.Bicategory.Transformation

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory

/-- A pointed bicategory (A, p_A): a bicategory with a distinguished object `pt`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Remark 2.9.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 249, prose.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 250, prose.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252, prose.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 251, prose.
Catalogue: qt-def-pointed-bicategory. -/
class Bicategory.Pointed (B : Type u) [Bicategory.{w, v} B] where
  /-- The basepoint `p_B`. -/
  pt : B

/-- The basepoint of the pointed bicategory `X`. -/
local notation "p[" X "]" => (_root_.CategoryTheory.Bicategory.Pointed.pt : X)

/-- A pointed homomorphism: a homomorphism `F : A → B` with `F(p_A) = p_B` (literal equality).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 250, prose.
Catalogue: qt-def-pointed-bicategory. -/
structure PointedPseudofunctor (A : Type u₁) [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
    (B : Type u₂) [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B] extends Pseudofunctor A B where
  /-- `F(p_A) = p_B`. -/
  map_pt : obj p[A] = p[B]

namespace PointedPseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B]

/-- A pointed transformation σ : F → G: a transformation whose component at `p_A` is the identity
1-morphism I_{p_B} (transported along `F(p_A) = p_B = G(p_A)`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 251, prose.
Catalogue: qt-def-pointed-bicategory. -/
structure PointedTrans (F G : PointedPseudofunctor A B) extends
    Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor where
  /-- σ_{p_A} = I_{p_B}. -/
  app_pt : app p[A] = eqToHom (F.map_pt.trans G.map_pt.symm)

/-- A pointed modification Γ : σ → θ: a modification whose component at `p_A` is the identity
2-morphism of I_{p_B}.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252, prose.
Catalogue: qt-def-pointed-bicategory. -/
structure PointedModification {F G : PointedPseudofunctor A B} (σ θ : PointedTrans F G) extends
    Pseudofunctor.StrongTrans.Modification σ.toStrongTrans θ.toStrongTrans where
  /-- Γ_{p_A} = id_{I_{p_B}}. -/
  app_pt : app p[A] = eqToHom (σ.app_pt.trans θ.app_pt.symm)

end PointedPseudofunctor

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {F G : Pseudofunctor A B}

/-- Transport of a transformation τ along 2-isomorphisms `e a : τ_a ≅ t_a`: components `t_a`,
structure 2-isomorphisms τ_f conjugated by the `e` (the source's ⸢can.⸣ on either side).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
def ofAppIso (τ : StrongTrans F G) (t : ∀ a, F.obj a ⟶ G.obj a) (e : ∀ a, τ.app a ≅ t a) :
    StrongTrans F G where
  app := t
  naturality f :=
    whiskerLeftIso (F.map f) (e _).symm ≪≫ τ.naturality f ≪≫ whiskerRightIso (e _) (G.map f)
  naturality_naturality η := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc, τ.naturality_naturality_assoc, whisker_exchange]
  naturality_id a := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange, τ.naturality_id_assoc, whisker_exchange_assoc]
    simp only [id_whiskerLeft, whiskerRight_id, Iso.inv_hom_id_assoc, Category.assoc]
  naturality_comp f g := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← whisker_exchange, τ.naturality_comp_assoc, whisker_exchange_assoc]
    simp only [comp_whiskerLeft, whiskerRight_comp, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight, whisker_assoc,
      whiskerLeft_hom_inv_whiskerRight_assoc]

/-- Transport of a modification Γ : τ → τ' along the component isomorphisms of `ofAppIso`:
components `(e a)⁻¹ ≫ Γ_a ≫ e' a`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-pointed-horizontal-composition-of-pointed-modifications. -/
def Modification.ofAppIso {τ τ' : StrongTrans F G} (Γ : Modification τ τ')
    {t t' : ∀ a, F.obj a ⟶ G.obj a} (e : ∀ a, τ.app a ≅ t a) (e' : ∀ a, τ'.app a ≅ t' a) :
    Modification (τ.ofAppIso t e) (τ'.ofAppIso t' e') where
  app a := (e a).inv ≫ Γ.app a ≫ (e' a).hom
  naturality f := by
    simp only [StrongTrans.ofAppIso, whiskerLeft_comp, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_hom_inv_assoc,
      naturality_assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc]

/-- The transport `τ.ofAppIso t e` is isomorphic to τ in `Bicat(A,B)`, through the invertible
modification with components `e a`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
def isoOfAppIso (τ : StrongTrans F G) (t : ∀ a, F.obj a ⟶ G.obj a) (e : ∀ a, τ.app a ≅ t a) :
    Iso (C := F ⟶ G) τ (τ.ofAppIso t e) :=
  isoMk (η := τ) (θ := τ.ofAppIso t e) e fun f => by
    simp only [ofAppIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeft_hom_inv_assoc]

end Pseudofunctor.StrongTrans

namespace PointedPseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B] {F G H : PointedPseudofunctor A B}

open Classical in
/-- The components of the pointed composite: (θ∘σ)′_a = I_{p_B} at a = p_A, θ_a∘σ_a otherwise.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
noncomputable def PointedTrans.pointedCompApp (σ : PointedTrans F G) (θ : PointedTrans G H)
    (a : A) : F.obj a ⟶ H.obj a :=
  if h : a = p[A] then eqToHom (by rw [h, F.map_pt, H.map_pt]) else σ.app a ≫ θ.app a

open Classical in
/-- The canonical isomorphism θ_a∘σ_a ≅ (θ∘σ)′_a: at p_A it is I∘I ≅ I (`eqToHomTransIso`, the
unitor), elsewhere the identity.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
noncomputable def PointedTrans.pointedCompIso (σ : PointedTrans F G) (θ : PointedTrans G H)
    (a : A) : σ.app a ≫ θ.app a ≅ σ.pointedCompApp θ a :=
  if h : a = p[A] then
    eqToIso (by subst h; rw [σ.app_pt, θ.app_pt]) ≪≫
      (eqToHomTransIso (by rw [h, F.map_pt, G.map_pt]) (by rw [h, G.map_pt, H.map_pt])).symm ≪≫
      eqToIso (by rw [PointedTrans.pointedCompApp, dif_pos h])
  else eqToIso (by rw [PointedTrans.pointedCompApp, dif_neg h])

/-- The pointed composition (θ∘σ)′ of pointed transformations σ : F → G, θ : G → H.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
noncomputable def PointedTrans.pointedComp (σ : PointedTrans F G) (θ : PointedTrans G H) :
    PointedTrans F H where
  toStrongTrans :=
    (σ.toStrongTrans.vcomp θ.toStrongTrans).ofAppIso _ (σ.pointedCompIso θ)
  app_pt := dif_pos rfl

/-- The canonical isomorphism θ∘σ ≅ (θ∘σ)′ in `Bicat(A,B)`: the invertible modification with
components `pointedCompIso` (the unitor I∘I ≅ I at p_A, identities elsewhere).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 252-253, prose.
Catalogue: qt-con-pointed-composition-of-pointed-transformations. -/
noncomputable def PointedTrans.compIsoPointedComp (σ : PointedTrans F G) (θ : PointedTrans G H) :
    Iso (C := F.toPseudofunctor ⟶ H.toPseudofunctor)
      (σ.toStrongTrans ≫ θ.toStrongTrans) (σ.pointedComp θ).toStrongTrans :=
  Pseudofunctor.StrongTrans.isoOfAppIso (σ.toStrongTrans.vcomp θ.toStrongTrans) _
    (σ.pointedCompIso θ)

/-- The pointed horizontal composite of pointed modifications Γ : σ → σ', Δ : θ → θ': the
horizontal composite `Γ ▷ θ ≫ σ' ◁ Δ` transported to the pointed composites.
The page (p. 253) prints no construction for modifications: after the displays that define
`(θ ∘ σ)′` for transformations, a single sentence says that modifications are handled in a
similar way. The components taken here,
`(e a)⁻¹ ≫ (Γ_a ▷ θ_a ≫ σ'_a ◁ Δ_a) ≫ e' a` with `e = σ.pointedCompIso θ` and
`e' = σ'.pointedCompIso θ'` (`Modification.ofAppIso`), are how "similar" is read here: a
convention of this library; no sentence of the source settles it.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-pointed-horizontal-composition-of-pointed-modifications. -/
noncomputable def PointedModification.pointedHComp {σ σ' : PointedTrans F G}
    {θ θ' : PointedTrans G H} (Γ : PointedModification σ σ') (Δ : PointedModification θ θ') :
    PointedModification (σ.pointedComp θ) (σ'.pointedComp θ') where
  toModification := (Pseudofunctor.StrongTrans.Modification.hcomp Γ.toModification
    Δ.toModification).ofAppIso (σ.pointedCompIso θ) (σ'.pointedCompIso θ')
  app_pt := by
    show (σ.pointedCompIso θ p[A]).inv ≫ (Γ.app p[A] ▷ θ.app p[A] ≫ σ'.app p[A] ◁ Δ.app p[A]) ≫
      (σ'.pointedCompIso θ' p[A]).hom = _
    simp only [PointedTrans.pointedCompIso, ↓reduceDIte, Γ.app_pt, Δ.app_pt, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, Iso.symm_inv,
      Iso.symm_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, eqToHom_trans]
    rfl

/-- The identity pointed modification of a pointed transformation: Mathlib's identity
modification, whose component at p_A is the identity 2-morphism.
The passage of the page (p. 253) prints no identity modification: this declaration is this
library's.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-pointed-horizontal-composition-of-pointed-modifications. -/
def PointedModification.id (σ : PointedTrans F G) : PointedModification σ σ where
  toModification := Pseudofunctor.StrongTrans.Modification.id σ.toStrongTrans
  app_pt := (eqToHom_refl _ _).symm

/-- Vertical composition of pointed modifications Γ : σ → θ, Δ : θ → κ: Mathlib's vertical
composite, components Γ_a ≫ Δ_a (pointed without correction, id ≫ id = id).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-pointed-horizontal-composition-of-pointed-modifications. -/
def PointedModification.vcomp {σ θ κ : PointedTrans F G} (Γ : PointedModification σ θ)
    (Δ : PointedModification θ κ) : PointedModification σ κ where
  toModification := Γ.toModification.vcomp Δ.toModification
  app_pt := by
    rw [Pseudofunctor.StrongTrans.Modification.vcomp_app, Γ.app_pt, Δ.app_pt, eqToHom_trans]

/-- The identity pointed transformation of a pointed homomorphism.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
def PointedTrans.id (F : PointedPseudofunctor A B) : PointedTrans F F where
  toStrongTrans := 𝟙 F.toPseudofunctor
  app_pt := rfl

/-- The associator of `Bicat∗(A,B)`: Mathlib's associator of `Bicat(A,B)` (components α) transported
along `compIsoPointedComp`, ((κ∘θ)′∘σ)′ ≅ (κ∘(θ∘σ)′)′.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
noncomputable def PointedTrans.pointedAssociator {I : PointedPseudofunctor A B}
    (σ : PointedTrans F G) (θ : PointedTrans G H) (κ : PointedTrans H I) :
    Iso (C := F.toPseudofunctor ⟶ I.toPseudofunctor)
      ((σ.pointedComp θ).pointedComp κ).toStrongTrans
      (σ.pointedComp (θ.pointedComp κ)).toStrongTrans :=
  (whiskerRightIso (c := I.toPseudofunctor) (σ.compIsoPointedComp θ) κ.toStrongTrans ≪≫
      (σ.pointedComp θ).compIsoPointedComp κ).symm ≪≫
    @associator (Pseudofunctor A B) _ F.toPseudofunctor G.toPseudofunctor H.toPseudofunctor
        I.toPseudofunctor σ.toStrongTrans θ.toStrongTrans κ.toStrongTrans ≪≫
      whiskerLeftIso (a := F.toPseudofunctor) (b := G.toPseudofunctor) σ.toStrongTrans
          (θ.compIsoPointedComp κ) ≪≫
        σ.compIsoPointedComp (θ.pointedComp κ)

/-- The left unitor of `Bicat∗(A,B)`: Mathlib's left unitor of `Bicat(A,B)` transported along
`compIsoPointedComp`, (σ∘I)′ ≅ σ.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
noncomputable def PointedTrans.pointedLeftUnitor (σ : PointedTrans F G) :
    Iso (C := F.toPseudofunctor ⟶ G.toPseudofunctor)
      ((PointedTrans.id F).pointedComp σ).toStrongTrans σ.toStrongTrans :=
  ((PointedTrans.id F).compIsoPointedComp σ).symm ≪≫
    @leftUnitor (Pseudofunctor A B) _ F.toPseudofunctor G.toPseudofunctor σ.toStrongTrans

/-- The right unitor of `Bicat∗(A,B)`: Mathlib's right unitor of `Bicat(A,B)` transported along
`compIsoPointedComp`, (I∘σ)′ ≅ σ.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
noncomputable def PointedTrans.pointedRightUnitor (σ : PointedTrans F G) :
    Iso (C := F.toPseudofunctor ⟶ G.toPseudofunctor)
      (σ.pointedComp (PointedTrans.id G)).toStrongTrans σ.toStrongTrans :=
  (σ.compIsoPointedComp (PointedTrans.id G)).symm ≪≫
    @rightUnitor (Pseudofunctor A B) _ F.toPseudofunctor G.toPseudofunctor σ.toStrongTrans

variable (A B) in
/-- The constant pointed homomorphism A → B at p_B (1-morphisms to I_{p_B}, 2-morphisms to its
identity), the basepoint of `Bicat∗(A,B)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
def const : PointedPseudofunctor A B where
  obj _ := p[B]
  map _ := 𝟙 p[B]
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 p[B])).symm
  map₂_associator _ _ _ := by
    simp only [Iso.symm_hom, unitors_inv_equal, whiskerRight_id, Iso.hom_inv_id_assoc,
      Iso.symm_inv, unitors_equal, whiskerLeft_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id]
  map₂_left_unitor _ := by
    simp only [Iso.symm_hom, unitors_inv_equal, Iso.refl_hom, whiskerRight_id, Category.id_comp,
      Iso.hom_inv_id, unitors_equal, Iso.inv_hom_id]
  map₂_right_unitor _ := by
    simp only [Iso.symm_hom, unitors_inv_equal, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id]
  map_pt := rfl

variable (A B) in
/-- `Bicat∗(A,B)`: a bicategory on the pointed homomorphisms A → B whose 1-morphisms are the
pointed transformations with pointed composition (θ∘σ)′, whose 2-morphisms are the pointed
modifications under vertical and pointed horizontal composition, and whose associator and unitors
are those of `Bicat(A,B)` transported along `compIsoPointedComp`; pointed by `const A B`.
This is a different object from the page's. The page (p. 253) asserts that these data form a
bicategory and prints nothing more about it. Here `PointedBicat A B` is a structure: a term of it
is a bicategory structure on the pointed homomorphisms whose 1-morphisms, 2-morphisms,
compositions, associator and unitors are the prescribed ones. No term is constructed in this
module, and that one exists for every `A` and `B` (as the page asserts) is not shown in this
library. The associator and the unitors (`pointedAssociator`, `pointedLeftUnitor`,
`pointedRightUnitor`) are not printed on the page: taking those of `Bicat(A,B)` carried along
`compIsoPointedComp` is a convention of this library; no sentence of the source settles it.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
structure PointedBicat where
  /-- The bicategory structure. -/
  str : Bicategory.{max u₁ w₂, max u₁ v₁ v₂ w₂} (PointedPseudofunctor A B)
  /-- 1-morphisms are pointed transformations. -/
  homEquiv : letI := str; ∀ F G : PointedPseudofunctor A B, (F ⟶ G) ≃ PointedTrans F G
  /-- Identities are identity transformations. -/
  homEquiv_id : letI := str; ∀ F, homEquiv F F (𝟙 F) = PointedTrans.id F
  /-- Composition is pointed composition. -/
  homEquiv_comp : letI := str; ∀ {F G H} (σ : F ⟶ G) (θ : G ⟶ H),
    homEquiv F H (σ ≫ θ) = (homEquiv F G σ).pointedComp (homEquiv G H θ)
  /-- 2-morphisms are pointed modifications. -/
  hom₂Equiv : letI := str; ∀ {F G} (σ θ : F ⟶ G),
    (σ ⟶ θ) ≃ PointedModification (homEquiv F G σ) (homEquiv F G θ)
  /-- Vertical composition is that of pointed modifications. -/
  hom₂Equiv_comp : letI := str; ∀ {F G} {σ θ κ : F ⟶ G} (Γ : σ ⟶ θ) (Δ : θ ⟶ κ),
    hom₂Equiv σ κ (Γ ≫ Δ) = (hom₂Equiv σ θ Γ).vcomp (hom₂Equiv θ κ Δ)
  /-- Horizontal composition is pointed horizontal composition. -/
  hom₂Equiv_hcomp : letI := str; ∀ {F G H} {σ σ' : F ⟶ G} {θ θ' : G ⟶ H} (Γ : σ ⟶ σ')
    (Δ : θ ⟶ θ'), hom₂Equiv (σ ≫ θ) (σ' ≫ θ') (Γ ▷ θ ≫ σ' ◁ Δ) ≍
      (hom₂Equiv σ σ' Γ).pointedHComp (hom₂Equiv θ θ' Δ)
  /-- The associator is that of `Bicat(A,B)` transported (`PointedTrans.pointedAssociator`). -/
  hom₂Equiv_associator : letI := str; ∀ {F G H I} (σ : F ⟶ G) (θ : G ⟶ H) (κ : H ⟶ I),
    (hom₂Equiv _ _ (α_ σ θ κ).hom).toModification ≍
      (PointedTrans.pointedAssociator (homEquiv F G σ) (homEquiv G H θ) (homEquiv H I κ)).hom.as
  /-- The left unitor is that of `Bicat(A,B)` transported (`PointedTrans.pointedLeftUnitor`). -/
  hom₂Equiv_leftUnitor : letI := str; ∀ {F G} (σ : F ⟶ G),
    (hom₂Equiv _ _ (λ_ σ).hom).toModification ≍
      (PointedTrans.pointedLeftUnitor (homEquiv F G σ)).hom.as
  /-- The right unitor is that of `Bicat(A,B)` transported (`PointedTrans.pointedRightUnitor`). -/
  hom₂Equiv_rightUnitor : letI := str; ∀ {F G} (σ : F ⟶ G),
    (hom₂Equiv _ _ (ρ_ σ).hom).toModification ≍
      (PointedTrans.pointedRightUnitor (homEquiv F G σ)).hom.as

/-- `Bicat∗(A,B)` is pointed by the constant homomorphism at p_B.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 253, prose.
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
abbrev PointedBicat.pointed (S : PointedBicat A B) : @Bicategory.Pointed _ S.str :=
  @Bicategory.Pointed.mk _ S.str (const A B)

end PointedPseudofunctor

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The adjunction h• ⊣ h of an adjoint equivalence `e` (h = `e.hom`, h• = `e.inv`): unit
`e.counit.inv`, counit e_h = `e.unit.inv`. Reversing an edge is its `Adjunction.homEquiv₂.symm`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §C.1, p. 271.
Catalogue: qt-con-reversing-an-edge-of-a-2-morphism-via-an-adjoint-equivalence. -/
def Equivalence.invAdjunction {d b : B} (e : d ≌ b) : e.inv ⊣ e.hom where
  unit := e.counit.inv
  counit := e.unit.inv
  left_triangle := by
    rw [← rightZigzagIso_inv, e.right_triangle]
    simp only [Iso.trans_inv, Iso.symm_inv]
  right_triangle := by
    rw [← leftZigzagIso_inv, e.left_triangle]
    simp only [Iso.trans_inv, Iso.symm_inv]

/-- Reversing an edge: for an adjoint equivalence `e` with `e.hom = h : d → b`, `e.inv = h•` and
α : j ⇒ h∘g∘f, the 2-morphism α₁ = (r(g)∘f)(e_h∘g∘f)(h•∘α) : h•∘j ⇒ g∘f, e_h = `e.unit.inv`.
It agrees with `e.invAdjunction.homEquiv₂.symm (α ≫ (α_ f g e.hom).inv)`, as proved elsewhere
in this library.
The page (p. 271) gives α₁ by a formula and by a diagram. On the page the letter `r` carries a
small mark above it, in the formula and in the diagram, and the page does not say what the
marked `r(g)` is. In the diagram it fills the region between `g` followed by `1_D` and `g`.
It is read here as the unitor 2-cell `1_D ∘ g ⇒ g`, which is `(ρ_ g).hom` in Mathlib's order of
composition; the source and the target of `α₁` leave no other unitor.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §C.1, p. 271.
Catalogue: qt-con-reversing-an-edge-of-a-2-morphism-via-an-adjoint-equivalence. -/
def Equivalence.reverseEdge {a b c d : B} (e : d ≌ b) {f : a ⟶ c} {g : c ⟶ d} {j : a ⟶ b}
    (α : j ⟶ f ≫ g ≫ e.hom) : j ≫ e.inv ⟶ f ≫ g :=
  α ▷ e.inv ≫ (α_ f (g ≫ e.hom) e.inv).hom ≫ f ◁ (α_ g e.hom e.inv).hom ≫
    f ◁ g ◁ e.unit.inv ≫ f ◁ (ρ_ g).hom

/-- The center Z(X) = B(I_X, I_X) of an object: the 2-endomorphisms of the identity 1-morphism.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 257, prose.
Catalogue: qt-def-center-of-an-object-in-a-bicategory. -/
abbrev center (X : B) : Type w := End (𝟙 X)

/-- Z(X) is a commutative monoid under vertical composition (Eckmann–Hilton: interchange of the
vertical and horizontal compositions on I_X, with λ_{I_X} = ρ_{I_X}).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 257, prose.
Catalogue: qt-def-center-of-an-object-in-a-bicategory. -/
instance (X : B) : CommMonoid (center X) where
  mul_comm η θ := by
    have h := whisker_exchange θ η
    simp only [id_whiskerLeft, whiskerRight_id, ← unitors_equal, ← unitors_inv_equal,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left,
      Iso.cancel_iso_inv_right_assoc] at h
    exact h.symm

end Bicategory

end CategoryTheory
