/-
A comparison of tensor products twists to one with unit cells.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.HomomorphismSides
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# Twisting a comparison of tensor products

Let `F` be a pseudofunctor between monoidal bicategories with an equivalence `χ` of tensor
products and an equivalence `ι` of units. Composing `χ` with an autoequivalence of `F` in either
variable gives a comparison with natural cells `γ` and `δ`.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.exists_twist_unitCells`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}

/-- The image of an equivalence is an equivalence. -/
theorem isEquivalence_map {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] (P : A ⥤ᵖ B)
    {a b : A} {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence (P.map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨P.map g, ⟨(P.mapId a).symm ≪≫ P.map₂Iso η ≪≫ P.mapComp f g⟩,
    ⟨(P.mapComp g f).symm ≪≫ P.map₂Iso ε ≪≫ P.mapId b⟩⟩

/-- A pair of equivalences is an equivalence. -/
theorem isEquivalence_prod {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {a a' : A}
    {b b' : B} {f : a ⟶ a'} {g : b ⟶ b'} (hf : Bicategory.IsEquivalence f)
    (hg : Bicategory.IsEquivalence g) :
    Bicategory.IsEquivalence (f ×ₘ g : (a, b) ⟶ (a', b')) := by
  obtain ⟨f', ⟨u⟩, ⟨c⟩⟩ := hf
  obtain ⟨g', ⟨u'⟩, ⟨c'⟩⟩ := hg
  exact ⟨f' ×ₘ g', ⟨Iso.prod u u'⟩, ⟨Iso.prod c c'⟩⟩

namespace TensorUnit

/-- The squares of the left unitor satisfy the modification law for a square. -/
theorem _root_.CategoryTheory.TensorUnit.lNat_squareComm (U : TensorUnit S) {A A₂ A' A₂' : M}
    {f : A ⟶ A'} {f₂ : A₂ ⟶ A₂'}
    {x : A ⟶ A₂} {x' : A' ⟶ A₂'} (σ : f ≫ x' ≅ x ≫ f₂) :
    SquareComm (pasteNat (S.tensorNat (idNat (𝟙 U.unit)) σ) (U.lNat f₂))
      (pasteNat (U.lNat f) σ) (U.lNat x).hom (U.lNat x').hom := by
  have h := SquareComm.transpose _ _ _ _ _ _
    (U.leftUnitor.hom.naturality_cube (p := f) (x' := x') (x := x) (q := f₂) σ)
  have e : (Bicategory.Prod.sectR U.unit M).toPseudofunctor.mapSquare σ =
      Iso.prod (idNat (𝟙 U.unit)) σ := by
    refine Iso.ext (Prod.ext ?_ ?_) <;>
      simp [Pseudofunctor.mapSquare, idNat, Bicategory.Prod.sectR, unitors_inv_equal]
  rw [Pseudofunctor.mapSquare_comp, e, id_mapSquare] at h
  exact h

/-- The squares of the right unitor satisfy the modification law for a square. -/
theorem _root_.CategoryTheory.TensorUnit.rNat_squareComm (U : TensorUnit S) {A A₂ A' A₂' : M}
    {f : A ⟶ A'} {f₂ : A₂ ⟶ A₂'}
    {x : A ⟶ A₂} {x' : A' ⟶ A₂'} (σ : f ≫ x' ≅ x ≫ f₂) :
    SquareComm (pasteNat (S.tensorNat σ (idNat (𝟙 U.unit))) (U.rNat f₂))
      (pasteNat (U.rNat f) σ) (U.rNat x).hom (U.rNat x').hom := by
  have h := SquareComm.transpose _ _ _ _ _ _
    (U.rightUnitor.hom.naturality_cube (p := f) (x' := x') (x := x) (q := f₂) σ)
  have e : (Bicategory.Prod.sectL M U.unit).toPseudofunctor.mapSquare σ =
      Iso.prod σ (idNat (𝟙 U.unit)) := by
    refine Iso.ext (Prod.ext ?_ ?_) <;>
      simp [Pseudofunctor.mapSquare, idNat, Bicategory.Prod.sectL, unitors_equal, unitors_inv_equal]
  rw [Pseudofunctor.mapSquare_comp, e, id_mapSquare] at h
  exact h

end TensorUnit

namespace TensorComparison

open Pseudofunctor StrongTrans

variable (F : M ⥤ᵖ M')

/-- A transformation beside identities, on the left. -/
def pairFst (σ : F ⟶ F) : F.prod F ⟶ F.prod F where
  app X := (σ.app X.1 ×ₘ 𝟙 (F.obj X.2) : (F.obj X.1, F.obj X.2) ⟶ (F.obj X.1, F.obj X.2))
  naturality f := Iso.prod (σ.naturality f.1) (idNat (F.map f.2))
  naturality_naturality η := Prod.ext (σ.naturality_naturality η.1)
    (by dsimp [Pseudofunctor.prod, idNat]; simp)
  naturality_id X := Prod.ext (σ.naturality_id X.1)
    (by dsimp [Pseudofunctor.prod, idNat]; simp)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1)
    (by dsimp [Pseudofunctor.prod, idNat]; simp)

/-- A transformation beside identities, on the right. -/
def pairSnd (σ : F ⟶ F) : F.prod F ⟶ F.prod F where
  app X := (𝟙 (F.obj X.1) ×ₘ σ.app X.2 : (F.obj X.1, F.obj X.2) ⟶ (F.obj X.1, F.obj X.2))
  naturality f := Iso.prod (idNat (F.map f.1)) (σ.naturality f.2)
  naturality_naturality η := Prod.ext (by dsimp [Pseudofunctor.prod, idNat]; simp)
    (σ.naturality_naturality η.2)
  naturality_id X := Prod.ext (by dsimp [Pseudofunctor.prod, idNat]; simp)
    (σ.naturality_id X.2)
  naturality_comp f g := Prod.ext (by dsimp [Pseudofunctor.prod, idNat]; simp)
    (σ.naturality_comp f.2 g.2)

variable {F} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F) (σ : F ⟶ F)

/-- The comparison composed with a transformation in the first variable. -/
def twistFst : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F :=
  postWhisker (pairFst F σ) S'.tensor ≫ χ

/-- The comparison composed with a transformation in the second variable. -/
def twistSnd : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F :=
  postWhisker (pairSnd F σ) S'.tensor ≫ χ

theorem twistFst_χNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    χNat (twistFst χ σ) f g =
      pasteNat (S'.tensorNat (σ.naturality f) (idNat (F.map g))) (χNat χ f g) := rfl

theorem twistSnd_χNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    χNat (twistSnd χ σ) f g =
      pasteNat (S'.tensorNat (idNat (F.map f)) (σ.naturality g)) (χNat χ f g) := rfl

/-- The square of a 1-morphism out of the unit at the identity of the unit. -/
abbrev unitSquare (x : U'.unit ⟶ F.obj U.unit) :
    𝟙 U'.unit ≫ x ≅ x ≫ F.map (𝟙 U.unit) :=
  λ_ x ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x (F.mapId U.unit).symm

/-- Every 2-morphism commutes with the squares at the identities. -/
theorem unitSquare_squareComm {x y : U'.unit ⟶ F.obj U.unit} (e : x ⟶ y) :
    SquareComm (unitSquare x) (unitSquare y) e e := by
  simp [SquareComm, unitSquare, whisker_exchange]

/-- The square at the identity of a composite with a component. -/
theorem unitSquare_comp (x : U'.unit ⟶ F.obj U.unit) :
    pasteNat (unitSquare x) (σ.naturality (𝟙 U.unit)) = unitSquare (x ≫ σ.app U.unit) := by
  have h : (σ.naturality (𝟙 U.unit)).hom = ((F.mapId U.unit).hom ▷ σ.app U.unit ≫
      (λ_ _).hom ≫ (ρ_ _).inv) ≫ σ.app U.unit ◁ (F.mapId U.unit).inv := by
    rw [← cancel_mono (σ.app U.unit ◁ (F.mapId U.unit).hom), σ.naturality_id]
    simp
  ext
  simp [pasteNat, unitSquare, h]

variable (ι : U'.unit ⟶ F.obj U.unit)

/-- The components of a unitor of a monoidal bicategory are equivalences. -/
theorem isEquivalence_app {A : Type*} [Bicategory A] {G H : A ⥤ᵖ M'}
    (e : Bicategory.Equivalence G H)
    (a : A) : Bicategory.IsEquivalence (e.hom.app a) ∧ Bicategory.IsEquivalence (e.inv.app a) :=
  let u : 𝟙 (G.obj a) ≅ e.hom.app a ≫ e.inv.app a :=
    { hom := e.unit.hom.as.app a
      inv := e.unit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) e.unit.inv_hom_id }
  let c : e.inv.app a ≫ e.hom.app a ≅ 𝟙 (H.obj a) :=
    { hom := e.counit.hom.as.app a
      inv := e.counit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) e.counit.inv_hom_id }
  ⟨⟨_, ⟨u⟩, ⟨c⟩⟩, ⟨_, ⟨c.symm⟩, ⟨u.symm⟩⟩⟩

/-- An inverse of a transformation whose components are equivalences. -/
theorem exists_inverse (τ : F ⟶ F) (hτ : ∀ A, Bicategory.IsEquivalence (τ.app A)) :
    ∃ σ : F ⟶ F, (∀ A, Bicategory.IsEquivalence (σ.app A)) ∧
      Nonempty (𝟙 F ≅ τ ≫ σ) ∧ Nonempty (σ ≫ τ ≅ 𝟙 F) := by
  obtain ⟨σ, ⟨u⟩, ⟨c⟩⟩ := isEquivalence_of_app τ hτ
  let e : Bicategory.Equivalence F F := Bicategory.Equivalence.mkOfAdjointifyCounit u c
  exact ⟨σ, fun A => (isEquivalence_app e A).2, ⟨u⟩, ⟨c⟩⟩

theorem twistFst_app_isEquivalence (hχ : ∀ X, Bicategory.IsEquivalence (χ.app X))
    (hσ : ∀ A, Bicategory.IsEquivalence (σ.app A)) (X : M × M) :
    Bicategory.IsEquivalence ((twistFst χ σ).app X) :=
  (isEquivalence_map S'.tensor
    (isEquivalence_prod (hσ X.1) (isEquivalence_id (F.obj X.2)))).comp (hχ X)

theorem twistSnd_app_isEquivalence (hχ : ∀ X, Bicategory.IsEquivalence (χ.app X))
    (hσ : ∀ A, Bicategory.IsEquivalence (σ.app A)) (X : M × M) :
    Bicategory.IsEquivalence ((twistSnd χ σ).app X) :=
  (isEquivalence_map S'.tensor
    (isEquivalence_prod (isEquivalence_id (F.obj X.1)) (hσ X.2))).comp (hχ X)

set_option maxHeartbeats 800000 in
/-- **Twisting in the second variable gives left unit cells.** -/
theorem exists_leftTwist (hχ : ∀ X, Bicategory.IsEquivalence (χ.app X))
    (hι : Bicategory.IsEquivalence ι) :
    ∃ σ : F ⟶ F, (∀ A, Bicategory.IsEquivalence (σ.app A)) ∧
      ∃ γ : ∀ A, LeftUnitCell (twistSnd χ σ) ι A,
        LeftUnitCellNatural (twistSnd χ σ) ι γ := by
  let τ : F ⟶ F :=
    sourceCompId (preWhisker F U'.leftUnitor.inv) ≫ leftUnitSide (U := U) ι χ
  have hτ (A : M) : Bicategory.IsEquivalence (τ.app A) :=
    (isEquivalence_app U'.leftUnitor (F.obj A)).2.comp
      ((isEquivalence_map S'.tensor
        (isEquivalence_prod hι (isEquivalence_id (F.obj A)))).comp ((hχ (U.unit, A)).comp
          (isEquivalence_map F (isEquivalence_app U.leftUnitor A).1)))
  obtain ⟨σ, hσ, -, ⟨c⟩⟩ := exists_inverse τ hτ
  refine ⟨σ, hσ, ?_⟩
  let cA (A : M) : σ.app A ≫ U'.leftUnitor.inv.app (F.obj A) ≫
      S'.tensorHom ι (𝟙 (F.obj A)) ≫ χApp χ U.unit A ≫ F.map (U.lApp A) ≅ 𝟙 (F.obj A) :=
    { hom := c.hom.as.app A
      inv := c.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) c.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) c.inv_hom_id }
  have cA_natural {A A' : M} (f : A ⟶ A') : SquareComm
      (pasteNat (σ.naturality f) (pasteNat (U'.leftUnitor.inv.naturality (F.map f))
        ((leftUnitSide (U := U) ι χ).naturality f))) (idNat (F.map f))
      (cA A).hom (cA A').hom := c.hom.as.naturality f
  let uA (A : M) : U'.lApp (F.obj A) ≫ U'.leftUnitor.inv.app (F.obj A) ≅
      𝟙 (S'.tensorObj U'.unit (F.obj A)) :=
    { hom := U'.leftUnitor.unit.inv.as.app (F.obj A)
      inv := U'.leftUnitor.unit.hom.as.app (F.obj A)
      hom_inv_id := congrArg (fun m => m.as.app (F.obj A)) U'.leftUnitor.unit.inv_hom_id
      inv_hom_id := congrArg (fun m => m.as.app (F.obj A)) U'.leftUnitor.unit.hom_inv_id }
  have uA_natural {A A' : M} (f : A ⟶ A') : SquareComm
      (pasteNat (U'.lNat (F.map f)) (U'.leftUnitor.inv.naturality (F.map f)))
      (idNat (S'.tensorHom (𝟙 U'.unit) (F.map f))) (uA A).hom (uA A').hom :=
    U'.leftUnitor.unit.inv.as.naturality (F.map f)
  let e (A : M) : S'.tensorHom ι (𝟙 (F.obj A)) ≫
      (S'.tensorHom (𝟙 (F.obj U.unit)) (σ.app A) ≫ χApp χ U.unit A) ≫ F.map (U.lApp A) ≅
      U'.lApp (F.obj A) :=
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫
      S'.tensorHomIso (ρ_ ι ≪≫ (λ_ ι).symm) (λ_ (σ.app A) ≪≫ (ρ_ (σ.app A)).symm) ≪≫
      (tensorator S'.tensor _ _ _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (uA A).symm _ ≪≫
      α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (U'.lNat (σ.app A)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (cA A) ≪≫ ρ_ _
  refine ⟨fun A => (e A).symm, fun {A A'} f => SquareComm.inv (e A) (e A') ?_⟩
  simp only [e, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom,
    Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  repeat' first
    | exact cA_natural f
    | exact SquareComm.inv _ _ (uA_natural f)
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.leftUnitor_hom _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.rightUnitor_inv _
    | exact S'.tensorator_squareComm _ _ _ _
    | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
    | exact U'.lNat_squareComm _
    | apply TensorAssociator.tensorNat_squareComm
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

set_option maxHeartbeats 800000 in
/-- **Twisting in the first variable gives right unit cells and keeps left ones.** -/
theorem exists_rightTwist (θ : U.lApp U.unit ≅ U.rApp U.unit)
    (θ' : U'.lApp U'.unit ≅ U'.rApp U'.unit) (hχ : ∀ X, Bicategory.IsEquivalence (χ.app X))
    (hι : Bicategory.IsEquivalence ι) (γ : ∀ A, LeftUnitCell χ ι A)
    (hγ : LeftUnitCellNatural χ ι γ) :
    ∃ σ : F ⟶ F, (∀ A, Bicategory.IsEquivalence (σ.app A)) ∧
      ∃ γ' : ∀ A, LeftUnitCell (twistFst χ σ) ι A,
        LeftUnitCellNatural (twistFst χ σ) ι γ' ∧
      ∃ δ : ∀ A, RightUnitCell (twistFst χ σ) ι A,
        RightUnitCellNatural (twistFst χ σ) ι δ := by
  let τ : F ⟶ F :=
    sourceCompId (preWhisker F U'.rightUnitor.inv) ≫ rightUnitSide (U := U) ι χ
  have hτ (A : M) : Bicategory.IsEquivalence (τ.app A) :=
    (isEquivalence_app U'.rightUnitor (F.obj A)).2.comp
      ((isEquivalence_map S'.tensor
        (isEquivalence_prod (isEquivalence_id (F.obj A)) hι)).comp ((hχ (A, U.unit)).comp
          (isEquivalence_map F (isEquivalence_app U.rightUnitor A).1)))
  obtain ⟨σ, hσ, ⟨u⟩, ⟨c⟩⟩ := exists_inverse τ hτ
  refine ⟨σ, hσ, ?_⟩
  let cA (A : M) : σ.app A ≫ U'.rightUnitor.inv.app (F.obj A) ≫
      S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit ≫ F.map (U.rApp A) ≅ 𝟙 (F.obj A) :=
    { hom := c.hom.as.app A
      inv := c.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) c.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) c.inv_hom_id }
  have cA_natural {A A' : M} (f : A ⟶ A') : SquareComm
      (pasteNat (σ.naturality f) (pasteNat (U'.rightUnitor.inv.naturality (F.map f))
        ((rightUnitSide (U := U) ι χ).naturality f))) (idNat (F.map f))
      (cA A).hom (cA A').hom := c.hom.as.naturality f
  have uA_natural {A A' : M} (f : A ⟶ A') : SquareComm
      (pasteNat (U'.rNat (F.map f)) (U'.rightUnitor.inv.naturality (F.map f)))
      (idNat (S'.tensorHom (F.map f) (𝟙 U'.unit)))
      (U'.rUnitIso (F.obj A)).hom (U'.rUnitIso (F.obj A')).hom :=
    U'.rightUnitor.unit.inv.as.naturality (F.map f)
  let uR : 𝟙 (F.obj U.unit) ≅ τ.app U.unit ≫ σ.app U.unit :=
    { hom := u.hom.as.app U.unit
      inv := u.inv.as.app U.unit
      hom_inv_id := congrArg (fun m => m.as.app U.unit) u.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app U.unit) u.inv_hom_id }
  -- `ι` is fixed by `τ`
  let ιr : ι ≫ τ.app U.unit ≅ ι :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (U'.rightUnitor.inv.naturality ι) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫
      S'.tensorHomIso (ρ_ ι ≪≫ (λ_ ι).symm) (λ_ ι ≪≫ (ρ_ ι).symm) ≪≫
      (tensorator S'.tensor _ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (F.map₂Iso θ.symm)) ≪≫
        (γ U.unit).symm) ≪≫ U'.lNat ι ≪≫ whiskerRightIso θ' ι) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (U'.rCounitIso U'.unit) ι ≪≫ λ_ ι
  let ισ : ι ≫ σ.app U.unit ≅ ι :=
    whiskerRightIso ιr.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ι uR.symm ≪≫ ρ_ ι
  have ισ_natural : SquareComm
      (pasteNat (unitSquare ι) (σ.naturality (𝟙 U.unit))) (unitSquare ι) ισ.hom ισ.hom :=
    unitSquare_comp σ ι ▸ unitSquare_squareComm ισ.hom
  let eγ (A : M) : S'.tensorHom ι (𝟙 (F.obj A)) ≫
      (S'.tensorHom (σ.app U.unit) (𝟙 (F.obj A)) ≫ χApp χ U.unit A) ≫ F.map (U.lApp A) ≅
      U'.lApp (F.obj A) :=
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso ισ (λ_ _)) _ ≪≫
    (γ A).symm
  let eδ (A : M) : S'.tensorHom (𝟙 (F.obj A)) ι ≫
      (S'.tensorHom (σ.app A) (𝟙 (F.obj U.unit)) ≫ χApp χ A U.unit) ≫ F.map (U.rApp A) ≅
      U'.rApp (F.obj A) :=
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫
      S'.tensorHomIso (λ_ (σ.app A) ≪≫ (ρ_ (σ.app A)).symm) (ρ_ ι ≪≫ (λ_ ι).symm) ≪≫
      (tensorator S'.tensor _ _ _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫
      whiskerRightIso (U'.rUnitIso (F.obj A)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (U'.rNat (σ.app A)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (cA A) ≪≫ ρ_ _
  refine ⟨fun A => (eγ A).symm, fun {A A'} f => SquareComm.inv (eγ A) (eγ A') ?_, eδ,
    fun {A A'} f => ?_⟩
  · simp only [eγ, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.prod_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact ισ_natural
      | exact SquareComm.inv _ _ (hγ f)
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact S'.tensorator_squareComm _ _ _ _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight
  · change SquareComm _ (U'.rNat (F.map f)) (eδ A).hom (eδ A').hom
    simp only [eδ, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.prod_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
    repeat' first
      | exact cA_natural f
      | exact SquareComm.inv _ _ (uA_natural f)
      | apply SquareComm.comp
      | exact SquareComm.associator_hom _ _ _
      | exact SquareComm.associator_inv _ _ _
      | exact SquareComm.leftUnitor_hom _
      | exact SquareComm.leftUnitor_inv _
      | exact SquareComm.rightUnitor_hom _
      | exact SquareComm.rightUnitor_inv _
      | exact S'.tensorator_squareComm _ _ _ _
      | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
      | exact U'.rNat_squareComm _
      | apply TensorAssociator.tensorNat_squareComm
      | apply SquareComm.whiskerLeft
      | apply SquareComm.whiskerRight

/-- **An equivalence of tensor products twists to one with unit cells.** -/
theorem exists_twist_unitCells {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (χ₀ : (F.prod F).comp MB'.tensor ⟶ MB.tensor.comp F)
    (hχ : ∀ X, Bicategory.IsEquivalence (χ₀.app X))
    {ι : MB'.tensorUnit.unit ⟶ F.obj MB.tensorUnit.unit} (hι : Bicategory.IsEquivalence ι) :
    ∃ χ : (F.prod F).comp MB'.tensor ⟶ MB.tensor.comp F,
      (∀ X, Bicategory.IsEquivalence (χ.app X)) ∧
      ∃ γ : ∀ A, LeftUnitCell χ ι A, LeftUnitCellNatural χ ι γ ∧
        ∃ δ : ∀ A, RightUnitCell χ ι A, RightUnitCellNatural χ ι δ := by
  obtain ⟨θ⟩ := HigherFusion.nonempty_unitorsIso MB
  obtain ⟨θ'⟩ := HigherFusion.nonempty_unitorsIso MB'
  obtain ⟨σ₂, hσ₂, γ₁, hγ₁⟩ := exists_leftTwist (U := MB.tensorUnit) χ₀ ι hχ hι
  have hχ₁ := twistSnd_app_isEquivalence χ₀ σ₂ hχ hσ₂
  obtain ⟨σ₁, hσ₁, γ, hγ, δ, hδ⟩ := exists_rightTwist (twistSnd χ₀ σ₂) ι θ θ' hχ₁ hι γ₁ hγ₁
  exact ⟨twistFst (twistSnd χ₀ σ₂) σ₁, twistFst_app_isEquivalence _ σ₁ hχ₁ hσ₁, γ, hγ, δ, hδ⟩

end TensorComparison

end CategoryTheory.Bicategory

end
