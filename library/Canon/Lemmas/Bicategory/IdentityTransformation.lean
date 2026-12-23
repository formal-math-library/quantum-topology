/-
The identity monoidal transformation data of a monoidal homomorphism satisfy the axioms of a
monoidal transformation, over arbitrary monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.Lemmas.Bicategory.SymBicatGeneral
import Canon.Lemmas.Bicategory.TensorUnitCells

/-!
# The identity transformation is a monoidal transformation

For monoidal homomorphism data `H : M → M′` between arbitrary bicategories with tensor,
associator and unit data, the identity transformation data `SymBicatGeneral.idMTD H` satisfy
the axioms (MBTA1), (MBTA2) and (MBTA3): `SymBicatGeneral.isMonoidalTransformation_idMTD`.

The cells of these axioms at identity 1-cells are *unit cells*: naturality squares of the
unitors and of the associator at identities (`lNat_id`, `rNat_id`, `assocNat_id_reduces`) and
tensors of unitor squares (`tensorNat_unitor`, `tensorNat_unitor_symm`,
`tensorator_rightUnitor`, `tensorator_leftUnitor`, `tensorNat_reduces`, `tensorIso3_reduces`),
all computed from the unit comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` of the tensor. The axioms then reduce to
identities between pastings of arbitrary cells of a bicategory (`core_id_mbta1`,
`core_id_mbta2`, `core_id_mbta3`), proved by the interchange law, a triangle identity of the
associator and coherence. For (MBTA1) the unit cells are removed by the reduction of
`Canon.Lemmas.Bicategory.UnitReduction`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

section UnitCells

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The tensorator against identities on the right is the right unitor, up to the unit
comparison of the tensor. -/
theorem tensorator_rightUnitor {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b')
    (e₁ : f ≫ 𝟙 a' ≅ f) (e₂ : g ≫ 𝟙 b' ≅ g) (h₁ : e₁.hom = (ρ_ f).hom)
    (h₂ : e₂.hom = (ρ_ g).hom) :
    (tensorator S.tensor f (𝟙 a') g (𝟙 b')).hom ≫ (S.tensorHomIso e₁ e₂).hom =
      S.tensorHom f g ◁ (S.tensorIdIso a' b').hom ≫ (ρ_ _).hom := by
  have h : (S.tensorHomIso e₁ e₂).hom = S.tensor.map₂ (ρ_ (f ×ₘ g)).hom :=
    congrArg S.tensor.map₂ (Prod.ext h₁ h₂)
  rw [h]
  exact (by simp :
    (S.tensor.mapComp (f ×ₘ g) (𝟙 (a', b'))).inv ≫ S.tensor.map₂ (ρ_ (f ×ₘ g)).hom =
      S.tensor.map (f ×ₘ g) ◁ (S.tensor.mapId (a', b')).hom ≫ (ρ_ _).hom)

/-- The tensorator against identities on the left is the left unitor, up to the unit
comparison of the tensor. -/
theorem tensorator_leftUnitor {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b')
    (e₁ : 𝟙 a ≫ f ≅ f) (e₂ : 𝟙 b ≫ g ≅ g) (h₁ : e₁.hom = (λ_ f).hom)
    (h₂ : e₂.hom = (λ_ g).hom) :
    (tensorator S.tensor (𝟙 a) f (𝟙 b) g).hom ≫ (S.tensorHomIso e₁ e₂).hom =
      (S.tensorIdIso a b).hom ▷ S.tensorHom f g ≫ (λ_ _).hom := by
  have h : (S.tensorHomIso e₁ e₂).hom = S.tensor.map₂ (λ_ (f ×ₘ g)).hom :=
    congrArg S.tensor.map₂ (Prod.ext h₁ h₂)
  rw [h]
  exact (by simp :
    (S.tensor.mapComp (𝟙 (a, b)) (f ×ₘ g)).inv ≫ S.tensor.map₂ (λ_ (f ×ₘ g)).hom =
      (S.tensor.mapId (a, b)).hom ▷ S.tensor.map (f ×ₘ g) ≫ (λ_ _).hom)

/-- The tensor of two unitor squares is the unitor square, up to the unit comparisons. -/
theorem tensorNat_unitor {a a' b b' : M} (u : a ⟶ a') (v : b ⟶ b')
    (σ : u ≫ 𝟙 a' ≅ 𝟙 a ≫ u) (τ : v ≫ 𝟙 b' ≅ 𝟙 b ≫ v)
    (hσ : σ.hom = (ρ_ u).hom ≫ (λ_ u).inv) (hτ : τ.hom = (ρ_ v).hom ≫ (λ_ v).inv) :
    (S.tensorNat σ τ).hom = S.tensorHom u v ◁ (S.tensorIdIso a' b').hom ≫ (ρ_ _).hom ≫
      (λ_ _).inv ≫ (S.tensorIdIso a b).inv ▷ S.tensorHom u v := by
  simp only [TensorAssociator.tensorNat, Iso.trans_hom]
  exact SymBicatId.core_tensorNat S.tensor (u ×ₘ v) _ (Prod.ext hσ hτ)

/-- The image of an inverse unitor square under a pseudofunctor, through its composition
constraints, is the inverse unitor square conjugated by the unit constraints. -/
theorem core_tensorNat_symm {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b : C}
    (p : a ⟶ b) (θ : 𝟙 a ≫ p ⟶ p ≫ 𝟙 b) (hθ : θ = (λ_ p).hom ≫ (ρ_ p).inv) :
    (T.mapComp (𝟙 a) p).inv ≫ T.map₂ θ ≫ (T.mapComp p (𝟙 b)).hom =
      (T.mapId a).hom ▷ T.map p ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ T.map p ◁ (T.mapId b).inv := by
  subst hθ
  have h : T.map₂ (ρ_ p).inv ≫ (T.mapComp p (𝟙 b)).hom =
      (ρ_ (T.map p)).inv ≫ T.map p ◁ (T.mapId b).inv := by
    rw [Pseudofunctor.mapComp_id_right_hom, ← T.map₂_comp_assoc, Iso.inv_hom_id, T.map₂_id,
      Category.id_comp]
  simp [h]

/-- The tensor of two inverse unitor squares is the inverse unitor square, up to the unit
comparisons. -/
theorem tensorNat_unitor_symm {a a' b b' : M} (x : a ⟶ a') (y : b ⟶ b')
    (σ : 𝟙 a ≫ x ≅ x ≫ 𝟙 a') (τ : 𝟙 b ≫ y ≅ y ≫ 𝟙 b')
    (hσ : σ.hom = (λ_ x).hom ≫ (ρ_ x).inv) (hτ : τ.hom = (λ_ y).hom ≫ (ρ_ y).inv) :
    (S.tensorNat σ τ).hom = (S.tensorIdIso a b).hom ▷ S.tensorHom x y ≫ (λ_ _).hom ≫
      (ρ_ _).inv ≫ S.tensorHom x y ◁ (S.tensorIdIso a' b').inv := by
  simp only [TensorAssociator.tensorNat, Iso.trans_hom]
  exact core_tensorNat_symm S.tensor (x ×ₘ y) _ (Prod.ext hσ hτ)

end UnitCells

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'}

/-- The naturality square of the left unitor at an identity. -/
theorem lNat_id (X : M) :
    (U.lNat (𝟙 X)).hom = (S.tensorIdIso U.unit X).hom ▷ U.lApp X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  show (U.leftUnitor.hom.naturality (𝟙 X)).hom = _
  have hG : (((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor).mapId X).hom =
      (S.tensorIdIso U.unit X).hom := by
    simp only [Pseudofunctor.comp_mapId]
    have h₀ : (S.tensor.map₂Iso ((Bicategory.Prod.sectR U.unit M).mapId X)).hom = 𝟙 _ :=
      S.tensor.map₂_id _
    erw [Iso.trans_hom, h₀, Category.id_comp]
    rfl
  rw [Pseudofunctor.StrongTrans.naturality_id_hom, hG]
  show _ ≫ _ ≫ _ ≫ _ ◁ 𝟙 _ = _
  rw [whiskerLeft_id, Category.comp_id]
  rfl

/-- The naturality square of the right unitor at an identity. -/
theorem rNat_id (X : M) :
    (U.rNat (𝟙 X)).hom = (S.tensorIdIso X U.unit).hom ▷ U.rApp X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  show (U.rightUnitor.hom.naturality (𝟙 X)).hom = _
  have hG : (((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor).mapId X).hom =
      (S.tensorIdIso X U.unit).hom := by
    simp only [Pseudofunctor.comp_mapId]
    have h₀ : (S.tensor.map₂Iso ((Bicategory.Prod.sectL M U.unit).mapId X)).hom = 𝟙 _ :=
      S.tensor.map₂_id _
    erw [Iso.trans_hom, h₀, Category.id_comp]
    rfl
  rw [Pseudofunctor.StrongTrans.naturality_id_hom, hG]
  show _ ≫ _ ≫ _ ≫ _ ◁ 𝟙 _ = _
  rw [whiskerLeft_id, Category.comp_id]
  rfl

/-- (MBTA2) for identity transformation data, over plain cells: `e`, `e'` trivialise the unit
cells `t`, `t'`, and `τ₁`, `τ₂`, `σ`, `n` are the unit squares they determine. -/
theorem core_id_mbta2 {C : Type*} [Bicategory C] {P₀ P₁ P₂ X : C} {a : P₀ ⟶ P₁} {t : P₁ ⟶ P₁}
    {χ : P₁ ⟶ P₂} {h : P₂ ⟶ X} {l : P₀ ⟶ X} {t' : P₀ ⟶ P₀} (e : t ≅ 𝟙 P₁) (e' : t' ≅ 𝟙 P₀)
    (g : a ≫ χ ≫ h ≅ l) (τ₁ : t ≫ t ≅ t) (hτ₁ : τ₁.hom = t ◁ e.hom ≫ (ρ_ t).hom)
    (τ₂ : a ≫ t ≅ a) (hτ₂ : τ₂.hom = a ◁ e.hom ≫ (ρ_ a).hom)
    (σ : a ≫ t ≅ t' ≫ a)
    (hσ : σ.hom = a ◁ e.hom ≫ (ρ_ a).hom ≫ (λ_ a).inv ≫ e'.inv ▷ a)
    (n : t' ≫ l ≅ l ≫ 𝟙 X) (hn : n.hom = e'.hom ▷ l ≫ (λ_ l).hom ≫ (ρ_ l).inv) :
    (whiskerLeftIso a (whiskerLeftIso t ((α_ t χ h).symm)) ≪≫
      whiskerLeftIso a ((α_ t (t ≫ χ) h).symm) ≪≫
      whiskerLeftIso a (whiskerRightIso ((α_ t t χ).symm ≪≫ whiskerRightIso τ₁ χ ≪≫
        (whiskerRightIso e χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm)) h) ≪≫
      whiskerLeftIso a (α_ χ (𝟙 P₂) h) ≪≫
      whiskerLeftIso a (whiskerLeftIso χ ((ρ_ h ≪≫ (λ_ h).symm).symm)) ≪≫
      whiskerLeftIso a ((α_ χ h (𝟙 X)).symm) ≪≫ (α_ a (χ ≫ h) (𝟙 X)).symm ≪≫
      whiskerRightIso g (𝟙 X) ≪≫ n.symm).hom =
    ((α_ a t (t ≫ χ ≫ h)).symm ≪≫ whiskerRightIso τ₂ (t ≫ χ ≫ h) ≪≫
      (α_ a t (χ ≫ h)).symm ≪≫ whiskerRightIso σ (χ ≫ h) ≪≫ α_ t' a (χ ≫ h) ≪≫
      whiskerLeftIso t' g).hom := by
  have hn' : n.inv = (ρ_ l).hom ≫ (λ_ l).inv ≫ e'.inv ▷ l :=
    Iso.inv_ext (by rw [hn]; simp)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv, hτ₁, hτ₂, hσ, hn']
  calc _ = 𝟙 _ ⊗≫ a ◁ (t ◁ e.hom ≫ e.hom ▷ 𝟙 P₁) ▷ (χ ≫ h) ⊗≫ g.hom ⊗≫ e'.inv ▷ l := by
        bicategory
    _ = 𝟙 _ ⊗≫ a ◁ (e.hom ▷ t ≫ 𝟙 P₁ ◁ e.hom) ▷ (χ ≫ h) ⊗≫ (𝟙 P₀ ◁ g.hom ≫ e'.inv ▷ l) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ a ◁ (e.hom ▷ t ≫ 𝟙 P₁ ◁ e.hom) ▷ (χ ≫ h) ⊗≫
          (e'.inv ▷ (a ≫ χ ≫ h) ≫ t' ◁ g.hom) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The identity transformation data of monoidal homomorphism data satisfy (MBTA2). -/
theorem idMTD_mbta2 (H : MonoidalHomomorphismData U U') : (idMTD H).MBTA2 := by
  intro A
  exact core_id_mbta2 (S'.tensorIdIso (H.obj U.unit) (H.obj A)) (S'.tensorIdIso U'.unit (H.obj A))
    (H.γ A).symm _
    (tensorator_rightUnitor S' (𝟙 (H.obj U.unit)) (𝟙 (H.obj A)) (ρ_ _) (λ_ _) rfl unitors_equal)
    _ (tensorator_rightUnitor S' H.ι.hom (𝟙 (H.obj A)) (ρ_ _) (λ_ _) rfl unitors_equal)
    _ (tensorNat_unitor S' H.ι.hom (𝟙 (H.obj A)) (idNat _) (idNat _).symm rfl
      (by simp [idNat, unitors_equal]))
    _ (lNat_id (U := U') (H.obj A))

/-- (MBTA3) for identity transformation data, over plain cells. -/
theorem core_id_mbta3 {C : Type*} [Bicategory C] {P₀ P₁ P₂ X : C} {a : P₀ ⟶ P₁} {t : P₁ ⟶ P₁}
    {χ : P₁ ⟶ P₂} {h : P₂ ⟶ X} {r : P₀ ⟶ X} {t' : P₀ ⟶ P₀} (e : t ≅ 𝟙 P₁) (e' : t' ≅ 𝟙 P₀)
    (d : a ≫ χ ≫ h ≅ r) (τ₁ : t ≫ t ≅ t) (hτ₁ : τ₁.hom = e.hom ▷ t ≫ (λ_ t).hom)
    (τ₂ : a ≫ t ≅ a) (hτ₂ : τ₂.hom = a ◁ e.hom ≫ (ρ_ a).hom)
    (σ : t' ≫ a ≅ a ≫ t)
    (hσ : σ.hom = e'.hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ e.inv)
    (n : t' ≫ r ≅ r ≫ 𝟙 X) (hn : n.hom = e'.hom ▷ r ≫ (λ_ r).hom ≫ (ρ_ r).inv) :
    ((α_ t' a (t ≫ χ ≫ h)).symm ≪≫ whiskerRightIso σ (t ≫ χ ≫ h) ≪≫ α_ a t (t ≫ χ ≫ h) ≪≫
      whiskerLeftIso a (whiskerLeftIso t ((α_ t χ h).symm)) ≪≫
      whiskerLeftIso a ((α_ t (t ≫ χ) h).symm) ≪≫
      whiskerLeftIso a (whiskerRightIso ((α_ t t χ).symm ≪≫ whiskerRightIso τ₁ χ ≪≫
        (whiskerRightIso e χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm)) h) ≪≫
      whiskerLeftIso a (α_ χ (𝟙 P₂) h) ≪≫
      whiskerLeftIso a (whiskerLeftIso χ ((ρ_ h ≪≫ (λ_ h).symm).symm)) ≪≫
      whiskerLeftIso a ((α_ χ h (𝟙 X)).symm) ≪≫ (α_ a (χ ≫ h) (𝟙 X)).symm ≪≫
      whiskerRightIso d (𝟙 X) ≪≫ n.symm).hom =
    (whiskerLeftIso t' ((α_ a t (χ ≫ h)).symm) ≪≫
      whiskerLeftIso t' (whiskerRightIso τ₂ (χ ≫ h)) ≪≫ whiskerLeftIso t' d).hom := by
  have hn' : n.inv = (ρ_ r).hom ≫ (λ_ r).inv ≫ e'.inv ▷ r :=
    Iso.inv_ext (by rw [hn]; simp)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv, hτ₁, hτ₂, hσ, hn']
  calc _ = 𝟙 _ ⊗≫ (e'.hom ▷ (a ≫ t ≫ χ ≫ h) ≫ 𝟙 P₀ ◁ (𝟙 (a ≫ t ≫ χ ≫ h) ⊗≫
            a ◁ ((e.inv ≫ e.hom) ▷ t) ▷ (χ ≫ h) ⊗≫ a ◁ e.hom ▷ (χ ≫ h) ⊗≫ d.hom)) ⊗≫
            e'.inv ▷ r := by
        bicategory
    _ = 𝟙 _ ⊗≫ t' ◁ (𝟙 (a ≫ t ≫ χ ≫ h) ⊗≫ a ◁ ((e.inv ≫ e.hom) ▷ t) ▷ (χ ≫ h) ⊗≫
            a ◁ e.hom ▷ (χ ≫ h) ⊗≫ d.hom) ⊗≫ (e'.hom ≫ e'.inv) ▷ r := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]; bicategory

/-- The identity transformation data of monoidal homomorphism data satisfy (MBTA3). -/
theorem idMTD_mbta3 (H : MonoidalHomomorphismData U U') : (idMTD H).MBTA3 := by
  intro A
  exact core_id_mbta3 (S'.tensorIdIso (H.obj A) (H.obj U.unit)) (S'.tensorIdIso (H.obj A) U'.unit)
    (H.δ A) _
    (tensorator_leftUnitor S' (𝟙 (H.obj A)) (𝟙 (H.obj U.unit)) (ρ_ _) (λ_ _) unitors_equal.symm
      rfl)
    _ (tensorator_rightUnitor S' (𝟙 (H.obj A)) H.ι.hom (λ_ _) (ρ_ _) unitors_equal rfl)
    _ (tensorNat_unitor_symm S' (𝟙 (H.obj A)) H.ι.hom (idNat _) (idNat _).symm
      (by simp [idNat, unitors_equal]) (by simp [idNat]))
    _ (rNat_id (U := U') (H.obj A))

/-- (MBTA1) for identity transformation data, over plain cells: `t₁`, `t₂`, `t₃`, `t₅` are
trivialised unit cells, `N₁`, `N₂`, `N₅` unit squares and `N₃`, `N₄`, `S₂`, `S₄` double unit
squares, `u`, `k` the unit and counit of an adjunction `α ⊣ α'` and `ω₁` an arbitrary 2-cell.
After the reduction of the unit cells the two pastings differ by the interchange of `u` and
`ω₁` and a triangle identity. -/
theorem core_id_mbta1 {C : Type*} [Bicategory C] {Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : C}
    {t₁ : Q₀ ⟶ Q₀} {α : Q₀ ⟶ Q₁} {t₂ : Q₁ ⟶ Q₁} {α' : Q₁ ⟶ Q₀} {c₁ : Q₀ ⟶ Q₂} {t₃ : Q₂ ⟶ Q₂}
    {χ₂ : Q₂ ⟶ Q₃} {hα : Q₃ ⟶ Q₄} {c₃ : Q₁ ⟶ Q₅} {t₅ : Q₅ ⟶ Q₅} {χ₄ : Q₅ ⟶ Q₄}
    [Triv t₁] [Triv t₂] [Triv t₃] [Triv t₅]
    (N₁ : t₁ ≫ α ≅ α ≫ t₂) (hN₁ : Reduces N₁.hom (λ_ α ≪≫ (ρ_ α).symm).hom)
    (u : 𝟙 Q₀ ≅ α ≫ α') (k : α' ≫ α ≅ 𝟙 Q₁)
    (htri : leftZigzag u.hom k.hom = (λ_ α).hom ≫ (ρ_ α).inv)
    (N₂ : t₁ ≫ c₁ ≅ c₁ ≫ t₃) (hN₂ : Reduces N₂.hom (λ_ c₁ ≪≫ (ρ_ c₁).symm).hom)
    (N₃ : t₁ ≫ t₁ ≫ c₁ ≅ c₁ ≫ t₃)
    (hN₃ : Reduces N₃.hom (whiskerLeftIso (𝟙 Q₀) (λ_ c₁) ≪≫ λ_ c₁ ≪≫ (ρ_ c₁).symm).hom)
    (S₂ : t₃ ≫ t₃ ≫ χ₂ ≅ χ₂ ≫ 𝟙 Q₃)
    (hS₂ : Reduces S₂.hom (whiskerLeftIso (𝟙 Q₂) (λ_ χ₂) ≪≫ λ_ χ₂ ≪≫ (ρ_ χ₂).symm).hom)
    (ω₁ : c₁ ≫ χ₂ ≫ hα ≅ α ≫ c₃ ≫ χ₄)
    (N₄ : t₂ ≫ t₂ ≫ c₃ ≅ c₃ ≫ t₅)
    (hN₄ : Reduces N₄.hom (whiskerLeftIso (𝟙 Q₁) (λ_ c₃) ≪≫ λ_ c₃ ≪≫ (ρ_ c₃).symm).hom)
    (N₅ : t₂ ≫ c₃ ≅ c₃ ≫ t₅) (hN₅ : Reduces N₅.hom (λ_ c₃ ≪≫ (ρ_ c₃).symm).hom)
    (S₄ : t₅ ≫ t₅ ≫ χ₄ ≅ χ₄ ≫ 𝟙 Q₄)
    (hS₄ : Reduces S₄.hom (whiskerLeftIso (𝟙 Q₅) (λ_ χ₄) ≪≫ λ_ χ₄ ≪≫ (ρ_ χ₄).symm).hom) :
    ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (N₁.symm) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (u.symm) _))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso N₂ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso N₃ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso S₂ _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((ρ_ hα ≪≫ (λ_ hα).symm).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ω₁ _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) :
      t₁ ≫ t₁ ≫ α ≫ t₂ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα ≅ α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄)).hom =
    ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (whiskerLeftIso _ ω₁)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
      k _)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _)))) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso N₁ _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso N₄ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso N₁ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso N₅ _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ S₄) :
      t₁ ≫ t₁ ≫ α ≫ t₂ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα ≅ α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄)).hom := by
  have hN₁' := Reduces.iso_inv _ _ hN₁
  have hk : α ◁ k.hom = (α_ α α' α).inv ≫ u.inv ▷ α ≫ (λ_ α).hom ≫ (ρ_ α).inv := by
    have h₁ : (α_ α α' α).inv ≫ u.inv ▷ α ≫ leftZigzag u.hom k.hom = α ◁ k.hom := by
      unfold leftZigzag
      calc _ = 𝟙 _ ⊗≫ (u.inv ▷ α ≫ u.hom ▷ α) ⊗≫ α ◁ k.hom := by bicategory
        _ = _ := by rw [inv_hom_whiskerRight]; bicategory
    rw [← h₁, htri]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv]
  have hω := Reduces.atom ω₁.hom rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  have hu := Reduces.atom u.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  have hk' := Reduces.atom k.hom rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  apply Reduces.eq_of
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom]
    calc _ = 𝟙 (𝟙 Q₀ ≫ 𝟙 Q₀ ≫ α ≫ 𝟙 Q₁ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα) ⊗≫
          (u.inv ▷ (c₁ ≫ χ₂ ≫ hα) ≫ 𝟙 Q₀ ◁ ω₁.hom) ⊗≫ 𝟙 (α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄) := by
          bicategory
      _ = 𝟙 (𝟙 Q₀ ≫ 𝟙 Q₀ ≫ α ≫ 𝟙 Q₁ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα) ⊗≫
          ((α ≫ α') ◁ ω₁.hom ≫ u.inv ▷ (α ≫ c₃ ≫ χ₄)) ⊗≫ 𝟙 (α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄) := by
          rw [whisker_exchange]
      _ = 𝟙 (𝟙 Q₀ ≫ 𝟙 Q₀ ≫ α ≫ 𝟙 Q₁ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα) ⊗≫ (α ≫ α') ◁ ω₁.hom ⊗≫
          ((α_ α α' α).inv ≫ u.inv ▷ α ≫ (λ_ α).hom ≫ (ρ_ α).inv) ▷ (c₃ ≫ χ₄) ⊗≫
          𝟙 (α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄) := by
          bicategory
      _ = 𝟙 (𝟙 Q₀ ≫ 𝟙 Q₀ ≫ α ≫ 𝟙 Q₁ ≫ α' ≫ c₁ ≫ χ₂ ≫ hα) ⊗≫ (α ≫ α') ◁ ω₁.hom ⊗≫
          (α ◁ k.hom) ▷ (c₃ ≫ χ₄) ⊗≫ 𝟙 (α ≫ c₃ ≫ χ₄ ≫ 𝟙 Q₄) := by
          rw [hk]
      _ = _ := by
          bicategory

/-- The double unit square `t ≫ t ≫ χ ≅ χ ≫ 𝟙` of a trivialised cell `t`, built from the
square `t ≫ t ≅ t` and the unit square of `χ`, over plain cells. -/
theorem core_split_reduces {C : Type*} [Bicategory C] {a b : C} {t : a ⟶ a} (ι : t ≅ 𝟙 a)
    (χ : a ⟶ b) (τ : t ≫ t ≅ t) (hτ : τ.hom = t ◁ ι.hom ≫ (ρ_ t).hom) :
    (α_ t t χ).inv ≫ τ.hom ▷ χ ≫ ι.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv =
      ι.hom ▷ (t ≫ χ) ≫ 𝟙 a ◁ ι.hom ▷ χ ≫ 𝟙 a ◁ (λ_ χ).hom ≫ (λ_ χ).hom ≫ (ρ_ χ).inv := by
  rw [hτ]
  calc _ = 𝟙 _ ⊗≫ (t ◁ ι.hom ≫ ι.hom ▷ 𝟙 a) ▷ χ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (ι.hom ▷ t ≫ 𝟙 a ◁ ι.hom) ▷ χ ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The cell `Π` of identity transformation data, in the form of Fig. 2.7 (`splitTensorMod`),
is a double unit square: here for an arbitrary 1-cell `χ` out of a tensor product. -/
theorem splitTensorMod_id_reduces (S : TensorAssociator M) {X Y Z : M}
    (χ : S.tensorObj X Y ⟶ Z) :
    Reduces ((α_ (S.tensorHom (𝟙 X) (𝟙 Y)) (S.tensorHom (𝟙 X) (𝟙 Y)) χ).symm ≪≫
        whiskerRightIso (tensorator S.tensor (𝟙 X) (𝟙 X) (𝟙 Y) (𝟙 Y) ≪≫
          S.tensorHomIso (ρ_ (𝟙 X)) (λ_ (𝟙 Y))) χ ≪≫
        (whiskerRightIso (S.tensorIdIso X Y) χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm)).hom
      (whiskerLeftIso (𝟙 (S.tensorObj X Y)) (λ_ χ) ≪≫ λ_ χ ≪≫ (ρ_ χ).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Iso.symm_hom, Category.assoc]
  rw [Triv.iso_tensorHom_id]
  exact core_split_reduces (S.tensorIdIso X Y) χ
    (tensorator S.tensor (𝟙 X) (𝟙 X) (𝟙 Y) (𝟙 Y) ≪≫ S.tensorHomIso (ρ_ (𝟙 X)) (λ_ (𝟙 Y)))
    (tensorator_rightUnitor S (𝟙 X) (𝟙 Y) (ρ_ _) (λ_ _) rfl unitors_equal)

/-- The unit square `𝟙 ◁ λ : 𝟙 ≫ 𝟙 ≫ 𝟙 ≅ 𝟙 ≫ 𝟙` of an identity is a double unit square. -/
theorem whiskerLeft_leftUnitor_id_reduces {C : Type*} [Bicategory C] (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a) (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))).hom
      (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)) ≪≫ λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, unitors_equal, Iso.hom_inv_id]

/-- The unit square `ρ ≫ λ⁻¹ : 𝟙 ≫ 𝟙 ≅ 𝟙 ≫ 𝟙` of an identity is a unit square. -/
theorem idNat_id_reduces {C : Type*} [Bicategory C] (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a) (idNat (𝟙 a)).hom
      (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, unitors_equal, unitors_inv_equal, idNat]

/-- The unit square `ι ▷ χ ≫ λ ≫ ρ⁻¹ : (𝟙 ⊗ 𝟙) ≫ χ ≅ χ ≫ 𝟙` is a unit square. -/
theorem idTensorMod_reduces (S : TensorAssociator M) {X Y Z : M} (χ : S.tensorObj X Y ⟶ Z) :
    Reduces (whiskerRightIso (S.tensorIdIso X Y) χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm).hom
      (λ_ χ ≪≫ (ρ_ χ).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Iso.symm_hom]
  rw [Triv.iso_tensorHom_id]

/-- The identity transformation data of monoidal homomorphism data satisfy (MBTA1). -/
theorem idMTD_mbta1 (H : MonoidalHomomorphismData U U') : (idMTD H).MBTA1 := by
  intro A B C
  exact core_id_mbta1
    (t₁ := S'.tensorHom (S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B))) (𝟙 (H.obj C)))
    (t₂ := S'.tensorHom (𝟙 (H.obj A)) (S'.tensorHom (𝟙 (H.obj B)) (𝟙 (H.obj C))))
    (t₃ := S'.tensorHom (𝟙 (H.obj (S.tensorObj A B))) (𝟙 (H.obj C)))
    (t₅ := S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj (S.tensorObj B C))))
    (S'.assocNat (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)))
    (assocNat_id_reduces S' (H.obj A) (H.obj B) (H.obj C))
    (S'.assocUnitIso (H.obj A) (H.obj B) (H.obj C))
    (S'.assocCounitIso (H.obj A) (H.obj B) (H.obj C))
    (S'.assocAdjunction (H.obj A) (H.obj B) (H.obj C)).left_triangle
    _ (tensorNat_reduces S' _ _ (idTensorMod_reduces S' (H.χ.hom.app (A, B)))
      (idNat_id_reduces (H.obj C)))
    _ (tensorIso3_reduces S' _ _ (splitTensorMod_id_reduces S' (H.χ.hom.app (A, B)))
      (whiskerLeft_leftUnitor_id_reduces (H.obj C)))
    _ (splitTensorMod_id_reduces S' (H.χ.hom.app (S.tensorObj A B, C)))
    (H.ω A B C)
    _ (tensorIso3_reduces S' _ _ (whiskerLeft_leftUnitor_id_reduces (H.obj A))
      (splitTensorMod_id_reduces S' (H.χ.hom.app (B, C))))
    _ (tensorNat_reduces S' _ _ (idNat_id_reduces (H.obj A))
      (idTensorMod_reduces S' (H.χ.hom.app (B, C))))
    _ (splitTensorMod_id_reduces S' (H.χ.hom.app (A, S.tensorObj B C)))

/-- The identity transformation data of monoidal homomorphism data are a monoidal
transformation: they satisfy (MBTA1), (MBTA2) and (MBTA3). -/
theorem isMonoidalTransformation_idMTD (H : MonoidalHomomorphismData U U') :
    (idMTD H).IsMonoidalTransformation :=
  ⟨idMTD_mbta1 H, idMTD_mbta2 H, idMTD_mbta3 H⟩

end SymBicatGeneral
