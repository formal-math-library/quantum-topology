import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}

section Predicates

/-- The modification law of `Π` (the field `tensorMod_naturality` of
`MonoidalTransformationData`) for a strong transformation `θ` and cells `P`. -/
def TensorModNaturality {H₁ H₂ : MonoidalHomomorphismData U U'}
    (θ : Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor)
    (P : ∀ A B : M, S'.tensorHom (θ.app A) (θ.app B) ≫ H₂.χ.hom.app (A, B) ≅
      H₁.χ.hom.app (A, B) ≫ θ.app (S.tensorObj A B)) : Prop :=
  ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S'.tensorHom (H₁.map f) (H₁.map g) ◁ (P A' B').hom ≫
        (pasteNat (tensorComparisonNat H₁.χ.hom f g) (θ.naturality (S.tensorHom f g))).hom =
      (pasteNat (S'.tensorNat (θ.naturality f) (θ.naturality g))
          (tensorComparisonNat H₂.χ.hom f g)).hom ≫
        (P A B).hom ▷ H₂.map (S.tensorHom f g)

/-- The law (BTA1) (the field `bta1` of `BraidedMonoidalTransformationData`) for monoidal
transformation data between symmetric monoidal homomorphism data. -/
def BTA1 {H₁ H₂ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData
      H₂.toMonoidalHomomorphismData) : Prop :=
  ∀ A B : M, S'.tensorHom (θ.app A) (θ.app B) ◁ (H₂.u A B).hom ≫ (α_ _ _ _).inv ≫
      (θ.tensorMod A B).hom ▷ H₂.map (Sm.braiding.bApp A B) ≫ (α_ _ _ _).hom ≫
      H₁.χ.hom.app (A, B) ◁ (θ.naturality (Sm.braiding.bApp A B)).inv =
    (α_ _ _ _).inv ≫ (Sm'.braiding.bNat (θ.app A) (θ.app B)).hom ▷ H₂.χ.hom.app (B, A) ≫
      (α_ _ _ _).hom ≫ Sm'.braiding.bApp (H₁.obj A) (H₁.obj B) ◁ (θ.tensorMod B A).hom ≫
      (α_ _ _ _).inv ≫ (H₁.u A B).hom ▷ θ.app (S.tensorObj B A) ≫ (α_ _ _ _).hom

/-- Fig. 2.14 (the field `tensor_comm` of `MonoidalModification`) for a modification `m`. -/
def TensorComm {H₁ H₂ : MonoidalHomomorphismData U U'} (θ θ' : MonoidalTransformationData H₁ H₂)
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans) : Prop :=
  ∀ A B : M, S'.tensor.map₂ (m.app A ×ₘ m.app B) ▷ H₂.χ.hom.app (A, B) ≫
    (θ'.tensorMod A B).hom = (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m.app (S.tensorObj A B)

/-- Fig. 2.15 (the field `unit_comm` of `MonoidalModification`) for a modification `m`. -/
def UnitComm {H₁ H₂ : MonoidalHomomorphismData U U'} (θ θ' : MonoidalTransformationData H₁ H₂)
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans) : Prop :=
  H₁.ι.hom ◁ m.app U.unit ≫ θ'.unitMod.hom = θ.unitMod.hom

end Predicates

section Transformations

/-- `Π` of the identity transformation data: `(1 ⊗ 1) ≫ χ ≅ 1 ≫ χ ≅ χ ≅ χ ≫ 1`. -/
def idTensorMod (H : MonoidalHomomorphismData U U') (A B : M) :
    S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ≫ H.χ.hom.app (A, B) ≅
      H.χ.hom.app (A, B) ≫ 𝟙 (H.obj (S.tensorObj A B)) :=
  whiskerRightIso (S'.tensorIdIso (H.obj A) (H.obj B)) (H.χ.hom.app (A, B)) ≪≫ λ_ _ ≪≫
    (ρ_ _).symm

/-- The component of `idTensorMod`. -/
@[simp]
theorem idTensorMod_hom (H : MonoidalHomomorphismData U U') (A B : M) :
    (idTensorMod H A B).hom = (S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫
      (λ_ _).hom ≫ (ρ_ _).inv := rfl

/-- The pasting identity behind the modification law of `Π` for the identity transformation
data, for arbitrary cells of `M′`. -/
theorem core_id_tensorMod_naturality {C : Type*} [Bicategory C] (T : C ⥤ᵖ M') {p p' : C}
    {Z Z' : M'} (u : p ⟶ p') {c : T.obj p ⟶ Z} {c' : T.obj p' ⟶ Z'} {w : Z ⟶ Z'}
    (N : T.map u ≫ c' ≅ c ≫ w) :
    T.map u ◁ ((T.mapId p').hom ▷ c' ≫ (λ_ c').hom ≫ (ρ_ c').inv) ≫
      ((α_ _ _ _).inv ≫ N.hom ▷ 𝟙 Z' ≫ (α_ _ _ _).hom ≫ c ◁ ((ρ_ w).hom ≫ (λ_ w).inv) ≫
        (α_ _ _ _).inv) =
    ((α_ _ _ _).inv ≫ ((T.mapComp u (𝟙 p')).inv ≫ T.map₂ ((ρ_ u).hom ≫ (λ_ u).inv) ≫
        (T.mapComp (𝟙 p) u).hom) ▷ c' ≫ (α_ _ _ _).hom ≫ T.map (𝟙 p) ◁ N.hom ≫
        (α_ _ _ _).inv) ≫
      ((T.mapId p).hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv) ▷ w := by
  simp only [Pseudofunctor.mapComp_id_right_inv, Pseudofunctor.mapComp_id_left_hom,
    PrelaxFunctor.map₂_comp, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (T.map₂ (ρ_ u).inv), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
    id_whiskerRight, Category.id_comp, ← comp_whiskerRight_assoc (T.map₂ (λ_ u).inv),
    ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id, id_whiskerRight, Category.id_comp,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc ((T.mapId p).inv ▷ c),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  bicategory

/-- The modification law of `Π` for the identity transformation data. -/
theorem law_id_tensorMod_naturality (H : MonoidalHomomorphismData U U') :
    TensorModNaturality (Pseudofunctor.StrongTrans.id H.toPseudofunctor) (idTensorMod H) := by
  intro A B A' B' f g
  exact core_id_tensorMod_naturality S'.tensor (H.map f ×ₘ H.map g)
    (tensorComparisonNat H.χ.hom f g)

/-- The identity monoidal transformation data of `H`: `StrongTrans.id`, `Π = idTensorMod`,
`M = ρ`. -/
def idMTD (H : MonoidalHomomorphismData U U') : MonoidalTransformationData H H where
  toStrongTrans := Pseudofunctor.StrongTrans.id H.toPseudofunctor
  tensorMod := idTensorMod H
  tensorMod_naturality := law_id_tensorMod_naturality H
  unitMod := ρ_ H.ι.hom

/-- The image of an inverse associator under a pseudofunctor. -/
theorem aux2_map₂_associator_inv {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    T.map₂ (α_ f g h).inv = (T.mapComp f (g ≫ h)).hom ≫ T.map f ◁ (T.mapComp g h).hom ≫
      (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map h ≫ (T.mapComp (f ≫ g) h).inv := by
  rw [← cancel_mono (T.map₂ (α_ f g h).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
    T.map₂_associator]
  simp

/-- A pseudofunctor carries the pasted naturality square `(s ▷ z') ⊛ (x ◁ s')` to the pasting
of the images of `s` and `s'`, conjugated by the comparison cells of the pseudofunctor. -/
theorem aux2_map₂_pasteSquare {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b c a' b' c' : C} {u : a ⟶ a'} {u' : b ⟶ b'} {u'' : c ⟶ c'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'} (s : u ≫ x' ⟶ x ≫ u')
    (s' : u' ≫ z' ⟶ z ≫ u'') :
    (T.mapComp u (x' ≫ z')).inv ≫
        T.map₂ ((α_ _ _ _).inv ≫ s ▷ z' ≫ (α_ _ _ _).hom ≫ x ◁ s' ≫ (α_ _ _ _).inv) ≫
        (T.mapComp (x ≫ z) u'').hom =
      T.map u ◁ (T.mapComp x' z').hom ≫ (α_ _ _ _).inv ≫
        ((T.mapComp u x').inv ≫ T.map₂ s ≫ (T.mapComp x u').hom) ▷ T.map z' ≫
        (α_ _ _ _).hom ≫ T.map x ◁ ((T.mapComp u' z').inv ≫ T.map₂ s' ≫ (T.mapComp z u'').hom) ≫
        (α_ _ _ _).inv ≫ (T.mapComp x z).inv ▷ T.map u'' := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, aux2_map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory
/-- The tensor of two pasted naturality squares is the pasting of their tensors, conjugated by
the tensorators. -/
theorem aux2_tensorNat_paste {D : Type*} [Bicategory D] (S : TensorAssociator D)
    {a b c a' b' c' e₁ e₂ e₃ e₁' e₂' e₃' : D} {u : a ⟶ a'} {u' : b ⟶ b'} {u'' : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'} {v : e₁ ⟶ e₁'} {v' : e₂ ⟶ e₂'}
    {v'' : e₃ ⟶ e₃'} {y : e₁ ⟶ e₂} {y' : e₁' ⟶ e₂'} {w : e₂ ⟶ e₃} {w' : e₂' ⟶ e₃'}
    (σ : u ≫ x' ≅ x ≫ u') (σ' : u' ≫ z' ≅ z ≫ u'') (τ : v ≫ y' ≅ y ≫ v')
    (τ' : v' ≫ w' ≅ w ≫ v'') :
    (S.tensorNat ((α_ _ _ _).symm ≪≫ whiskerRightIso σ z' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso x σ' ≪≫ (α_ _ _ _).symm)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso τ w' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso y τ' ≪≫ (α_ _ _ _).symm)).hom =
      S.tensorHom u v ◁ (tensorator S.tensor x' z' y' w').inv ≫ (α_ _ _ _).inv ≫
        (S.tensorNat σ τ).hom ▷ S.tensorHom z' w' ≫ (α_ _ _ _).hom ≫
        S.tensorHom x y ◁ (S.tensorNat σ' τ').hom ≫ (α_ _ _ _).inv ≫
        (tensorator S.tensor x z y w).hom ▷ S.tensorHom u'' v'' :=
  aux2_map₂_pasteSquare S.tensor (σ.hom ×ₘ τ.hom : (u ×ₘ v) ≫ (x' ×ₘ y') ⟶ (x ×ₘ y) ≫ (u' ×ₘ v'))
    (σ'.hom ×ₘ τ'.hom : (u' ×ₘ v') ≫ (z' ×ₘ w') ⟶ (z ×ₘ w) ≫ (u'' ×ₘ v''))

/-- The pasting identity behind the modification law of `Π` for a composite of transformation
data, for arbitrary cells: the two laws `hθ`, `hθ'` and the splitting `hT` of the tensored
composite square give the law for the composite. -/
theorem aux2_core {D : Type*} [Bicategory D]
    {p₁ p₁' p₂ p₂' p₃ p₃' z₁ z₁' z₂ z₂' z₃ z₃' : D} {F₁ : p₁ ⟶ p₁'} {F₂ : p₂ ⟶ p₂'}
    {F₃ : p₃ ⟶ p₃'} {K : p₁ ⟶ p₂} {K' : p₁' ⟶ p₂'} {L : p₂ ⟶ p₃} {L' : p₂' ⟶ p₃'}
    {KL : p₁ ⟶ p₃} {KL' : p₁' ⟶ p₃'} {χ₁ : p₁ ⟶ z₁} {χ₁' : p₁' ⟶ z₁'} {χ₂ : p₂ ⟶ z₂}
    {χ₂' : p₂' ⟶ z₂'} {χ₃ : p₃ ⟶ z₃} {χ₃' : p₃' ⟶ z₃'} {h₁ : z₁ ⟶ z₁'} {h₂ : z₂ ⟶ z₂'}
    {h₃ : z₃ ⟶ z₃'} {e : z₁ ⟶ z₂} {e' : z₁' ⟶ z₂'} {k : z₂ ⟶ z₃} {k' : z₂' ⟶ z₃'}
    {tens : K ≫ L ≅ KL} {tens' : K' ≫ L' ≅ KL'} {t : F₁ ≫ K' ≅ K ≫ F₂}
    {t' : F₂ ≫ L' ≅ L ≫ F₃} {tN : F₁ ≫ KL' ≅ KL ≫ F₃} {N₁ : F₁ ≫ χ₁' ≅ χ₁ ≫ h₁}
    {N₂ : F₂ ≫ χ₂' ≅ χ₂ ≫ h₂} {N₃ : F₃ ≫ χ₃' ≅ χ₃ ≫ h₃} {ρ : h₁ ≫ e' ≅ e ≫ h₂}
    {ρ' : h₂ ≫ k' ≅ k ≫ h₃} {P : K ≫ χ₂ ≅ χ₁ ≫ e} {P' : K' ≫ χ₂' ≅ χ₁' ≫ e'}
    {Q : L ≫ χ₃ ≅ χ₂ ≫ k} {Q' : L' ≫ χ₃' ≅ χ₂' ≫ k'}
    (hθ : F₁ ◁ P'.hom ≫ (pasteNat N₁ ρ).hom = (pasteNat t N₂).hom ≫ P.hom ▷ h₂)
    (hθ' : F₂ ◁ Q'.hom ≫ (pasteNat N₂ ρ').hom = (pasteNat t' N₃).hom ≫ Q.hom ▷ h₃)
    (hT : tN.hom = F₁ ◁ tens'.inv ≫ (α_ _ _ _).inv ≫ t.hom ▷ L' ≫ (α_ _ _ _).hom ≫
      K ◁ t'.hom ≫ (α_ _ _ _).inv ≫ tens.hom ▷ F₃) :
    F₁ ◁ (whiskerRightIso tens'.symm χ₃' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso K' Q' ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P' k' ≪≫ α_ _ _ _).hom ≫
      (pasteNat N₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso ρ k' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso e ρ' ≪≫ (α_ _ _ _).symm)).hom =
    (pasteNat tN N₃).hom ≫ (whiskerRightIso tens.symm χ₃ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso K Q ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P k ≪≫ α_ _ _ _).hom ▷ h₃ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hθ hθ' ⊢
  rw [hT]
  calc _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (F₁ ≫ K') ◁ Q'.hom ⊗≫
        (F₁ ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ e' ≫ (α_ _ _ _).hom ≫ χ₁ ◁ ρ.hom ≫
          (α_ _ _ _).inv) ▷ k' ⊗≫ (χ₁ ≫ e) ◁ ρ'.hom ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (F₁ ≫ K') ◁ Q'.hom ⊗≫
        ((α_ _ _ _).inv ≫ t.hom ▷ χ₂' ≫ (α_ _ _ _).hom ≫ K ◁ N₂.hom ≫ (α_ _ _ _).inv ≫
          P.hom ▷ h₂) ▷ k' ⊗≫ (χ₁ ≫ e) ◁ ρ'.hom ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [hθ]
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ ((F₁ ≫ K') ◁ Q'.hom ≫ t.hom ▷ (χ₂' ≫ k')) ⊗≫
        K ◁ (N₂.hom ▷ k') ⊗≫ (P.hom ▷ (h₂ ≫ k') ≫ (χ₁ ≫ e) ◁ ρ'.hom) ⊗≫
        𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (t.hom ▷ (L' ≫ χ₃') ≫ (K ≫ F₂) ◁ Q'.hom) ⊗≫
        K ◁ (N₂.hom ▷ k') ⊗≫ ((K ≫ χ₂) ◁ ρ'.hom ≫ P.hom ▷ (k ≫ h₃)) ⊗≫
        𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [whisker_exchange t.hom Q'.hom, ← whisker_exchange P.hom ρ'.hom]
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫
        K ◁ (F₂ ◁ Q'.hom ≫ (α_ _ _ _).inv ≫ N₂.hom ▷ k' ≫ (α_ _ _ _).hom ≫ χ₂ ◁ ρ'.hom ≫
          (α_ _ _ _).inv) ⊗≫ P.hom ▷ (k ≫ h₃) ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫
        K ◁ ((α_ _ _ _).inv ≫ t'.hom ▷ χ₃' ≫ (α_ _ _ _).hom ≫ L ◁ N₃.hom ≫ (α_ _ _ _).inv ≫
          Q.hom ▷ h₃) ⊗≫ P.hom ▷ (k ≫ h₃) ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [hθ']
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫ K ◁ (t'.hom ▷ χ₃') ⊗≫
        (K ≫ L) ◁ N₃.hom ⊗≫ K ◁ (Q.hom ▷ h₃) ⊗≫ P.hom ▷ (k ≫ h₃) ⊗≫
        𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫ K ◁ (t'.hom ▷ χ₃') ⊗≫
        (tens.hom ▷ (F₃ ≫ χ₃') ≫ KL ◁ N₃.hom ≫ tens.inv ▷ (χ₃ ≫ h₃)) ⊗≫ K ◁ (Q.hom ▷ h₃) ⊗≫
        P.hom ▷ (k ≫ h₃) ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
    _ = _ := by
        bicategory

/-- The modification law of `Π` for the composite of monoidal transformation data. -/
theorem law_comp_tensorMod_naturality {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃) :
    TensorModNaturality (Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans θ'.toStrongTrans)
      (MonoidalTransformationData.compTensorMod θ θ') := by
  intro A B A' B' f g
  exact aux2_core (θ.tensorMod_naturality f g) (θ'.tensorMod_naturality f g)
    (aux2_tensorNat_paste S' (θ.naturality f) (θ'.naturality f) (θ.naturality g)
      (θ'.naturality g))

/-- The composite monoidal transformation data `θ ≫ θ'` (Figs. 2.16–2.17). -/
def compMTD {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃) :
    MonoidalTransformationData H₁ H₃ where
  toStrongTrans := Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans θ'.toStrongTrans
  tensorMod := MonoidalTransformationData.compTensorMod θ θ'
  tensorMod_naturality := law_comp_tensorMod_naturality θ θ'
  unitMod := MonoidalTransformationData.compUnitMod θ θ'

/-- The pasting identity behind (BTA1) for the identity transformation data, for arbitrary
cells of a bicategory: `t`, `t′` trivialise the unit cells and `N` is the naturality cell of
`b′` at them. -/
theorem aux1_core_id_bta1 {C : Type*} [Bicategory C] {P Q R R' : C} {e : P ⟶ P}
    {e' : Q ⟶ Q} (t : e ≅ 𝟙 P) (t' : e' ≅ 𝟙 Q) {b' : P ⟶ Q} {χ : P ⟶ R} {χ' : Q ⟶ R'}
    {m : R ⟶ R'} (u : b' ≫ χ' ≅ χ ≫ m) (N : e ≫ b' ≅ b' ≫ e')
    (hN : N.hom ≫ b' ◁ t'.hom = t.hom ▷ b' ≫ (λ_ b').hom ≫ (ρ_ b').inv) :
    e ◁ u.hom ≫ (α_ _ _ _).inv ≫ (t.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) ▷ m ≫
        (α_ _ _ _).hom ≫ χ ◁ ((ρ_ m) ≪≫ (λ_ m).symm).inv =
      (α_ _ _ _).inv ≫ N.hom ▷ χ' ≫ (α_ _ _ _).hom ≫
        b' ◁ (t'.hom ▷ χ' ≫ (λ_ χ').hom ≫ (ρ_ χ').inv) ≫ (α_ _ _ _).inv ≫ u.hom ▷ 𝟙 R' ≫
        (α_ _ _ _).hom := by
  rw [Iso.trans_inv, Iso.symm_inv]
  have h₁ : e ◁ u.hom ≫ (α_ _ _ _).inv ≫ (t.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) ▷ m ≫
      (α_ _ _ _).hom ≫ χ ◁ ((λ_ m).hom ≫ (ρ_ m).inv) =
      e ◁ u.hom ≫ t.hom ▷ (χ ≫ m) ≫ (λ_ (χ ≫ m)).hom ≫ (ρ_ (χ ≫ m)).inv ≫
        (α_ _ _ _).hom := by
    bicategory
  have h₂ : (α_ _ _ _).inv ≫ N.hom ▷ χ' ≫ (α_ _ _ _).hom ≫
      b' ◁ (t'.hom ▷ χ' ≫ (λ_ χ').hom ≫ (ρ_ χ').inv) ≫ (α_ _ _ _).inv ≫ u.hom ▷ 𝟙 R' ≫
      (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (N.hom ≫ b' ◁ t'.hom) ▷ χ' ≫ (α_ _ _ _).hom ≫ b' ◁ (λ_ χ').hom ≫
        b' ◁ (ρ_ χ').inv ≫ (α_ _ _ _).inv ≫ u.hom ▷ 𝟙 R' ≫ (α_ _ _ _).hom := by
    bicategory
  rw [h₁, h₂, hN, whisker_exchange_assoc]
  bicategory

/-- (BTA1) for the identity transformation data. -/
theorem law_id_bta1 (H : SymmetricMonoidalHomomorphismData Sm Sm') :
    BTA1 (idMTD H.toMonoidalHomomorphismData) := by
  intro A B
  refine aux1_core_id_bta1 (S'.tensorIdIso (H.obj A) (H.obj B))
    (S'.tensorIdIso (H.obj B) (H.obj A)) (H.u A B)
    (Sm'.braiding.bNat (𝟙 (H.obj A)) (𝟙 (H.obj B))) ?_
  have hG : (((Bicategory.Prod.swap M' M').toPseudofunctor.comp S'.tensor).mapId
      (H.obj A, H.obj B)).inv ≫ (S'.tensorIdIso (H.obj B) (H.obj A)).hom = 𝟙 _ := by
    simp only [Pseudofunctor.comp_mapId]
    have h₀ : (S'.tensor.map₂Iso ((Bicategory.Prod.swap M' M').mapId
        (H.obj A, H.obj B))).inv = 𝟙 _ := S'.tensor.map₂_id _
    erw [Iso.trans_inv, Category.assoc, h₀, Category.id_comp, Iso.inv_hom_id]
  show (Sm'.braiding.hom.naturality (𝟙 (H.obj A, H.obj B))).hom ≫ _ = _
  rw [Pseudofunctor.StrongTrans.naturality_id_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, hG, whiskerLeft_id,
    Category.comp_id]
  rfl

/-- The pasting identity behind (BTA1) for a composite, for arbitrary cells: (BTA1) of the two
factors, with the tensorators `τ`, `τs` splitting the composite components, give (BTA1) of the
composite. -/
theorem aux3_core_comp_bta1 {C : Type*} [Bicategory C]
    {P Q R Ps Qs Rs X1 X2 X3 Y1 Y2 Y3 : C}
    {p1 : P ⟶ Q} {p2 : Q ⟶ R} {pc : P ⟶ R} {q1 : Ps ⟶ Qs} {q2 : Qs ⟶ Rs} {qc : Ps ⟶ Rs}
    {b1 : P ⟶ Ps} {b2 : Q ⟶ Qs} {b3 : R ⟶ Rs} {x1 : P ⟶ X1} {x2 : Q ⟶ X2} {x3 : R ⟶ X3}
    {y1 : Ps ⟶ Y1} {y2 : Qs ⟶ Y2} {y3 : Rs ⟶ Y3} {t : X1 ⟶ X2} {t' : X2 ⟶ X3}
    {s : Y1 ⟶ Y2} {s' : Y2 ⟶ Y3} {h1 : X1 ⟶ Y1} {h2 : X2 ⟶ Y2} {h3 : X3 ⟶ Y3}
    (τ : p1 ≫ p2 ≅ pc) (τs : q1 ≫ q2 ≅ qc)
    (u1 : b1 ≫ y1 ≅ x1 ≫ h1) (u2 : b2 ≫ y2 ≅ x2 ≫ h2) (u3 : b3 ≫ y3 ≅ x3 ≫ h3)
    (P1 : p1 ≫ x2 ≅ x1 ≫ t) (P2 : p2 ≫ x3 ≅ x2 ≫ t')
    (Q1 : q1 ≫ y2 ≅ y1 ≫ s) (Q2 : q2 ≫ y3 ≅ y2 ≫ s')
    (n1 : h1 ≫ s ≅ t ≫ h2) (n2 : h2 ≫ s' ≅ t' ≫ h3)
    (B1 : p1 ≫ b2 ≅ b1 ≫ q1) (B2 : p2 ≫ b3 ≅ b2 ≫ q2) (N : h1 ≫ s ≫ s' ≅ (t ≫ t') ≫ h3)
    (hN : N.inv = (α_ _ _ _).hom ≫ t ◁ n2.inv ≫ (α_ _ _ _).inv ≫ n1.inv ▷ s' ≫ (α_ _ _ _).hom)
    (hθ : p1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n1.inv =
      (α_ _ _ _).inv ≫ B1.hom ▷ y2 ≫ (α_ _ _ _).hom ≫ b1 ◁ Q1.hom ≫ (α_ _ _ _).inv ≫
        u1.hom ▷ s ≫ (α_ _ _ _).hom)
    (hθ' : p2 ◁ u3.hom ≫ (α_ _ _ _).inv ≫ P2.hom ▷ h3 ≫ (α_ _ _ _).hom ≫ x2 ◁ n2.inv =
      (α_ _ _ _).inv ≫ B2.hom ▷ y3 ≫ (α_ _ _ _).hom ≫ b2 ◁ Q2.hom ≫ (α_ _ _ _).inv ≫
        u2.hom ▷ s' ≫ (α_ _ _ _).hom) :
    pc ◁ u3.hom ≫ (α_ _ _ _).inv ≫
        (τ.inv ▷ x3 ≫ (α_ _ _ _).hom ≫ p1 ◁ P2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ t' ≫
          (α_ _ _ _).hom) ▷ h3 ≫ (α_ _ _ _).hom ≫
        x1 ◁ N.inv =
      (α_ _ _ _).inv ≫ (τ.inv ▷ b3 ≫ (α_ _ _ _).hom ≫ p1 ◁ B2.hom ≫ (α_ _ _ _).inv ≫
          B1.hom ▷ q2 ≫ (α_ _ _ _).hom ≫ b1 ◁ τs.hom) ▷ y3 ≫ (α_ _ _ _).hom ≫
        b1 ◁ (τs.inv ▷ y3 ≫ (α_ _ _ _).hom ≫ q1 ◁ Q2.hom ≫ (α_ _ _ _).inv ≫ Q1.hom ▷ s' ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ u1.hom ▷ (s ≫ s') ≫ (α_ _ _ _).hom := by
  have e1 : pc ◁ u3.hom ≫ τ.inv ▷ (x3 ≫ h3) = τ.inv ▷ (b3 ≫ y3) ≫ (p1 ≫ p2) ◁ u3.hom :=
    whisker_exchange _ _
  rw [hN]
  have e2 : (p1 ≫ x2) ◁ n2.inv ≫ P1.hom ▷ (h2 ≫ s') =
      P1.hom ▷ (t' ≫ h3) ≫ (x1 ≫ t) ◁ n2.inv := whisker_exchange _ _
  have e3 : (p1 ≫ b2) ◁ Q2.hom ≫ B1.hom ▷ (y2 ≫ s') =
      B1.hom ▷ (q2 ≫ y3) ≫ (b1 ≫ q1) ◁ Q2.hom := whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ (pc ◁ u3.hom ≫ τ.inv ▷ (x3 ≫ h3)) ⊗≫ p1 ◁ P2.hom ▷ h3 ⊗≫
          (P1.hom ▷ (t' ≫ h3) ≫ (x1 ≫ t) ◁ n2.inv) ⊗≫ x1 ◁ n1.inv ▷ s' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫
          p1 ◁ (p2 ◁ u3.hom ≫ (α_ _ _ _).inv ≫ P2.hom ▷ h3 ≫ (α_ _ _ _).hom ≫ x2 ◁ n2.inv) ⊗≫
          P1.hom ▷ (h2 ≫ s') ⊗≫ x1 ◁ n1.inv ▷ s' ⊗≫ 𝟙 _ := by
        rw [e1, ← e2]; bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫ (p1 ≫ b2) ◁ Q2.hom ⊗≫
          (p1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n1.inv) ▷ s' ⊗≫
          𝟙 _ := by
        rw [hθ']; bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫
          ((p1 ≫ b2) ◁ Q2.hom ≫ B1.hom ▷ (y2 ≫ s')) ⊗≫ b1 ◁ Q1.hom ▷ s' ⊗≫
          u1.hom ▷ s ▷ s' ⊗≫ 𝟙 _ := by
        rw [hθ]; bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫ B1.hom ▷ q2 ▷ y3 ⊗≫
          b1 ◁ ((τs.hom ≫ τs.inv) ▷ y3) ⊗≫ b1 ◁ q1 ◁ Q2.hom ⊗≫ b1 ◁ Q1.hom ▷ s' ⊗≫
          u1.hom ▷ s ▷ s' ⊗≫ 𝟙 _ := by
        rw [e3, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = _ := by bicategory

/-- The braiding square of a tensor of composite 1-cells, from the braiding squares of the
factors and the tensorators. -/
theorem aux3_bNat_comp {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (θ' : SymmetricMonoidalTransformationData H₂ H₃) (A B : M) :
    (Sm'.braiding.bNat (θ.app A ≫ θ'.app A) (θ.app B ≫ θ'.app B)).hom =
      (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app B) (θ'.app B)).inv ▷
          Sm'.braiding.bApp (H₃.obj A) (H₃.obj B) ≫ (α_ _ _ _).hom ≫
        S'.tensorHom (θ.app A) (θ.app B) ◁ (Sm'.braiding.bNat (θ'.app A) (θ'.app B)).hom ≫
        (α_ _ _ _).inv ≫
        (Sm'.braiding.bNat (θ.app A) (θ.app B)).hom ▷ S'.tensorHom (θ'.app B) (θ'.app A) ≫
        (α_ _ _ _).hom ≫ Sm'.braiding.bApp (H₁.obj A) (H₁.obj B) ◁
          (tensorator S'.tensor (θ.app B) (θ'.app B) (θ.app A) (θ'.app A)).hom := by
  have := Pseudofunctor.StrongTrans.naturality_comp_hom Sm'.braiding.hom
    (θ.app A ×ₘ θ.app B) (θ'.app A ×ₘ θ'.app B)
  refine this.trans ?_
  simp [tensorator, Braiding.bNat, Braiding.bApp, Bicategory.Prod.swap, StrictPseudofunctor.mk']
  erw [Iso.trans_inv, Iso.refl_inv, Category.comp_id]
  rfl

/-- (BTA1) for the composite of symmetric monoidal transformation data. -/
theorem law_comp_bta1 {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (θ' : SymmetricMonoidalTransformationData H₂ H₃) :
    BTA1 (compMTD θ.toMonoidalTransformationData θ'.toMonoidalTransformationData) := by
  intro A B
  have key := aux3_core_comp_bta1 (tensorator S'.tensor _ _ _ _)
    (tensorator S'.tensor _ _ _ _) (H₁.u A B) (H₂.u A B) (H₃.u A B) (θ.tensorMod A B)
    (θ'.tensorMod A B) (θ.tensorMod B A) (θ'.tensorMod B A)
    (θ.naturality (Sm.braiding.bApp A B)) (θ'.naturality (Sm.braiding.bApp A B))
    (Sm'.braiding.bNat (θ.app A) (θ.app B)) (Sm'.braiding.bNat (θ'.app A) (θ'.app B))
    ((compMTD θ.toMonoidalTransformationData θ'.toMonoidalTransformationData).naturality
      (Sm.braiding.bApp A B))
    (by simp [compMTD, Pseudofunctor.StrongTrans.vcomp]; rfl) (θ.bta1 A B) (θ'.bta1 A B)
  rw [← aux3_bNat_comp θ θ' A B] at key
  exact key

/-- The identity symmetric monoidal transformation data of `H`. -/
def idData (H : SymmetricMonoidalHomomorphismData Sm Sm') :
    SymmetricMonoidalTransformationData H H where
  toMonoidalTransformationData := idMTD H.toMonoidalHomomorphismData
  bta1 := law_id_bta1 H

/-- The composite symmetric monoidal transformation data `θ ≫ θ'`. -/
def compData {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (θ' : SymmetricMonoidalTransformationData H₂ H₃) :
    SymmetricMonoidalTransformationData H₁ H₃ where
  toMonoidalTransformationData :=
    compMTD θ.toMonoidalTransformationData θ'.toMonoidalTransformationData
  bta1 := law_comp_bta1 θ θ'

/-- The components of `idData`. -/
@[simp]
theorem idData_app (H : SymmetricMonoidalHomomorphismData Sm Sm') (A : M) :
    (idData H).app A = 𝟙 (H.obj A) := rfl

/-- The components of `compData`. -/
@[simp]
theorem compData_app {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (θ' : SymmetricMonoidalTransformationData H₂ H₃) (A : M) :
    (compData θ θ').app A = θ.app A ≫ θ'.app A := rfl

/-- The components of `idMTD`. -/
@[simp]
theorem idMTD_app (H : MonoidalHomomorphismData U U') (A : M) :
    (idMTD H).app A = 𝟙 (H.obj A) := rfl

/-- The components of `compMTD`. -/
@[simp]
theorem compMTD_app {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃) (A : M) :
    (compMTD θ θ').app A = θ.app A ≫ θ'.app A := rfl

end Transformations

section Helpers

/-- `⊗` of composite 2-cells is the composite of the `⊗`s. -/
@[simp]
theorem tensor_map₂_prod_comp {X X' Y Y' : M'} {f f' f'' : X ⟶ X'} {g g' g'' : Y ⟶ Y'}
    (a : f ⟶ f') (a' : f' ⟶ f'') (b : g ⟶ g') (b' : g' ⟶ g'') :
    S'.tensor.map₂ ((a ≫ a') ×ₘ (b ≫ b')) =
      S'.tensor.map₂ (a ×ₘ b : f ×ₘ g ⟶ f' ×ₘ g') ≫
        S'.tensor.map₂ (a' ×ₘ b' : f' ×ₘ g' ⟶ f'' ×ₘ g'') := by
  rw [← S'.tensor.map₂_comp]; rfl

/-- `⊗` of identity 2-cells is the identity. -/
@[simp]
theorem tensor_map₂_prod_id {X X' Y Y' : M'} (f : X ⟶ X') (g : Y ⟶ Y') :
    S'.tensor.map₂ (𝟙 f ×ₘ 𝟙 g) = 𝟙 (S'.tensorHom f g) := by
  rw [← S'.tensor.map₂_id]; rfl

end Helpers

section Modifications

variable {H₁ H₂ H₃ H₄ : MonoidalHomomorphismData U U'}

/-- Two monoidal modifications with the same components are equal. -/
@[ext]
theorem mod_ext {θ θ' : MonoidalTransformationData H₁ H₂} {m m' : MonoidalModification θ θ'}
    (h : ∀ A, m.app A = m'.app A) : m = m' := by
  rcases m with ⟨m₁, _, _⟩
  rcases m' with ⟨m₁', _, _⟩
  obtain rfl : m₁ = m₁' := Pseudofunctor.StrongTrans.Modification.ext (funext h)
  rfl

/-- Fig. 2.14 for the identity modification. -/
theorem law_idMod_tensor_comm (θ : MonoidalTransformationData H₁ H₂) :
    TensorComm θ θ (Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans) := by
  intro A B
  erw [tensor_map₂_prod_id, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id]

/-- Fig. 2.15 for the identity modification. -/
theorem law_idMod_unit_comm (θ : MonoidalTransformationData H₁ H₂) :
    UnitComm θ θ (Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans) := by
  simp [UnitComm]

/-- The identity monoidal modification of `θ`. -/
def idMod (θ : MonoidalTransformationData H₁ H₂) : MonoidalModification θ θ where
  toModification := Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans
  tensor_comm := law_idMod_tensor_comm θ
  unit_comm := law_idMod_unit_comm θ

/-- The components of `idMod`. -/
@[simp]
theorem idMod_app (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (idMod θ).app A = 𝟙 (θ.app A) := rfl

/-- Fig. 2.14 for the vertical composite of modifications. -/
theorem law_vcompMod_tensor_comm {θ θ' θ'' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (m' : MonoidalModification θ' θ'') :
    TensorComm θ θ'' (m.toModification.vcomp m'.toModification) := by
  intro A B
  have h := m.tensor_comm A B
  have h' := m'.tensor_comm A B
  simp only [Pseudofunctor.StrongTrans.Modification.vcomp_app]
  erw [tensor_map₂_prod_comp, comp_whiskerRight, Category.assoc, h', ← Category.assoc, h,
    Category.assoc, whiskerLeft_comp]
  rfl

/-- Fig. 2.15 for the vertical composite of modifications. -/
theorem law_vcompMod_unit_comm {θ θ' θ'' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (m' : MonoidalModification θ' θ'') :
    UnitComm θ θ'' (m.toModification.vcomp m'.toModification) := by
  simp only [UnitComm, Pseudofunctor.StrongTrans.Modification.vcomp_app, whiskerLeft_comp,
    Category.assoc, m'.unit_comm, m.unit_comm]

/-- The vertical composite of monoidal modifications, componentwise. -/
def vcompMod {θ θ' θ'' : MonoidalTransformationData H₁ H₂} (m : MonoidalModification θ θ')
    (m' : MonoidalModification θ' θ'') : MonoidalModification θ θ'' where
  toModification := m.toModification.vcomp m'.toModification
  tensor_comm := law_vcompMod_tensor_comm m m'
  unit_comm := law_vcompMod_unit_comm m m'

/-- The components of `vcompMod`. -/
@[simp]
theorem vcompMod_app {θ θ' θ'' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (m' : MonoidalModification θ' θ'') (A : M) :
    (vcompMod m m').app A = m.app A ≫ m'.app A := rfl

/-- The underlying modification of the whiskering `θ ◁ m`: components `θ_A ◁ m_A`. -/
def whiskerLeftModification (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') :
    Pseudofunctor.StrongTrans.Modification (compMTD θ θ').toStrongTrans
      (compMTD θ θ'').toStrongTrans :=
  (Pseudofunctor.StrongTrans.whiskerLeft (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
    (H := H₃.toPseudofunctor) θ.toStrongTrans (θ := θ'.toStrongTrans) (ι := θ''.toStrongTrans)
    (Pseudofunctor.StrongTrans.Hom.of m.toModification)).as

/-- The components of `whiskerLeftModification`. -/
@[simp]
theorem whiskerLeftModification_app (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') (A : M) :
    (whiskerLeftModification θ m).app A = θ.app A ◁ m.app A := rfl

/-- The pasting identity behind Fig. 2.14 for `θ ◁ m`, for arbitrary cells of `M′`. -/
theorem core_whiskerLeft_tensor_comm (T : M' × M' ⥤ᵖ M') {X₁ Y₁ X₂ Y₂ X₃ Y₃ Z₁ Z₂ Z₃ : M'}
    {tA : X₁ ⟶ X₂} {tB : Y₁ ⟶ Y₂} {sA sA' : X₂ ⟶ X₃} {sB sB' : Y₂ ⟶ Y₃}
    {c₁ : T.obj (X₁, Y₁) ⟶ Z₁} {c₂ : T.obj (X₂, Y₂) ⟶ Z₂} {c₃ : T.obj (X₃, Y₃) ⟶ Z₃}
    {tZ : Z₁ ⟶ Z₂} {sZ sZ' : Z₂ ⟶ Z₃}
    (mAB : (sA ×ₘ sB : (X₂, Y₂) ⟶ (X₃, Y₃)) ⟶ sA' ×ₘ sB') (mZ : sZ ⟶ sZ')
    (P : T.map (tA ×ₘ tB) ≫ c₂ ≅ c₁ ≫ tZ) (P' : T.map (sA ×ₘ sB) ≫ c₃ ≅ c₂ ≫ sZ)
    (P'' : T.map (sA' ×ₘ sB') ≫ c₃ ≅ c₂ ≫ sZ')
    (hm : T.map₂ mAB ▷ c₃ ≫ P''.hom = P'.hom ≫ c₂ ◁ mZ) :
    T.map₂ ((tA ×ₘ tB) ◁ mAB) ▷ c₃ ≫ ((T.mapComp (tA ×ₘ tB) (sA' ×ₘ sB')).hom ▷ c₃ ≫
      (α_ _ _ _).hom ≫ T.map (tA ×ₘ tB) ◁ P''.hom ≫ (α_ _ _ _).inv ≫ P.hom ▷ sZ' ≫
      (α_ _ _ _).hom) =
    ((T.mapComp (tA ×ₘ tB) (sA ×ₘ sB)).hom ▷ c₃ ≫ (α_ _ _ _).hom ≫
      T.map (tA ×ₘ tB) ◁ P'.hom ≫ (α_ _ _ _).inv ≫ P.hom ▷ sZ ≫ (α_ _ _ _).hom) ≫
      c₁ ◁ tZ ◁ mZ := by
  rw [T.map₂_whisker_left]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hm, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- Fig. 2.14 for the whiskering `θ ◁ m`. -/
theorem law_whiskerLeftMod_tensor_comm (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') :
    TensorComm (compMTD θ θ') (compMTD θ θ'') (whiskerLeftModification θ m) := by
  intro A B
  exact core_whiskerLeft_tensor_comm S'.tensor (m.app A, m.app B) (m.app (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (m.tensor_comm A B)

/-- Fig. 2.15 for the whiskering `θ ◁ m`. -/
theorem law_whiskerLeftMod_unit_comm (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') :
    UnitComm (compMTD θ θ') (compMTD θ θ'') (whiskerLeftModification θ m) := by
  show H₁.ι.hom ◁ (θ.app U.unit ◁ m.app U.unit) ≫ ((α_ _ _ _).inv ≫
      θ.unitMod.hom ▷ θ''.app U.unit ≫ θ''.unitMod.hom) =
    (α_ _ _ _).inv ≫ θ.unitMod.hom ▷ θ'.app U.unit ≫ θ'.unitMod.hom
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, m.unit_comm]

/-- The whiskering `θ ◁ m` of monoidal modifications. -/
def whiskerLeftMod (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') :
    MonoidalModification (compMTD θ θ') (compMTD θ θ'') where
  toModification := whiskerLeftModification θ m
  tensor_comm := law_whiskerLeftMod_tensor_comm θ m
  unit_comm := law_whiskerLeftMod_unit_comm θ m

/-- The components of `whiskerLeftMod`. -/
@[simp]
theorem whiskerLeftMod_app (θ : MonoidalTransformationData H₁ H₂)
    {θ' θ'' : MonoidalTransformationData H₂ H₃} (m : MonoidalModification θ' θ'') (A : M) :
    (whiskerLeftMod θ m).app A = θ.app A ◁ m.app A := rfl

/-- The underlying modification of the whiskering `m ▷ θ''`: components `m_A ▷ θ''_A`. -/
def whiskerRightModification {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) :
    Pseudofunctor.StrongTrans.Modification (compMTD θ θ'').toStrongTrans
      (compMTD θ' θ'').toStrongTrans :=
  (Pseudofunctor.StrongTrans.whiskerRight (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
    (H := H₃.toPseudofunctor) (η := θ.toStrongTrans) (θ := θ'.toStrongTrans)
    (Pseudofunctor.StrongTrans.Hom.of m.toModification) θ''.toStrongTrans).as

/-- The components of `whiskerRightModification`. -/
@[simp]
theorem whiskerRightModification_app {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) (A : M) :
    (whiskerRightModification m θ'').app A = m.app A ▷ θ''.app A := rfl

/-- The pasting identity behind Fig. 2.14 for `m ▷ θ''`, for arbitrary cells of `M′`. -/
theorem core_whiskerRight_tensor_comm (T : M' × M' ⥤ᵖ M') {X₁ Y₁ X₂ Y₂ X₃ Y₃ Z₁ Z₂ Z₃ : M'}
    {tA tA' : X₁ ⟶ X₂} {tB tB' : Y₁ ⟶ Y₂} {sA : X₂ ⟶ X₃} {sB : Y₂ ⟶ Y₃}
    {c₁ : T.obj (X₁, Y₁) ⟶ Z₁} {c₂ : T.obj (X₂, Y₂) ⟶ Z₂} {c₃ : T.obj (X₃, Y₃) ⟶ Z₃}
    {tZ tZ' : Z₁ ⟶ Z₂} {sZ : Z₂ ⟶ Z₃}
    (mAB : (tA ×ₘ tB : (X₁, Y₁) ⟶ (X₂, Y₂)) ⟶ tA' ×ₘ tB') (mZ : tZ ⟶ tZ')
    (P : T.map (tA ×ₘ tB) ≫ c₂ ≅ c₁ ≫ tZ) (P' : T.map (tA' ×ₘ tB') ≫ c₂ ≅ c₁ ≫ tZ')
    (Q : T.map (sA ×ₘ sB) ≫ c₃ ≅ c₂ ≫ sZ)
    (hm : T.map₂ mAB ▷ c₂ ≫ P'.hom = P.hom ≫ c₁ ◁ mZ) :
    T.map₂ (mAB ▷ (sA ×ₘ sB)) ▷ c₃ ≫ ((T.mapComp (tA' ×ₘ tB') (sA ×ₘ sB)).hom ▷ c₃ ≫
      (α_ _ _ _).hom ≫ T.map (tA' ×ₘ tB') ◁ Q.hom ≫ (α_ _ _ _).inv ≫ P'.hom ▷ sZ ≫
      (α_ _ _ _).hom) =
    ((T.mapComp (tA ×ₘ tB) (sA ×ₘ sB)).hom ▷ c₃ ≫ (α_ _ _ _).hom ≫
      T.map (tA ×ₘ tB) ◁ Q.hom ≫ (α_ _ _ _).inv ≫ P.hom ▷ sZ ≫ (α_ _ _ _).hom) ≫
      c₁ ◁ mZ ▷ sZ := by
  rw [T.map₂_whisker_right]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hm,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- Fig. 2.14 for the whiskering `m ▷ θ''`. -/
theorem law_whiskerRightMod_tensor_comm {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) :
    TensorComm (compMTD θ θ'') (compMTD θ' θ'') (whiskerRightModification m θ'') := by
  intro A B
  exact core_whiskerRight_tensor_comm S'.tensor (m.app A, m.app B) (m.app (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (m.tensor_comm A B)

/-- Fig. 2.15 for the whiskering `m ▷ θ''`. -/
theorem law_whiskerRightMod_unit_comm {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) :
    UnitComm (compMTD θ θ'') (compMTD θ' θ'') (whiskerRightModification m θ'') := by
  show H₁.ι.hom ◁ (m.app U.unit ▷ θ''.app U.unit) ≫ ((α_ _ _ _).inv ≫
      θ'.unitMod.hom ▷ θ''.app U.unit ≫ θ''.unitMod.hom) =
    (α_ _ _ _).inv ≫ θ.unitMod.hom ▷ θ''.app U.unit ≫ θ''.unitMod.hom
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, m.unit_comm]

/-- The whiskering `m ▷ θ''` of monoidal modifications. -/
def whiskerRightMod {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) :
    MonoidalModification (compMTD θ θ'') (compMTD θ' θ'') where
  toModification := whiskerRightModification m θ''
  tensor_comm := law_whiskerRightMod_tensor_comm m θ''
  unit_comm := law_whiskerRightMod_unit_comm m θ''

/-- The components of `whiskerRightMod`. -/
@[simp]
theorem whiskerRightMod_app {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') (θ'' : MonoidalTransformationData H₂ H₃) (A : M) :
    (whiskerRightMod m θ'').app A = m.app A ▷ θ''.app A := rfl

/-- An invertible modification `θ ≅ θ'` of the underlying strong transformations. -/
abbrev STIso (θ θ' : MonoidalTransformationData H₁ H₂) : Type _ :=
  Iso (C := H₁.toPseudofunctor ⟶ H₂.toPseudofunctor) θ.toStrongTrans θ'.toStrongTrans

/-- Fig. 2.14 for the inverse of an invertible modification `e` that satisfies it. -/
theorem law_inv_tensor_comm {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ') (h : TensorComm θ θ' e.hom.as) :
    TensorComm θ' θ e.inv.as := by
  intro A B
  have hom_inv : ∀ X, e.hom.as.app X ≫ e.inv.as.app X = 𝟙 _ :=
    fun X => congrArg (fun m => m.as.app X) e.hom_inv_id
  have inv_hom : ∀ X, e.inv.as.app X ≫ e.hom.as.app X = 𝟙 _ :=
    fun X => congrArg (fun m => m.as.app X) e.inv_hom_id
  have key : (θ.tensorMod A B).hom = S'.tensor.map₂ (e.hom.as.app A ×ₘ e.hom.as.app B) ▷
      H₂.χ.hom.app (A, B) ≫ (θ'.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁
        e.inv.as.app (S.tensorObj A B) := by
    have e1 : (θ.tensorMod A B).hom = (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁
        (e.hom.as.app (S.tensorObj A B) ≫ e.inv.as.app (S.tensorObj A B)) := by
      erw [hom_inv, whiskerLeft_id, Category.comp_id]
    exact e1.trans (by erw [whiskerLeft_comp, ← Category.assoc, ← h A B, Category.assoc]; rfl)
  erw [key, ← Category.assoc, ← comp_whiskerRight, ← tensor_map₂_prod_comp, inv_hom, inv_hom,
    tensor_map₂_prod_id, id_whiskerRight, Category.id_comp]
  rfl

/-- Fig. 2.15 for the inverse of an invertible modification `e` that satisfies it. -/
theorem law_inv_unit_comm {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ') (h : UnitComm θ θ' e.hom.as) :
    UnitComm θ' θ e.inv.as := by
  unfold UnitComm at h ⊢
  have e' : e.inv.as.app U.unit ≫ e.hom.as.app U.unit = 𝟙 _ :=
    congrArg (fun m => m.as.app U.unit) e.inv_hom_id
  rw [← h, ← Category.assoc, ← whiskerLeft_comp, e', whiskerLeft_id, Category.id_comp]

/-- A monoidal modification from an invertible modification satisfying Figs. 2.14–2.15. -/
def modOfIso {θ θ' : MonoidalTransformationData H₁ H₂} (e : STIso θ θ')
    (ht : TensorComm θ θ' e.hom.as) (hu : UnitComm θ θ' e.hom.as) :
    MonoidalModification θ θ' where
  toModification := e.hom.as
  tensor_comm := ht
  unit_comm := hu

/-- The inverse monoidal modification of `modOfIso`. -/
def modOfIsoInv {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ')
    (ht : TensorComm θ θ' e.hom.as) (hu : UnitComm θ θ' e.hom.as) :
    MonoidalModification θ' θ where
  toModification := e.inv.as
  tensor_comm := law_inv_tensor_comm e ht
  unit_comm := law_inv_unit_comm e hu

/-- The components of `modOfIso`. -/
@[simp]
theorem modOfIso_app {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ') (ht : TensorComm θ θ' e.hom.as)
    (hu : UnitComm θ θ' e.hom.as) (A : M) : (modOfIso e ht hu).app A = e.hom.as.app A := rfl

/-- The components of `modOfIsoInv`. -/
@[simp]
theorem modOfIsoInv_app {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ') (ht : TensorComm θ θ' e.hom.as)
    (hu : UnitComm θ θ' e.hom.as) (A : M) : (modOfIsoInv e ht hu).app A = e.inv.as.app A := rfl

/-- The associator of strong transformations, for the composites `compMTD`. -/
abbrev assocIso (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (θ'' : MonoidalTransformationData H₃ H₄) :
    STIso (compMTD (compMTD θ θ') θ'') (compMTD θ (compMTD θ' θ'')) :=
  Pseudofunctor.StrongTrans.associator (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
    (H := H₃.toPseudofunctor) (I := H₄.toPseudofunctor) θ.toStrongTrans θ'.toStrongTrans
    θ''.toStrongTrans

/-- The components of `assocIso`. -/
@[simp]
theorem assocIso_hom_app (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (θ'' : MonoidalTransformationData H₃ H₄) (A : M) :
    (assocIso θ θ' θ'').hom.as.app A = (α_ (θ.app A) (θ'.app A) (θ''.app A)).hom := rfl

/-- The components of the inverse of `assocIso`. -/
@[simp]
theorem assocIso_inv_app (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (θ'' : MonoidalTransformationData H₃ H₄) (A : M) :
    (assocIso θ θ' θ'').inv.as.app A = (α_ (θ.app A) (θ'.app A) (θ''.app A)).inv := rfl

/-- The pasting identity behind Fig. 2.14 for the associator, for arbitrary cells of `M′`. -/
theorem core_associator_tensor_comm {C : Type*} [Bicategory C] (T : C ⥤ᵖ M') {p₁ p₂ p₃ p₄ : C}
    {Z₁ Z₂ Z₃ Z₄ : M'} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (h : p₃ ⟶ p₄) {c₁ : T.obj p₁ ⟶ Z₁}
    {c₂ : T.obj p₂ ⟶ Z₂} {c₃ : T.obj p₃ ⟶ Z₃} {c₄ : T.obj p₄ ⟶ Z₄} {tZ : Z₁ ⟶ Z₂}
    {sZ : Z₂ ⟶ Z₃} {rZ : Z₃ ⟶ Z₄} (P : T.map f ≫ c₂ ≅ c₁ ≫ tZ) (Q : T.map g ≫ c₃ ≅ c₂ ≫ sZ)
    (R : T.map h ≫ c₄ ≅ c₃ ≫ rZ) :
    T.map₂ (α_ f g h).hom ▷ c₄ ≫ ((T.mapComp f (g ≫ h)).hom ▷ c₄ ≫ (α_ _ _ _).hom ≫
      T.map f ◁ ((T.mapComp g h).hom ▷ c₄ ≫ (α_ _ _ _).hom ≫ T.map g ◁ R.hom ≫
        (α_ _ _ _).inv ≫ Q.hom ▷ rZ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ P.hom ▷ (sZ ≫ rZ) ≫ (α_ _ _ _).hom) =
    ((T.mapComp (f ≫ g) h).hom ▷ c₄ ≫ (α_ _ _ _).hom ≫ T.map (f ≫ g) ◁ R.hom ≫
      (α_ _ _ _).inv ≫ ((T.mapComp f g).hom ▷ c₃ ≫ (α_ _ _ _).hom ≫ T.map f ◁ Q.hom ≫
        (α_ _ _ _).inv ≫ P.hom ▷ sZ ≫ (α_ _ _ _).hom) ▷ rZ ≫ (α_ _ _ _).hom) ≫
      c₁ ◁ (α_ tZ sZ rZ).hom := by
  have key : T.map₂ (α_ f g h).hom ≫ (T.mapComp f (g ≫ h)).hom ≫
      T.map f ◁ (T.mapComp g h).hom =
      (T.mapComp (f ≫ g) h).hom ≫ (T.mapComp f g).hom ▷ T.map h ≫ (α_ _ _ _).hom := by
    rw [Pseudofunctor.mapComp_assoc_right_hom, ← T.map₂_comp_assoc, Iso.hom_inv_id,
      T.map₂_id, Category.id_comp]
  have keyW := congrArg (· ▷ c₄) key
  simp only [comp_whiskerRight] at keyW
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_middle_assoc, reassoc_of% keyW]
  conv_rhs => rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]
  congr 2
  bicategory

/-- Fig. 2.14 for the associator. -/
theorem law_associator_tensor_comm (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (θ'' : MonoidalTransformationData H₃ H₄) :
    TensorComm _ _ (assocIso θ θ' θ'').hom.as := by
  intro A B
  exact core_associator_tensor_comm S'.tensor _ _ _ (θ.tensorMod A B) (θ'.tensorMod A B)
    (θ''.tensorMod A B)

/-- Fig. 2.15 for the associator. -/
theorem law_associator_unit_comm (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (θ'' : MonoidalTransformationData H₃ H₄) :
    UnitComm _ _ (assocIso θ θ' θ'').hom.as := by
  show H₁.ι.hom ◁ (α_ (θ.app U.unit) (θ'.app U.unit) (θ''.app U.unit)).hom ≫
      ((α_ H₁.ι.hom (θ.app U.unit) (θ'.app U.unit ≫ θ''.app U.unit)).inv ≫
        θ.unitMod.hom ▷ (θ'.app U.unit ≫ θ''.app U.unit) ≫
        ((α_ H₂.ι.hom (θ'.app U.unit) (θ''.app U.unit)).inv ≫ θ'.unitMod.hom ▷ θ''.app U.unit ≫
          θ''.unitMod.hom)) =
    (α_ H₁.ι.hom (θ.app U.unit ≫ θ'.app U.unit) (θ''.app U.unit)).inv ≫
      ((α_ H₁.ι.hom (θ.app U.unit) (θ'.app U.unit)).inv ≫ θ.unitMod.hom ▷ θ'.app U.unit ≫
        θ'.unitMod.hom) ▷ θ''.app U.unit ≫ θ''.unitMod.hom
  simp

/-- The left unitor of strong transformations, for `compMTD (idMTD H₁) θ`. -/
abbrev leftUnitorIso (θ : MonoidalTransformationData H₁ H₂) :
    STIso (compMTD (idMTD H₁) θ) θ :=
  Pseudofunctor.StrongTrans.leftUnitor (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
    θ.toStrongTrans

/-- The components of `leftUnitorIso`. -/
@[simp]
theorem leftUnitorIso_hom_app (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (leftUnitorIso θ).hom.as.app A = (λ_ (θ.app A)).hom := rfl

/-- The components of the inverse of `leftUnitorIso`. -/
@[simp]
theorem leftUnitorIso_inv_app (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (leftUnitorIso θ).inv.as.app A = (λ_ (θ.app A)).inv := rfl

/-- The pasting identity behind Fig. 2.14 for the left unitor, for arbitrary cells of `M′`. -/
theorem core_leftUnitor_tensor_comm (T : M' × M' ⥤ᵖ M') {X₁ Y₁ X₂ Y₂ Z₁ Z₂ : M'}
    {tA : X₁ ⟶ X₂} {tB : Y₁ ⟶ Y₂} {c₁ : T.obj (X₁, Y₁) ⟶ Z₁} {c₂ : T.obj (X₂, Y₂) ⟶ Z₂}
    {tZ : Z₁ ⟶ Z₂} (P : T.map (tA ×ₘ tB) ≫ c₂ ≅ c₁ ≫ tZ) :
    T.map₂ (λ_ (tA ×ₘ tB : (X₁, Y₁) ⟶ (X₂, Y₂))).hom ▷ c₂ ≫ P.hom =
    ((T.mapComp (𝟙 (X₁, Y₁)) (tA ×ₘ tB)).hom ▷ c₂ ≫ (α_ _ _ _).hom ≫
      T.map (𝟙 (X₁, Y₁)) ◁ P.hom ≫ (α_ _ _ _).inv ≫
      ((T.mapId (X₁, Y₁)).hom ▷ c₁ ≫ (λ_ c₁).hom ≫ (ρ_ c₁).inv) ▷ tZ ≫ (α_ _ _ _).hom) ≫
      c₁ ◁ (λ_ tZ).hom := by
  rw [Pseudofunctor.mapComp_id_left_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [whiskerRight_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc ((T.mapId _).inv ▷ c₁), ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, id_whiskerRight, Category.id_comp]
  congr 1
  bicategory

/-- Fig. 2.14 for the left unitor. -/
theorem law_leftUnitor_tensor_comm (θ : MonoidalTransformationData H₁ H₂) :
    TensorComm _ _ (leftUnitorIso θ).hom.as := by
  intro A B
  exact core_leftUnitor_tensor_comm S'.tensor (θ.tensorMod A B)

/-- Fig. 2.15 for the left unitor. -/
theorem law_leftUnitor_unit_comm (θ : MonoidalTransformationData H₁ H₂) :
    UnitComm _ _ (leftUnitorIso θ).hom.as := by
  show H₁.ι.hom ◁ (λ_ (θ.app U.unit)).hom ≫ θ.unitMod.hom =
    (α_ H₁.ι.hom (𝟙 _) (θ.app U.unit)).inv ≫ (ρ_ H₁.ι.hom).hom ▷ θ.app U.unit ≫ θ.unitMod.hom
  simp

/-- The right unitor of strong transformations, for `compMTD θ (idMTD H₂)`. -/
abbrev rightUnitorIso (θ : MonoidalTransformationData H₁ H₂) :
    STIso (compMTD θ (idMTD H₂)) θ :=
  Pseudofunctor.StrongTrans.rightUnitor (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor)
    θ.toStrongTrans

/-- The components of `rightUnitorIso`. -/
@[simp]
theorem rightUnitorIso_hom_app (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (rightUnitorIso θ).hom.as.app A = (ρ_ (θ.app A)).hom := rfl

/-- The components of the inverse of `rightUnitorIso`. -/
@[simp]
theorem rightUnitorIso_inv_app (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (rightUnitorIso θ).inv.as.app A = (ρ_ (θ.app A)).inv := rfl

/-- The pasting identity behind Fig. 2.14 for the right unitor, for arbitrary cells of `M′`. -/
theorem core_rightUnitor_tensor_comm (T : M' × M' ⥤ᵖ M') {X₁ Y₁ X₂ Y₂ Z₁ Z₂ : M'}
    {tA : X₁ ⟶ X₂} {tB : Y₁ ⟶ Y₂} {c₁ : T.obj (X₁, Y₁) ⟶ Z₁} {c₂ : T.obj (X₂, Y₂) ⟶ Z₂}
    {tZ : Z₁ ⟶ Z₂} (P : T.map (tA ×ₘ tB) ≫ c₂ ≅ c₁ ≫ tZ) :
    T.map₂ (ρ_ (tA ×ₘ tB : (X₁, Y₁) ⟶ (X₂, Y₂))).hom ▷ c₂ ≫ P.hom =
    ((T.mapComp (tA ×ₘ tB) (𝟙 (X₂, Y₂))).hom ▷ c₂ ≫ (α_ _ _ _).hom ≫
      T.map (tA ×ₘ tB) ◁ ((T.mapId (X₂, Y₂)).hom ▷ c₂ ≫ (λ_ c₂).hom ≫ (ρ_ c₂).inv) ≫
      (α_ _ _ _).inv ≫ P.hom ▷ 𝟙 Z₂ ≫ (α_ _ _ _).hom) ≫
      c₁ ◁ (ρ_ tZ).hom := by
  rw [Pseudofunctor.mapComp_id_right_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  congr 1
  bicategory

/-- Fig. 2.14 for the right unitor. -/
theorem law_rightUnitor_tensor_comm (θ : MonoidalTransformationData H₁ H₂) :
    TensorComm _ _ (rightUnitorIso θ).hom.as := by
  intro A B
  exact core_rightUnitor_tensor_comm S'.tensor (θ.tensorMod A B)

/-- Fig. 2.15 for the right unitor. -/
theorem law_rightUnitor_unit_comm (θ : MonoidalTransformationData H₁ H₂) :
    UnitComm _ _ (rightUnitorIso θ).hom.as := by
  show H₁.ι.hom ◁ (ρ_ (θ.app U.unit)).hom ≫ θ.unitMod.hom =
    (α_ H₁.ι.hom (θ.app U.unit) (𝟙 _)).inv ≫ θ.unitMod.hom ▷ 𝟙 _ ≫ (ρ_ H₂.ι.hom).hom
  simp

end Modifications

section Bicat

variable {H₁ H₂ H₃ H₄ : SymmetricMonoidalHomomorphismData Sm Sm'}

/-- The hom-categories of SymBicat(M, M′): symmetric monoidal modifications, identities and
vertical composites componentwise. -/
@[instance_reducible]
def symHomCategory (H₁ H₂ : SymmetricMonoidalHomomorphismData Sm Sm') :
    Category (SymmetricMonoidalTransformationData H₁ H₂) where
  Hom θ θ' := MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData
  id θ := idMod θ.toMonoidalTransformationData
  comp m m' := vcompMod m m'
  id_comp _ := mod_ext fun _ => by simp
  comp_id _ := mod_ext fun _ => by simp
  assoc _ _ _ := mod_ext fun _ => by simp

/-- The components of identities in `symHomCategory`. -/
@[simp]
theorem symHom_id_app (θ : SymmetricMonoidalTransformationData H₁ H₂) (A : M) :
    (@CategoryStruct.id _ (symHomCategory H₁ H₂).toCategoryStruct θ).app A = 𝟙 (θ.app A) :=
  rfl

/-- The components of composites in `symHomCategory`. -/
@[simp]
theorem symHom_comp_app {θ θ' θ'' : SymmetricMonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
        (m' : MonoidalModification θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData)
    (A : M) :
    (@CategoryStruct.comp _ (symHomCategory H₁ H₂).toCategoryStruct θ θ' θ'' m m').app A =
      m.app A ≫ m'.app A := rfl

/-- The invertible 2-cell of SymBicat(M, M′) from an invertible modification of the underlying
strong transformations satisfying Figs. 2.14–2.15. -/
def isoOfSTIso {θ θ' : SymmetricMonoidalTransformationData H₁ H₂}
    (e : STIso θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (ht : TensorComm _ _ e.hom.as) (hu : UnitComm _ _ e.hom.as) :
    @Iso _ (symHomCategory H₁ H₂) θ θ' :=
  @Iso.mk _ (symHomCategory H₁ H₂) _ _ (modOfIso e ht hu) (modOfIsoInv e ht hu)
    (mod_ext fun A => congrArg (fun m => m.as.app A) e.hom_inv_id)
    (mod_ext fun A => congrArg (fun m => m.as.app A) e.inv_hom_id)

/-- The bicategory SymBicat(M, M′): objects symmetric monoidal homomorphism data, 1-cells the
symmetric monoidal transformation data with `idData`, `compData`, 2-cells the symmetric
monoidal modifications, whiskerings, associator and unitors componentwise. -/
@[instance_reducible]
def symBicategory :
    Bicategory.{max u₁ w₂, max u₁ v₁ v₂ w₂} (SymmetricMonoidalHomomorphismData Sm Sm') where
  Hom H₁ H₂ := SymmetricMonoidalTransformationData H₁ H₂
  id H := idData H
  comp θ θ' := compData θ θ'
  homCategory := symHomCategory
  whiskerLeft θ _ _ m := whiskerLeftMod θ.toMonoidalTransformationData m
  whiskerRight m θ := whiskerRightMod m θ.toMonoidalTransformationData
  associator θ θ' θ'' := isoOfSTIso (θ := compData (compData θ θ') θ'')
    (θ' := compData θ (compData θ' θ''))
    (assocIso θ.toMonoidalTransformationData θ'.toMonoidalTransformationData
      θ''.toMonoidalTransformationData)
    (law_associator_tensor_comm _ _ _) (law_associator_unit_comm _ _ _)
  leftUnitor θ := isoOfSTIso (θ := compData (idData _) θ) (θ' := θ)
    (leftUnitorIso θ.toMonoidalTransformationData)
    (law_leftUnitor_tensor_comm _) (law_leftUnitor_unit_comm _)
  rightUnitor θ := isoOfSTIso (θ := compData θ (idData _)) (θ' := θ)
    (rightUnitorIso θ.toMonoidalTransformationData)
    (law_rightUnitor_tensor_comm _) (law_rightUnitor_unit_comm _)
  whiskerLeft_id := by intros; exact mod_ext fun _ => Bicategory.whiskerLeft_id _ _
  whiskerLeft_comp := by intros; exact mod_ext fun _ => Bicategory.whiskerLeft_comp _ _ _
  id_whiskerLeft := by intros; exact mod_ext fun _ => Bicategory.id_whiskerLeft _
  comp_whiskerLeft := by intros; exact mod_ext fun _ => Bicategory.comp_whiskerLeft _ _ _
  id_whiskerRight := by intros; exact mod_ext fun _ => Bicategory.id_whiskerRight _ _
  comp_whiskerRight := by intros; exact mod_ext fun _ => Bicategory.comp_whiskerRight _ _ _
  whiskerRight_id := by intros; exact mod_ext fun _ => Bicategory.whiskerRight_id _
  whiskerRight_comp := by intros; exact mod_ext fun _ => Bicategory.whiskerRight_comp _ _ _
  whisker_assoc := by intros; exact mod_ext fun _ => Bicategory.whisker_assoc _ _ _
  whisker_exchange := by intros; exact mod_ext fun _ => Bicategory.whisker_exchange _ _
  pentagon := by intros; exact mod_ext fun _ => Bicategory.pentagon _ _ _ _
  triangle := by intros; exact mod_ext fun _ => Bicategory.triangle _ _

end Bicat

end SymBicatGeneral
