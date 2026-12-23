/-
The second axiom of a monoidal homomorphism as a relation between pasted squares.
-/
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.Lemmas.Bicategory.MateSquare

/-!
# (HTA2) as a relation between squares

The three squares of the unit axiom: `unitFirst` is the mate `δSquare` of `δ` tensored with an
object, `unitMiddle` is `ω` transported along `ι` by `ωSquareAt` and `unitLast` is `γ` tensored
with an object.  (HTA2) says that their pasting commutes, with the middle 2-unitor of the target
and the image of that of the source, with the unit square of `χ` (`hta2_iff`).
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The square of a 1-cell between two identities. -/
def unitSquare {D : Type u} [Bicategory.{w, v} D] {a b : D} (x : a ⟶ b) : 𝟙 a ≫ x ≅ x ≫ 𝟙 b :=
  λ_ x ≪≫ (ρ_ x).symm

section Pastings

variable {D : Type*} [Bicategory D]

/-- The pasting of the unit axiom, over plain cells. -/
theorem core_unitPasting
    {P₀ P₁ P₂ P₃ A₁ A₂ B₁ B₂ G₀ G₁ G₂ G₃ : D}
    {W : P₀ ⟶ P₀} {χ : P₀ ⟶ G₀} {x₁ : P₁ ⟶ A₁} {y₁ : A₁ ⟶ B₁} {z₁ : B₁ ⟶ G₁} {x₂ : P₂ ⟶ A₂}
    {y₂ : A₂ ⟶ B₂} {z₂ : B₂ ⟶ G₂} {W' : P₃ ⟶ P₃} {χ' : P₃ ⟶ G₃} {X₁ : P₁ ⟶ B₁} {X₂ : P₂ ⟶ B₂}
    {q₁ : G₀ ⟶ G₁} {q₂ : G₁ ⟶ G₂} {q₃ : G₂ ⟶ G₃} {p₁ : P₀ ⟶ P₁} {p₂ : P₁ ⟶ P₂} {p₃ : P₂ ⟶ P₃}
    {r₁ r₁' : P₀ ⟶ B₁} {r₃ r₃' : B₂ ⟶ P₃} {aM : A₁ ⟶ A₂} (U : W ≅ 𝟙 P₀) (U' : W' ≅ 𝟙 P₃)
    (s₁ : x₁ ≫ y₁ ≅ X₁) (s₂ : x₂ ≫ y₂ ≅ X₂)
    (ν₁ : r₁' ≫ z₁ ≅ χ ≫ q₁) (c₁ : r₁' ≅ r₁) (J₁ : r₁ ≅ p₁ ≫ x₁ ≫ y₁)
    (ω : y₁ ≫ z₁ ≫ q₂ ≅ aM ≫ y₂ ≫ z₂) (aN : x₁ ≫ aM ≅ p₂ ≫ x₂)
    (ν₃ : r₃' ≫ χ' ≅ z₂ ≫ q₃) (c₃ : r₃' ≅ r₃) (J₃ : p₃ ≅ x₂ ≫ y₂ ≫ r₃)
    {N₁ : p₁ ≫ X₁ ≅ W ≫ r₁} {N₃ : p₃ ≫ W' ≅ X₂ ≫ r₃} {σ₁ : p₁ ≫ X₁ ≅ W ≫ r₁'}
    {σ₃ : p₃ ≫ W' ≅ X₂ ≫ r₃'} (hσ₁ : σ₁ = N₁ ≪≫ whiskerLeftIso W c₁.symm)
    (hσ₃ : σ₃ = N₃ ≪≫ whiskerLeftIso X₂ c₃.symm)
    (h₁ : J₁.hom ≫ p₁ ◁ s₁.hom = (λ_ r₁).inv ≫ U.inv ▷ r₁ ≫ N₁.inv)
    (h₃ : s₂.hom ▷ r₃ ≫ N₃.inv =
      (α_ _ _ _).hom ≫ J₃.inv ≫ (ρ_ p₃).inv ≫ p₃ ◁ U'.inv) :
    (𝟙 (χ ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫
      (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
      J₁.hom ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
      (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
      p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
      (p₁ ≫ p₂ ≫ x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ χ') ⊗≫
      (p₁ ≫ p₂) ◁ J₃.inv ▷ χ' ⊗≫ 𝟙 ((p₁ ≫ p₂ ≫ p₃) ≫ χ')) =
    (sqVPaste (conjSquare (pasteNat σ₁ ν₁) (whiskerRightIso U χ ≪≫ λ_ χ) (Iso.refl _))
      (sqVPaste (conjSquare (pasteNat aN.symm (ω.symm ≪≫ (α_ _ _ _).symm))
          ((α_ x₁ y₁ z₁).symm ≪≫ whiskerRightIso s₁ z₁)
          ((α_ x₂ y₂ z₂).symm ≪≫ whiskerRightIso s₂ z₂))
        (conjSquare (pasteNat σ₃ ν₃) (Iso.refl _) (whiskerRightIso U' χ' ≪≫ λ_ χ')))).inv := by
  subst hσ₁ hσ₃
  simp only [sqVPaste, pasteNat, conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, id_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (U.inv ▷ (χ ≫ q₁) ≫ W ◁ (ν₁.inv ≫ c₁.hom ▷ z₁)) ▷ (q₂ ≫ q₃) ⊗≫
          N₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ s₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ (s₂.hom ▷ (z₂ ≫ q₃) ≫ X₂ ◁ (ν₃.inv ≫ c₃.hom ▷ χ')) ⊗≫
          (p₁ ≫ p₂) ◁ N₃.inv ▷ χ' ⊗≫
          (p₁ ≫ p₂ ≫ p₃) ◁ U'.hom ▷ χ' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
          ((λ_ r₁).inv ≫ U.inv ▷ r₁ ≫ N₁.inv) ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ s₁.inv ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ ((x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ χ')) ⊗≫
          (p₁ ≫ p₂) ◁ (s₂.hom ▷ r₃ ≫ N₃.inv) ▷ χ' ⊗≫
          (p₁ ≫ p₂ ≫ p₃) ◁ U'.hom ▷ χ' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange s₂.hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (ν₁.inv ≫ c₁.hom ▷ z₁) ▷ (q₂ ≫ q₃) ⊗≫
          J₁.hom ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫
          p₁ ◁ (s₁.hom ≫ s₁.inv) ▷ (z₁ ≫ q₂ ≫ q₃) ⊗≫ (p₁ ≫ x₁) ◁ ω.hom ▷ q₃ ⊗≫
          p₁ ◁ aN.hom ▷ (y₂ ≫ z₂ ≫ q₃) ⊗≫
          (p₁ ≫ p₂) ◁ ((x₂ ≫ y₂) ◁ (ν₃.inv ≫ c₃.hom ▷ χ')) ⊗≫
          (p₁ ≫ p₂) ◁ J₃.inv ▷ χ' ⊗≫
          (p₁ ≫ p₂ ≫ p₃) ◁ (U'.inv ≫ U'.hom) ▷ χ' ⊗≫ 𝟙 _ := by
      rw [← h₁, h₃]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory

/-- The inverse of the mate of a right unit cell, over plain cells. -/
theorem core_mate_unit {P Q R G : D} {rI : P ⟶ Q} {rA : Q ⟶ P} {t : Q ⟶ R} {c : R ⟶ G}
    {hR : G ⟶ P} {hI : P ⟶ G} (ε : rI ≫ rA ≅ 𝟙 P) (δ : t ≫ c ≫ hR ≅ rA) (η : hR ≫ hI ≅ 𝟙 G) :
    (mateSquare η.symm ε (ρ_ rA ≪≫ δ.symm ≪≫ (α_ t c hR).symm)).inv = (λ_ hI).hom ≫
      ((λ_ hI).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerRightIso δ.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ η ≪≫ ρ_ _))).hom := by
  simp only [mateSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- A left unit cell as a square against the cell. -/
theorem core_gamma_merge {P Q R G : D} {p : P ⟶ G} {t : P ⟶ Q} {c : Q ⟶ R} {h : R ⟶ G}
    (γ : p ≅ t ≫ c ≫ h) :
    (Iso.refl (t ≫ c)).hom ▷ h ≫ (ρ_ p ≪≫ γ ≪≫ (α_ t c h).symm).inv =
      (α_ _ _ _).hom ≫ γ.symm.symm.inv ≫ (ρ_ p).inv := by
  simp

/-- A 2-cell to an identity after a 1-cell. -/
theorem core_whisker_unit {a b : D} {x : a ⟶ b} {q : b ⟶ b} (t : q ⟶ 𝟙 b) :
    𝟙 (x ≫ q) ⊗≫ x ◁ t ⊗≫ 𝟙 x = x ◁ t ≫ (ρ_ x).hom := by
  bicategory

/-- The image of a unit given by its inverse. -/
theorem mapUnitIso_symm {E : Type*} [Bicategory E] (F : E ⥤ᵖ D) {a b : E} {l : a ⟶ b} {r : b ⟶ a}
    (η : l ≫ r ≅ 𝟙 a) :
    F.mapUnitIso η.symm = ((F.mapComp l r).symm ≪≫ F.map₂Iso η ≪≫ F.mapId a).symm := by
  ext
  simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]

/-- The image of a 2-cell to three 1-cells through a merge of the last two. -/
theorem core_tensor_unit_left {D₂ : Type*} [Bicategory D₂] (T : D₂ ⥤ᵖ D) {a a' b c : D₂}
    {r : a ⟶ c} {p : a ⟶ a'} {x : a' ⟶ b} {y : b ⟶ c} {X : a' ⟶ c} (e : r ⟶ p ≫ x ≫ y)
    (u : x ≫ y ⟶ X) (σ : 𝟙 a ≫ r ⟶ p ≫ X) (h : e ≫ p ◁ u = (λ_ r).inv ≫ σ) :
    (T.map₂ e ≫ (T.mapComp p (x ≫ y)).hom ≫ T.map p ◁ (T.mapComp x y).hom) ≫
        T.map p ◁ ((T.mapComp x y).inv ≫ T.map₂ u) =
      (λ_ (T.map r)).inv ≫ (T.mapId a).inv ▷ T.map r ≫
        (((T.mapComp (𝟙 a) r).inv ≫ T.map₂ σ) ≫ (T.mapComp p X).hom) := by
  have hσ : σ = (λ_ r).hom ≫ e ≫ p ◁ u := by rw [h, Iso.hom_inv_id_assoc]
  subst hσ
  simp [Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_whisker_left]

/-- The image of a 2-cell from three 1-cells through a merge of the first two. -/
theorem core_tensor_unit_right {D₂ : Type*} [Bicategory D₂] (T : D₂ ⥤ᵖ D) {a b c c' : D₂}
    {x : a ⟶ b} {y : b ⟶ c} {X : a ⟶ c} {r : c ⟶ c'} {p : a ⟶ c'} (u : x ≫ y ⟶ X)
    (σ : X ≫ r ⟶ p ≫ 𝟙 c') (e : x ≫ y ≫ r ⟶ p)
    (h : u ▷ r ≫ σ = (α_ _ _ _).hom ≫ e ≫ (ρ_ p).inv) :
    ((T.mapComp x y).inv ≫ T.map₂ u) ▷ T.map r ≫
        (((T.mapComp X r).inv ≫ T.map₂ σ) ≫ (T.mapComp p (𝟙 c')).hom) =
      (α_ _ _ _).hom ≫
        ((T.map x ◁ (T.mapComp y r).inv ≫ (T.mapComp x (y ≫ r)).inv) ≫ T.map₂ e) ≫
        (ρ_ (T.map p)).inv ≫ T.map p ◁ (T.mapId c').inv := by
  calc
    _ = (T.mapComp x y).inv ▷ T.map r ≫ (T.mapComp (x ≫ y) r).inv ≫
          T.map₂ (u ▷ r ≫ σ) ≫ (T.mapComp p (𝟙 c')).hom := by
      simp [Pseudofunctor.map₂_whisker_right]
    _ = _ := by
      have hρ : T.map₂ (ρ_ p).inv =
          (ρ_ (T.map p)).inv ≫ T.map p ◁ (T.mapId c').inv ≫ (T.mapComp p (𝟙 c')).inv := by
        rw [← cancel_epi (T.map₂ (ρ_ p).hom), ← T.map₂_comp]
        simp [Pseudofunctor.map₂_right_unitor]
      rw [h]
      simp [Pseudofunctor.map₂_associator, hρ]

/-- The unitors of two identities against a merge. -/
theorem core_unit_merge_left (a : D) :
    (λ_ (𝟙 a ≫ 𝟙 a) ≪≫ λ_ (𝟙 a)).symm.hom ≫ 𝟙 a ◁ (ρ_ (𝟙 a)).hom =
      (λ_ (𝟙 a)).inv ≫ (Iso.refl (𝟙 a ≫ 𝟙 a)).inv := by
  simp
  bicategory

/-- The unitors of two identities against a merge. -/
theorem core_unit_merge_right (a : D) :
    (ρ_ (𝟙 a)).hom ▷ 𝟙 a ≫ (Iso.refl (𝟙 a ≫ 𝟙 a)).inv =
      (α_ _ _ _).hom ≫ ((λ_ (𝟙 a ≫ 𝟙 a) ≪≫ λ_ (𝟙 a)).symm).inv ≫ (ρ_ (𝟙 a)).inv := by
  simp
  bicategory

end Pastings

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')

/-- The right unit cell `δ` as a square on the right unitors. -/
def δEndSquare (A : M) :
    U'.rApp (H.obj A) ≫ 𝟙 (H.obj A) ≅ H.tensorEnd (𝟙 (H.obj A)) H.ι.hom ≫ H.map (U.rApp A) :=
  ρ_ _ ≪≫ (H.δ A).symm ≪≫ (α_ _ _ _).symm

/-- The mate of `δ` as a square on the adjoint inverses of the right unitors. -/
def δSquare (A : M) :
    U'.rInvApp (H.obj A) ≫ H.tensorEnd (𝟙 (H.obj A)) H.ι.hom ≅
      𝟙 (H.obj A) ≫ H.map (U.rInvApp A) :=
  mateSquare (H.mapUnitIso (U.rUnitIso A).symm) (U'.rCounitIso (H.obj A)) (H.δEndSquare A)

/-- The left unit cell `γ` as a square on the left unitors. -/
def γSquare (A : M) :
    U'.lApp (H.obj A) ≫ 𝟙 (H.obj A) ≅ H.tensorEnd H.ι.hom (𝟙 (H.obj A)) ≫ H.map (U.lApp A) :=
  ρ_ _ ≪≫ H.γ A ≪≫ (α_ _ _ _).symm

/-- The square `δSquare` is the cell `δFig` of the figure. -/
theorem δSquare_inv (A : M) : (H.δSquare A).inv = (λ_ _).hom ≫ (H.δFig A).hom := by
  rw [δSquare, mapUnitIso_symm]
  exact core_mate_unit _ (H.δ A) _

/-- The cell `δFig` against a merge. -/
theorem δFig_merge (A : M) :
    (H.δFig A).hom ≫ U'.rInvApp (H.obj A) ◁ (Iso.refl (H.tensorEnd (𝟙 _) H.ι.hom)).hom =
      (λ_ _).inv ≫ (H.δSquare A).inv := by
  rw [δSquare_inv, Iso.inv_hom_id_assoc]
  simp

/-- The cell `γFig` against a merge. -/
theorem γFig_merge (B : M) :
    (Iso.refl (H.tensorEnd H.ι.hom (𝟙 (H.obj B)))).hom ▷ H.map (U.lApp B) ≫ (H.γSquare B).inv =
      (α_ _ _ _).hom ≫ (H.γFig B).symm.inv ≫ (ρ_ _).inv := by
  exact core_gamma_merge (H.γ B)

/-- The square of `δ ⊗ 1`, from `χ`. -/
def unitFirst (A B : M) :
    S'.tensorHom (U'.rInvApp (H.obj A)) (𝟙 (H.obj B)) ≫
        H.tensorEnd (H.tensorEnd (𝟙 (H.obj A)) H.ι.hom) (𝟙 (H.obj B)) ≅
      H.χApp A B ≫ H.map (S.tensorHom (U.rInvApp A) (𝟙 B)) :=
  conjSquare (H.tensorSquare (H.δSquare A) (H.idSquare B)) (H.unitEnd A B) (Iso.refl _)

/-- The square of `ω_{A,1,B}` along `ι`. -/
def unitMiddle (A B : M) :
    S'.assocApp (H.obj A) U'.unit (H.obj B) ≫
        H.tensorEnd (𝟙 (H.obj A)) (H.tensorEnd H.ι.hom (𝟙 (H.obj B))) ≅
      H.tensorEnd (H.tensorEnd (𝟙 (H.obj A)) H.ι.hom) (𝟙 (H.obj B)) ≫
        H.map (S.assocApp A U.unit B) :=
  H.ωSquareAt (𝟙 _) H.ι.hom (𝟙 _)

/-- The square of `1 ⊗ γ`, to `χ`. -/
def unitLast (A B : M) :
    S'.tensorHom (𝟙 (H.obj A)) (U'.lApp (H.obj B)) ≫ H.χApp A B ≅
      H.tensorEnd (𝟙 (H.obj A)) (H.tensorEnd H.ι.hom (𝟙 (H.obj B))) ≫
        H.map (S.tensorHom (𝟙 A) (U.lApp B)) :=
  conjSquare (H.tensorSquare (H.idSquare A) (H.γSquare B)) (Iso.refl _) (H.unitEnd A B)

/-- The pasting of the unit squares is the part of (HTA2) before the middle 2-unitor. -/
theorem hta2Left_eq (ν' : TwoUnitors U') (A B : M) :
    H.hta2Left ν' A B =
      (sqVPaste (H.unitFirst A B) (sqVPaste (H.unitMiddle A B) (H.unitLast A B))).inv ≫
        (ν'.μFig (H.obj A) (H.obj B)).hom ▷ H.χApp A B ≫ (λ_ _).hom := by
  have e := core_unitPasting (S'.tensorIdIso (H.obj A) (H.obj B))
    (S'.tensorIdIso (H.obj A) (H.obj B))
    (x₁ := S'.tensorHom (S'.tensorHom (𝟙 (H.obj A)) H.ι.hom) (𝟙 (H.obj B)))
    (x₂ := S'.tensorHom (𝟙 (H.obj A)) (S'.tensorHom H.ι.hom (𝟙 (H.obj B))))
    (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (Iso.refl _) (ρ_ (𝟙 (H.obj B))))
    (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso (ρ_ (𝟙 (H.obj A))) (Iso.refl _))
    (H.χNat (U.rInvApp A) (𝟙 B)) (S'.tensorHomIso (Iso.refl _) (H.mapId B))
    (S'.tensorIso13 (H.δFig A) (λ_ (𝟙 (H.obj B) ≫ 𝟙 (H.obj B)) ≪≫ λ_ (𝟙 (H.obj B))).symm)
    (H.ω A U.unit B) (S'.assocNat (𝟙 (H.obj A)) H.ι.hom (𝟙 (H.obj B)))
    (H.χNat (𝟙 A) (U.lApp B)) (S'.tensorHomIso (H.mapId A) (Iso.refl _))
    (S'.tensorIso13 (λ_ (𝟙 (H.obj A) ≫ 𝟙 (H.obj A)) ≪≫ λ_ (𝟙 (H.obj A))).symm
      (H.γFig B).symm)
    (H.tensorNat_idSquare_right (H.δSquare A) B) (H.tensorNat_idSquare_left A (H.γSquare B))
    (core_tensor_unit_left S'.tensor
      (r := (H.map (U.rInvApp A) ×ₘ 𝟙 (H.obj B)))
      (p := (U'.rInvApp (H.obj A) ×ₘ 𝟙 (H.obj B)))
      (x := (S'.tensorHom (𝟙 (H.obj A)) H.ι.hom ×ₘ 𝟙 (H.obj B)))
      (y := (H.χApp A U.unit ×ₘ 𝟙 (H.obj B)))
      (X := (H.tensorEnd (𝟙 (H.obj A)) H.ι.hom ×ₘ 𝟙 (H.obj B)))
      (Iso.prod (H.δFig A) (λ_ (𝟙 (H.obj B) ≫ 𝟙 (H.obj B)) ≪≫ λ_ (𝟙 (H.obj B))).symm).hom
      (Iso.prod (Iso.refl _) (ρ_ (𝟙 (H.obj B)))).hom
      (Iso.prod (H.δSquare A) (Iso.refl _)).inv
      (Prod.ext (H.δFig_merge A) (core_unit_merge_left _)))
    (core_tensor_unit_right S'.tensor
      (x := (𝟙 (H.obj A) ×ₘ S'.tensorHom H.ι.hom (𝟙 (H.obj B))))
      (y := (𝟙 (H.obj A) ×ₘ H.χApp U.unit B))
      (X := (𝟙 (H.obj A) ×ₘ H.tensorEnd H.ι.hom (𝟙 (H.obj B))))
      (r := (𝟙 (H.obj A) ×ₘ H.map (U.lApp B)))
      (p := (𝟙 (H.obj A) ×ₘ U'.lApp (H.obj B)))
      (Iso.prod (ρ_ (𝟙 (H.obj A))) (Iso.refl _)).hom
      (Iso.prod (Iso.refl _) (H.γSquare B)).inv
      (Iso.prod (λ_ (𝟙 (H.obj A) ≫ 𝟙 (H.obj A)) ≪≫ λ_ (𝟙 (H.obj A))).symm (H.γFig B).symm).inv
      (Prod.ext (core_unit_merge_right _) (H.γFig_merge B)))
  refine Eq.trans ?_ (congrArg (· ≫ (ν'.μFig (H.obj A) (H.obj B)).hom ▷ H.χApp A B ≫ (λ_ _).hom) e)
  simp only [hta2Left, TensorComparison.hta2Left, TensorComparison.ωFig, Iso.symm_inv]
  bicategory

end

/-- (HTA2) is the relation of the pasting of the unit squares and the unit square of `χ` with the
two middle 2-unitors. -/
theorem hta2_iff {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) :
    H.HTA2 MB MB' ↔ ∀ A B : M,
      LegsComm (sqVPaste (H.unitFirst A B) (sqVPaste (H.unitMiddle A B) (H.unitLast A B)))
        (unitSquare (H.χApp A B)) (MB'.twoUnitors.μFig (H.obj A) (H.obj B)).hom
        ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫ H.mapId _).hom := by
  refine forall₂_congr fun A B => ?_
  change H.hta2Left MB'.twoUnitors A B = H.hta2Right MB.twoUnitors A B ↔ _
  rw [hta2Left_eq, legsComm_iff_inv, show H.hta2Right MB.twoUnitors A B =
    H.χApp A B ◁ ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫
      H.mapId _).hom ≫ (ρ_ _).hom from core_whisker_unit _]
  simp only [unitSquare, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv]

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
