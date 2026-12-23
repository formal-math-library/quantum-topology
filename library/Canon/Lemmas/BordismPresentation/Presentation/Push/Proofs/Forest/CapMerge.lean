/-
The cap at the head carrying the merges and absorptions of colours behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsEq
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# The cap and the merges behind it

A cap at the head forgets the first slot, so it carries the merge, and the absorption, of a colour
behind that slot to those of the colour. The cubes are those of two passages of the cap past
pants, and of its passage past a cup.

## Main results

* `Push.Forest.isCompatible_capMerge`, `Push.Forest.isCompatible_capAbsorb`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (e : a ⟶ unit) (m : tensorObj a a ⟶ a)

/-- Two passages of a cap, rearranged as a cube. -/
theorem capCube_eq {B : Type u} [Bicategory.{w, v} B] {P₀ P₁ P₂ P₃ Q Q₀ R : B}
    {cc : P₀ ⟶ Q₀} {J : Q₀ ⟶ Q₀} {ι : J ≅ 𝟙 Q₀} {P : Q₀ ⟶ R} {PP : P₀ ⟶ Q}
    {c₁ : Q ⟶ R} {sw : Q ⟶ P₃} {C₃ : P₃ ⟶ R} {S : P₀ ⟶ P₁} {Cp : P₁ ⟶ Q₀} {S₂ : P₁ ⟶ P₂}
    {C₂ : P₂ ⟶ Q₀} {U : P₂ ⟶ P₃} (N : cc ≫ P ≅ PP ≫ c₁) (σ₁ : sw ≫ C₃ ≅ c₁ ≫ 𝟙 R)
    (σ₂ : S₂ ≫ C₂ ≅ Cp ≫ 𝟙 Q₀) (κ : U ≫ C₃ ≅ C₂ ≫ P) (τ : S ≫ S₂ ≫ U ≅ PP ≫ sw)
    (T : S ≫ Cp ≅ cc) (t : cc ≫ J ≅ S ≫ Cp)
    (ht : t = whiskerLeftIso cc ι ≪≫ ρ_ cc ≪≫ T.symm)
    (h : N.symm = whiskerLeftIso PP ((ρ_ _).symm ≪≫ σ₁.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso τ.symm C₃ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso S (α_ _ _ _ ≪≫ whiskerLeftIso S₂ κ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (σ₂ ≪≫ ρ_ Cp) P) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso T P) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (t : BicatSquare S J cc Cp)
        (BicatSquare.changeEnds (Iso.refl (S₂ ≫ U)) (λ_ P)
          (BicatSquare.paste (σ₂.symm : BicatSquare S₂ (𝟙 Q₀) Cp C₂)
            (κ.symm : BicatSquare U P C₂ C₃))))
      (BicatSquare.paste (N : BicatSquare PP P cc c₁) (σ₁.symm : BicatSquare sw (𝟙 R) c₁ C₃))
      τ (whiskerRightIso ι P ≪≫ λ_ P ≪≫ (ρ_ P).symm) := by
  subst ht
  have hN : N.hom = _ := congrArg Iso.inv h
  simp only [BicatSquare.IsCompatible]
  dsimp [BicatSquare.changeEnds, BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at hN ⊢
  rw [hN]
  calc _ = 𝟙 _ ⊗≫ cc ◁ ι.hom ▷ P ⊗≫ T.inv ▷ P ⊗≫ S ◁ σ₂.inv ▷ P ⊗≫ S ◁ S₂ ◁ κ.inv ⊗≫
        τ.hom ▷ C₃ ⊗≫ PP ◁ (σ₁.hom ≫ σ₁.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Two passages of a cap. -/
theorem isCompatible_pantsSwap_cap :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Iso.symm (capSlide e X) :
            BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
              (capHead e (tensorObj a X))))
        (capCarries e (pantsHead m X)))
      (BicatSquare.paste (pantsHeadNat m (capHead e X))
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X))))
      (pantsSwap m X) (Carries.id (pantsHead m X)) := by
  have hC : Carries.id (pantsHead m X) = whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ ≪≫
      (ρ_ _).symm := by
    ext
    simp [Carries.id, BicatSquare.changeSides, BicatSquare.idSides]
  rw [hC]
  refine capCube_eq (ι := tensorId a (tensorObj a X)) (pantsHeadNat m (capHead e X))
    (capSlide e X) (capSlide e (tensorObj a X)) (capHeadNat e (pantsHead m X)) (pantsSwap m X)
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (capSlide e X ≪≫ ρ_ _)) _ ?_
    ((capThroughSwap_eq e m X).symm)
  rw [tensor_id_square]
  have h := compTensorLeft_comp_id a (tensorHom (𝟙 a) (capHead e X))
  generalize compTensorLeft a (swapHead a a X) (capHead e (tensorObj a X)) = C
  generalize capSlide e X = σ
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv]
  change (compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) σ.inv ≫ C.inv = _ ≫ _ ≫
    tensorHom₂ (𝟙 (𝟙 a)) ((ρ_ (tensorHom (𝟙 a) (capHead e X))).inv ≫ σ.inv) ≫ C.inv
  rw [← Category.assoc (tensorHom (𝟙 a) (tensorHom (𝟙 a) (capHead e X)) ◁ _), ← h]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← Category.assoc (tensorHom₂ _ (ρ_ _).hom), ← Canon.HomFunctor.tensorHom₂_comp]
  simp

variable {q : ℕ} (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- The cap carries the merge of a colour behind the new slot to its merge. -/
theorem isCompatible_capMerge (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capCarries e (act m q c)))
        (capCarries e (act m q c)))
      (BicatSquare.paste (pantsHeadNat m (capHead e (slots a q))) (capCarries e (act m q c)))
      (merge m α (q + 1) c.succ) (merge m α q c) := by
  let A := act m q c
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have hP : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (u' := tensorHom (𝟙 a) A) (v' := A)
          (f' := capHead e (slots a (q + 1))) (g' := capHead e (slots a q))
          (BicatSquare.id (𝟙 a)) (capHeadNat e A).symm)
        (capCarries e A))
      (BicatSquare.paste (capCarries e (pantsHead m (slots a q)))
        (Iso.symm (capHeadNat e A) :
          BicatSquare (tensorHom (𝟙 a) A) A (capHead e (slots a (q + 1))) (capHead e (slots a q))))
      (merge m α q c).shift (merge m α q c) := by
    refine BicatSquare.IsNatural.isCompatible_paste ?_
    have h := (isCompatible_capCarries e (merge m α q c)).rotate
    rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
    exact h
  have h := (isCompatible_carriesComp (isCompatible_pantsSwap_cap e m) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ A) _))
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ A) _)
  rw [(respects_leftUnitor (merge m α q c)).changeSides_eq, tensorIso_refl,
    BicatSquare.changeSides_refl] at h
  exact h

/-- A cap and a cup passing each other, as a cube. -/
theorem cupCube_eq {B : Type u} [Bicategory.{w, v} B] {P₀ P₁ P₂ Q₀ R : B} {cc : P₀ ⟶ Q₀}
    {U₀ : Q₀ ⟶ R} {U₁ : P₀ ⟶ P₁} {c₁ : P₁ ⟶ R} {sw : P₁ ⟶ P₂} {C₃ : P₂ ⟶ R} {V : P₀ ⟶ P₂}
    (N : cc ≫ U₀ ≅ U₁ ≫ c₁) (σ : sw ≫ C₃ ≅ c₁ ≫ 𝟙 R) (τ : U₁ ≫ sw ≅ V)
    (T : cc ≫ U₀ ≅ V ≫ C₃)
    (h : T = N ≪≫ whiskerLeftIso U₁ ((ρ_ _).symm ≪≫ σ.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso τ C₃) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (N : BicatSquare U₁ U₀ cc c₁) (σ.symm : BicatSquare sw (𝟙 R) c₁ C₃))
      (T : BicatSquare V U₀ cc C₃) τ (ρ_ U₀) := by
  subst h
  simp only [BicatSquare.IsCompatible]
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  bicategory

variable (i : unit ⟶ a)

/-- The cup passes the cap at the head by their exchange. -/
theorem isCompatible_cupSwap_cap :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (capHead e X))
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X))))
      (Iso.symm (capHeadNat e (cupHead i X)) :
        BicatSquare (tensorHom (𝟙 a) (cupHead i X)) (cupHead i X) (capHead e X)
          (capHead e (tensorObj a X)))
      (cupSwap i X) (ρ_ (cupHead i X)) :=
  cupCube_eq _ _ (cupSwap i X) _ (exchangeCupCap_eq i e X).symm

variable (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)

/-- The cap carries the absorption of a colour behind the new slot to its absorption. -/
theorem isCompatible_capAbsorb (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (capHead e (slots a q))) (capCarries e (act m q c)))
      (BicatSquare.id (capHead e (slots a q))) (absorb m l (q + 1) c.succ) (absorb m l q c) := by
  let A := act m q c
  let H : BicatSquare (tensorHom (𝟙 a) A) A (capHead e (slots a (q + 1)))
      (capHead e (slots a q)) :=
    (capHeadNat e A).symm
  have h₁ := (((BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ A)
    (BicatSquare.paste (Iso.symm (capSlide e (slots a q)) :
      BicatSquare (swapHead a a (slots a q)) (𝟙 (tensorObj a (slots a q)))
        (tensorHom (𝟙 a) (capHead e (slots a q))) (capHead e (tensorObj a (slots a q))))
      H)).pasteLeft (cupHeadNat i (capHead e (slots a q)))).symm.trans
    (BicatSquare.isCompatible_paste_assoc _ _ _).symm).trans
      ((isCompatible_cupSwap_cap e i (X := slots a q)).pasteRight H)
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (capHeadNat e (cupHead i (slots a q))) (capHeadNat e (act m q c)))
    (compTensorLeft a _ _) (Iso.refl _)).isCompatible_symm
  rw [← capHeadNat_comp, BicatSquare.comp_symm] at hN
  have h₂ := (h₁.trans hN).trans (BicatSquare.IsNatural.isCompatible_symm
    (p := tensorIso (Iso.refl (𝟙 a)) (absorb m l q c)) (q := absorb m l q c)
    (capHeadNat_natural e (absorb m l q c).hom))
  have h₃ : BicatSquare.IsCompatible
      (Iso.symm (capHeadNat e (𝟙 (slots a q))) :
        BicatSquare (tensorHom (𝟙 a) (𝟙 (slots a q))) (𝟙 (slots a q)) (capHead e (slots a q))
          (capHead e (slots a q)))
      (BicatSquare.id (capHead e (slots a q))) (tensorId a (slots a q)) (Iso.refl _) := by
    rw [capHeadNat_id]
    simp only [BicatSquare.IsCompatible]
    dsimp [BicatSquare.changeSides, BicatSquare.idSides, BicatSquare.id, whiskerLeftIso,
      whiskerRightIso]
    simp
  have key : ∀ {P P'} {Q Q'}, BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (capHead e (slots a q))) (capCarries e (act m q c)))
      (BicatSquare.id (capHead e (slots a q))) P Q → P = P' → Q = Q' →
      BicatSquare.IsCompatible
        (BicatSquare.paste (cupHeadNat i (capHead e (slots a q))) (capCarries e (act m q c)))
        (BicatSquare.id (capHead e (slots a q))) P' Q' := fun h hP hQ => hP ▸ hQ ▸ h
  refine key (h₂.trans h₃) ?_ ?_
  · ext
    change _ = ((α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i (slots a q)) _ ≪≫
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (absorb m l q c) ≪≫ tensorId _ _).hom
    simp [A]
  · ext
    simp [A]

end BordismPresentation.Push.Forest
