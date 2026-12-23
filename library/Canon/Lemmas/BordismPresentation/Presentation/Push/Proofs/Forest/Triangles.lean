/-
The laws of the pants at the head in front of a forest of one colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly

/-!
# The laws of the pants in front of a forest

The action of a colour on the slots is associative and unital when the associativity and the left
unit of the pants at the slots go along it to the merge and the absorption of the colour; by the
triangle at the head it is then unital on the right as well.  So merges of one colour in front of a
forest are associative, a cup merged into a letter from either side disappears, and an exchange
before a merge is absorbed by the braiding.

## Main results

* `Push.Forest.pantsCarries_assoc`, `Push.Forest.mergeCell_assoc`,
  `Push.Forest.mergeCell_leftUnit`,
  `Push.Forest.mergeCell_rightUnit`, `Push.Forest.mergeCell_braid`.
* `Push.Forest.rightTriangle_act`: the triangle at the colour.
-/

universe u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest tensorHom tensorObj tensorIso compTensorLeft
  swapHead)

noncomputable section

namespace BordismPresentation.Push.Forest

section
variable {B : Type*} [Bicategory B] {X₂ X₁ Z : B} {P : X₂ ⟶ X₁} {O₁ : X₁ ⟶ Z}

variable {Y₂ Y₁ Z₂ Z₁ A : B} {G : Y₂ ⟶ Z₂} {g : Y₁ ⟶ Z₁} {H : Y₂ ⟶ Z₁} {P₀ : Y₂ ⟶ Y₁}
  {σ : Y₂ ⟶ Y₂} {Q : Z₂ ⟶ Z₁} {τ : Z₂ ⟶ Z₂} {R S : Z₁ ⟶ A} {V : Z₂ ⟶ Z₁}

/-- An exchange before a merge of one colour is absorbed by the braiding. -/
theorem exchange_absorbed (b₀ : P₀ ≅ σ ≫ P₀) (b₁ : Q ≅ τ ≫ Q) (N : BicatSquare P₀ Q G g)
    (SN : BicatSquare σ τ G G) (C : G ≫ V ≅ H) (m : V ≫ R ≅ Q ≫ R)
    (hb : BicatSquare.IsCompatible N (BicatSquare.paste SN N) b₀ b₁) :
    b₀.hom ▷ (g ≫ R) ≫ (α_ _ _ _).hom ≫
        σ ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso G m.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C R).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso σ C.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso SN.symm V ≪≫ α_ _ _ _) R ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso G (m ≪≫ whiskerRightIso b₁ R ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso τ m.symm ≪≫ (α_ _ _ _).symm).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso C R).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso G m.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C R).hom := by
  dsimp [BicatSquare.IsCompatible, whiskerLeftIso, whiskerRightIso] at hb ⊢
  calc _ = 𝟙 _ ⊗≫ b₀.hom ▷ g ▷ R ⊗≫ σ ◁ N.inv ▷ R ⊗≫ σ ◁ G ◁ m.inv ⊗≫
        σ ◁ (C.hom ≫ C.inv) ▷ R ⊗≫ ((σ ≫ G) ◁ m.hom ≫ SN.inv ▷ (Q ≫ R)) ⊗≫
        G ◁ τ ◁ 𝟙 (Q ≫ R) ⊗≫ G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ b₀.hom ▷ g ▷ R ⊗≫ σ ◁ N.inv ▷ R ⊗≫ σ ◁ G ◁ (m.inv ≫ m.hom) ⊗≫
        SN.inv ▷ (Q ≫ R) ⊗≫ G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ▷ R ⊗≫ (N.hom ≫ b₀.hom ▷ g) ▷ R ⊗≫ σ ◁ N.inv ▷ R ⊗≫
        SN.inv ▷ Q ▷ R ⊗≫ G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      calc _ = 𝟙 _ ⊗≫ (N.inv ≫ N.hom) ▷ R ⊗≫ b₀.hom ▷ g ▷ R ⊗≫ σ ◁ N.inv ▷ R ⊗≫
            SN.inv ▷ Q ▷ R ⊗≫ G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
            rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ N.inv ▷ R ⊗≫ G ◁ b₁.hom ▷ R ⊗≫ SN.hom ▷ Q ▷ R ⊗≫
        σ ◁ (N.hom ≫ N.inv) ▷ R ⊗≫
        SN.inv ▷ Q ▷ R ⊗≫ G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
      rw [← hb]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ▷ R ⊗≫ G ◁ b₁.hom ▷ R ⊗≫ (SN.hom ≫ SN.inv) ▷ Q ▷ R ⊗≫
        G ◁ b₁.inv ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ▷ R ⊗≫ G ◁ (b₁.hom ≫ b₁.inv) ▷ R ⊗≫ G ◁ m.inv ⊗≫ C.hom ▷ R ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {X₃ W₁ W₂ : B} {P' E : X₃ ⟶ X₂} {H₃ E₃ : X₃ ⟶ W₁} {H₂ : X₂ ⟶ W₁} {G₃ : X₃ ⟶ W₂}
  {T₂ Q₂ : W₂ ⟶ W₁} {R₁ : W₁ ⟶ Z}

/-- An equation of pasted squares with all cells undone. -/
theorem undo_pastes (A : E ≫ P ≅ P' ≫ P) (M : H₂ ≫ R₁ ≅ P ≫ O₁)
    (N : BicatSquare P' Q₂ G₃ H₂) (m : T₂ ≫ R₁ ≅ Q₂ ≫ R₁) (Cg : G₃ ≫ T₂ ≅ H₃) (Tm : H₃ ≅ E₃)
    (Ce : E ≫ H₂ ≅ E₃)
    (k : G₃ ◁ m.hom ≫ (BicatSquare.paste N (M : BicatSquare P R₁ H₂ O₁)).hom =
      (BicatSquare.paste (Cg ≪≫ Tm ≪≫ Ce.symm : BicatSquare E T₂ G₃ H₂)
        (M : BicatSquare P R₁ H₂ O₁)).hom ≫ A.hom ▷ O₁) :
    A.inv ▷ O₁ ≫ (α_ _ _ _).hom ≫ E ◁ M.symm.hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (Ce ≪≫ Tm.symm) R₁).hom =
      (α_ _ _ _).hom ≫ P' ◁ M.symm.hom ≫
        (BicatSquare.changeSides Cg (Iso.refl _)
          (BicatSquare.comp N m : BicatSquare P' R₁ (G₃ ≫ T₂) (H₂ ≫ R₁))).symm.hom := by
  have k' : whiskerLeftIso G₃ m ≪≫ BicatSquare.paste N (M : BicatSquare P R₁ H₂ O₁) =
      BicatSquare.paste (Cg ≪≫ Tm ≪≫ Ce.symm : BicatSquare E T₂ G₃ H₂)
        (M : BicatSquare P R₁ H₂ O₁) ≪≫ whiskerRightIso A O₁ := Iso.ext k
  have h := congrArg Iso.inv k'
  dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.paste] at h ⊢
  calc _ = 𝟙 _ ⊗≫ A.inv ▷ O₁ ⊗≫ E ◁ M.inv ⊗≫ Ce.hom ▷ R₁ ⊗≫ Tm.inv ▷ R₁ ⊗≫
        (Cg.inv ≫ Cg.hom) ▷ R₁ ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (P' ◁ M.inv ⊗≫ N.inv ▷ R₁ ⊗≫ G₃ ◁ m.inv) ⊗≫ Cg.hom ▷ R₁ ⊗≫ 𝟙 _ := by
      rw [show P' ◁ M.inv ⊗≫ N.inv ▷ R₁ ⊗≫ G₃ ◁ m.inv =
          𝟙 _ ⊗≫ A.inv ▷ O₁ ⊗≫ E ◁ M.inv ⊗≫ Ce.hom ▷ R₁ ⊗≫ Tm.inv ▷ R₁ ⊗≫ Cg.inv ▷ R₁ ⊗≫ 𝟙 _
        from by
          refine Eq.trans ?_ (Eq.trans (congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h) ?_)
          · bicategory
          · bicategory]
      bicategory
    _ = _ := by bicategory

end

section
variable {B : Type*} [Bicategory B] {V W₀ W₁ W₂ : B} {T Q : W₁ ⟶ W₀} {W : W₀ ⟶ W₁}
  {W' : W₁ ⟶ W₂} {TT E Q' : W₂ ⟶ W₁} {H : W₀ ⟶ V} {sR : BicatSquare W' W T TT}
  {tm : BicatSquare E T TT T} {N : BicatSquare Q' Q TT T} {μ : T ≫ H ≅ Q ≫ H}
  {A : E ≫ Q ≅ Q' ≫ Q} {RZ : W ≫ Q ≅ 𝟙 W₀} {RX : W' ≫ Q' ≅ 𝟙 W₁} {bZ : W ≫ T ≅ 𝟙 W₀}
  {bX : W' ≫ E ≅ 𝟙 W₁}

/-- A triangle carried along a 1-cell. -/
theorem triangle_along
    (hT : W' ◁ A.hom ≫ (α_ W' Q' Q).inv ≫ RX.hom ▷ Q = (α_ W' E Q).inv ≫ bX.hom ▷ Q)
    (hC : T ◁ bZ.hom ≫ (BicatSquare.id T).hom = (BicatSquare.paste sR tm).hom ≫ bX.hom ▷ T)
    (hR : T ◁ RZ.hom ≫ (BicatSquare.id T).hom = (BicatSquare.paste sR N).hom ≫ RX.hom ▷ T)
    (hA : TT ◁ μ.hom ≫ (BicatSquare.paste N (μ : BicatSquare Q H T H)).hom =
      (BicatSquare.paste tm (μ : BicatSquare Q H T H)).hom ≫ A.hom ▷ H) :
    T ◁ (W ◁ μ.hom ≫ (α_ W Q H).inv ≫ RZ.hom ▷ H) =
      T ◁ ((α_ W T H).inv ≫ bZ.hom ▷ H) := by
  have hN : TT ◁ μ.hom ⊗≫ N.hom ▷ H =
      𝟙 _ ⊗≫ tm.hom ▷ H ⊗≫ E ◁ μ.hom ⊗≫ A.hom ▷ H ⊗≫ Q' ◁ μ.inv ⊗≫ 𝟙 _ := by
    dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at hA
    calc _ = 𝟙 _ ⊗≫ TT ◁ μ.hom ⊗≫ N.hom ▷ H ⊗≫ Q' ◁ (μ.hom ≫ μ.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (TT ◁ μ.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ H ≫ (α_ _ _ _).hom ≫ Q' ◁ μ.hom ≫
            (α_ _ _ _).inv) ⊗≫ Q' ◁ μ.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hA]; bicategory
  dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso] at hC hR
  calc _ = 𝟙 _ ⊗≫ (T ≫ W) ◁ μ.hom ⊗≫
        (T ◁ RZ.hom ≫ (ρ_ T).hom ≫ (λ_ T).inv) ▷ H ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((T ≫ W) ◁ μ.hom ≫ sR.hom ▷ (Q ≫ H)) ⊗≫ W' ◁ N.hom ▷ H ⊗≫
        RX.hom ▷ (T ≫ H) ⊗≫ 𝟙 _ := by rw [hR]; bicategory
    _ = 𝟙 _ ⊗≫ sR.hom ▷ (T ≫ H) ⊗≫ W' ◁ (TT ◁ μ.hom ⊗≫ N.hom ▷ H) ⊗≫
        RX.hom ▷ (T ≫ H) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ sR.hom ▷ (T ≫ H) ⊗≫ W' ◁ tm.hom ▷ H ⊗≫ W' ◁ E ◁ μ.hom ⊗≫ W' ◁ A.hom ▷ H ⊗≫
        ((W' ≫ Q') ◁ μ.inv ≫ RX.hom ▷ (T ≫ H)) ⊗≫ 𝟙 _ := by rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫ sR.hom ▷ (T ≫ H) ⊗≫ W' ◁ tm.hom ▷ H ⊗≫ W' ◁ E ◁ μ.hom ⊗≫
        (W' ◁ A.hom ≫ (α_ W' Q' Q).inv ≫ RX.hom ▷ Q) ▷ H ⊗≫ μ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ sR.hom ▷ (T ≫ H) ⊗≫ W' ◁ tm.hom ▷ H ⊗≫
        ((W' ≫ E) ◁ μ.hom ≫ bX.hom ▷ (Q ≫ H)) ⊗≫ μ.inv ⊗≫ 𝟙 _ := by rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ _ _ _).inv ≫ sR.hom ▷ T ≫ (α_ _ _ _).hom ≫ W' ◁ tm.hom ≫ (α_ _ _ _).inv ≫
          bX.hom ▷ T) ▷ H ⊗≫ (μ.hom ≫ μ.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      calc _ = 𝟙 _ ⊗≫ (((α_ _ _ _).inv ≫ sR.hom ▷ T ≫ (α_ _ _ _).hom ≫ W' ◁ tm.hom ≫
            (α_ _ _ _).inv) ≫ bX.hom ▷ T) ▷ H ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← hC]; bicategory

end

section
variable {B : Type*} [Bicategory B] {V W₀ W₁ Y₁ Y₂ : B} {H : W₀ ⟶ V} {T Q : W₁ ⟶ W₀}
  {W : W₀ ⟶ W₁} {E : Y₁ ⟶ Y₂} {P : Y₂ ⟶ Y₁} {f₁ : Y₁ ⟶ W₀} {f₂ : Y₂ ⟶ W₁} {O₂ : Y₂ ⟶ W₀}
  {N : BicatSquare P Q f₂ f₁} {sR : BicatSquare E W f₁ f₂} {μ : T ≫ H ≅ Q ≫ H}
  {C : f₂ ≫ T ≅ O₂} {Φ : E ≫ O₂ ⟶ f₁} {bZ : W ≫ T ≅ 𝟙 W₀} {RZ : W ≫ Q ≅ 𝟙 W₀}
  {RY : E ≫ P ≅ 𝟙 Y₁}

/-- A triangle pulled back along a natural square. -/
theorem triangle_pullback
    (hΦ : E ◁ C.hom ≫ Φ =
      (α_ E f₂ T).inv ≫ sR.inv ▷ T ≫ (α_ f₁ W T).hom ≫ f₁ ◁ bZ.hom ≫ (ρ_ f₁).hom)
    (hR : W ◁ μ.hom ≫ (α_ W Q H).inv ≫ RZ.hom ▷ H = (α_ W T H).inv ≫ bZ.hom ▷ H)
    (hn : f₁ ◁ RZ.hom ≫ (BicatSquare.id f₁).hom =
      (BicatSquare.paste sR N).hom ≫ RY.hom ▷ f₁) :
    E ◁ ((α_ P f₁ H).inv ≫ N.inv ▷ H ≫ (α_ f₂ Q H).hom ≫ f₂ ◁ μ.inv ≫ (α_ f₂ T H).inv ≫
        C.hom ▷ H) ≫ (α_ E O₂ H).inv ≫ Φ ▷ H =
      (α_ E P (f₁ ≫ H)).inv ≫ RY.hom ▷ (f₁ ≫ H) ≫ (λ_ (f₁ ≫ H)).hom := by
  dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso] at hn
  calc _ = 𝟙 _ ⊗≫ E ◁ N.inv ▷ H ⊗≫ (E ≫ f₂) ◁ μ.inv ⊗≫ (E ◁ C.hom ≫ Φ) ▷ H ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ E ◁ N.inv ▷ H ⊗≫ ((E ≫ f₂) ◁ μ.inv ≫ sR.inv ▷ (T ≫ H)) ⊗≫
        f₁ ◁ ((α_ W T H).inv ≫ bZ.hom ▷ H) ⊗≫ 𝟙 _ := by rw [hΦ]; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ N.inv ▷ H ⊗≫ sR.inv ▷ (Q ≫ H) ⊗≫ (f₁ ≫ W) ◁ μ.inv ⊗≫
        f₁ ◁ (W ◁ μ.hom ≫ (α_ W Q H).inv ≫ RZ.hom ▷ H) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hR]; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ N.inv ▷ H ⊗≫ sR.inv ▷ (Q ≫ H) ⊗≫ (f₁ ≫ W) ◁ (μ.inv ≫ μ.hom) ⊗≫
        (f₁ ◁ RZ.hom ≫ (ρ_ f₁).hom ≫ (λ_ f₁).inv) ▷ H ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ E ◁ N.inv ▷ H ⊗≫ (sR.inv ≫ sR.hom) ▷ (Q ≫ H) ⊗≫ E ◁ N.hom ▷ H ⊗≫
        RY.hom ▷ (f₁ ≫ H) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id, hn]; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ (N.inv ≫ N.hom) ▷ H ⊗≫ RY.hom ▷ (f₁ ≫ H) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end

section
variable {B : Type*} [Bicategory B] {W W' Z Z₂ : B} {U : W ⟶ W'} {U₀ : Z ⟶ Z₂}
  {P : W' ⟶ W} {g : W ⟶ Z} {G : W' ⟶ Z₂} {R : Z₂ ⟶ Z} {N : BicatSquare U U₀ g G}
  {S : BicatSquare P R G g} {Λ : U ≫ P ≅ 𝟙 W} {υ : U₀ ≫ R ≅ 𝟙 Z}

/-- A left unit carried along compatible squares undoes the insertion. -/
theorem leftUnit_along
    (k : BicatSquare.IsCompatible (BicatSquare.paste N S) (BicatSquare.id g) Λ υ) :
    U ◁ S.inv ≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ υ ≪≫ ρ_ _).hom =
      (α_ _ _ _).inv ≫ Λ.hom ▷ g ≫ (λ_ _).hom := by
  simp only [BicatSquare.IsCompatible] at k
  dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.id, BicatSquare.paste] at k ⊢
  calc _ = 𝟙 _ ⊗≫ U ◁ S.inv ⊗≫ N.inv ▷ R ⊗≫
        (g ◁ υ.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U ◁ S.inv ⊗≫ (N.inv ≫ N.hom) ▷ R ⊗≫ U ◁ S.hom ⊗≫ Λ.hom ▷ g ⊗≫ 𝟙 _ := by
      erw [k]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ (S.inv ≫ S.hom) ⊗≫ Λ.hom ▷ g ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q : ℕ}
  (α : tensorHom m (𝟙 a) ≫ m ≅
    (Canon.SymmetricMonoidalBicategoryData.associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (Canon.SymmetricMonoidalBicategoryData.leftUnitor a).hom)
  {L : List PUnit.{u + 1}} {c : Fin q}

/-- The merge at the head of a forest is a composite of carrying squares, inverted. -/
theorem mergeCell_eq (cs : NestColouring q L) :
    mergeCell α c cs =
      (Carries.comp (pantsHeadNat m (openForest m i q cs)) (merge m α q c)).symm := by
  ext
  simp [mergeCell, BicatSquare.comp]

/-- An exchange of two letters of one colour before their merge is absorbed by the braiding. -/
theorem mergeCell_braid (β : m ≅ Canon.SymmetricMonoidalBicategoryData.braiding a a ≫ m)
    (cs : NestColouring q L) :
    (pantsBraid m β (nest (letterObj a) L)).hom ▷
          openForest m i q (L := PUnit.unit :: L) (c, cs) ≫
        (α_ _ _ _).hom ≫ swapHead a a (nest (letterObj a) L) ◁ (mergeCell α c cs).hom ≫
        (exchangeCell (pass m α β q c c) cs).hom =
      (mergeCell α c cs).hom := by
  rw [show pass m α β q c c = passSelf m α β q c from dif_pos rfl]
  exact exchange_absorbed _ _ _ _ _ _ (pantsBraid_natural β (openForest m i q cs))

/-- A square behind a further factor. -/
theorem tensor_id_eq_compTensorLeft {X Y X' Y' : M} {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) s =
      compTensorLeft a f v ≪≫ tensorIso (Iso.refl (𝟙 a)) s ≪≫ (compTensorLeft a u g).symm := by
  ext
  simp [unitors_equal]
  erw [← Canon.SymmetricMonoidalBicategoryData.tensor.map₂_comp_assoc,
    ← Canon.SymmetricMonoidalBicategoryData.tensor.map₂_comp_assoc]
  simp

/-- Associated merges behind an associative action agree, read in front of any 1-cell. -/
theorem pantsCarries_assoc {X Y : M} {p : tensorObj a X ⟶ X} {μ : Carries (pantsHead m X) p p}
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ) μ)
      (BicatSquare.paste (pantsHeadNat m p) μ) (pantsAssoc α X) μ)
    (f : Y ⟶ X) :
    (pantsAssoc α Y).inv ▷ (tensorHom (𝟙 a) f ≫ p) ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) (pantsHead m Y) ◁ (Carries.comp (pantsHeadNat m f) μ).symm.hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _ ≪≫
          tensorIso (Iso.refl (𝟙 a)) (Carries.comp (pantsHeadNat m f) μ).symm) p).hom =
      (α_ _ _ _).hom ≫ pantsHead m (tensorObj a Y) ◁
          (Carries.comp (pantsHeadNat m f) μ).symm.hom ≫
        (Carries.comp (pantsHeadNat m (tensorHom (𝟙 a) f ≫ p)) μ).symm.hom := by
  have h := (pantsAssoc_natural m α f).comp hA
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
  have k : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Carries.comp (pantsHeadNat m f) μ))
        (Carries.comp (pantsHeadNat m f) μ))
      (BicatSquare.paste (pantsHeadNat m (tensorHom (𝟙 a) f ≫ p))
        (Carries.comp (pantsHeadNat m f) μ))
      (pantsAssoc α Y) μ := by
    rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides]
    exact h.changeSides _ _
  rw [tensor_id_eq_compTensorLeft] at k
  simp only [BicatSquare.IsCompatible] at k
  generalize Carries.comp (pantsHeadNat m f) μ = M₂ at k ⊢
  simp only [Carries.comp]
  generalize pantsHeadNat m (tensorHom (𝟙 a) f ≫ p) = N₂ at k ⊢
  generalize pantsAssoc α Y = A at k ⊢
  generalize compTensorLeft a (pantsHead m Y) (tensorHom (𝟙 a) f ≫ p) = Ce at k ⊢
  exact undo_pastes A M₂ N₂ μ _ (tensorIso (Iso.refl (𝟙 a)) M₂) Ce k

/-- Associated merges in front of a forest agree. -/
theorem mergeCell_assoc
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
        (merge m α q c))
      (BicatSquare.paste (pantsHeadNat m (act m q c)) (merge m α q c))
      (pantsAssoc α (slots a q)) (merge m α q c))
    (cs : NestColouring q L) :
    (pantsAssoc α (nest (letterObj a) L)).inv ▷ openForest m i q (L := PUnit.unit :: L) (c, cs) ≫
        (α_ _ _ _).hom ≫ tensorHom (𝟙 a) (pantsHead m (nest (letterObj a) L)) ◁
          (mergeCell α c cs).hom ≫
        (liftCell (m := m) (i := i) (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: L)
          (f := pantsHead m (nest (letterObj a) L))
          (cs := ((c, cs) : NestColouring q (PUnit.unit :: L)))
          (cs' := ((c, c, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: L))) c
          (mergeCell α c cs)).hom =
      (α_ _ _ _).hom ≫ pantsHead m (tensorObj a (nest (letterObj a) L)) ◁
          (mergeCell α c cs).hom ≫
        (mergeCell (L := PUnit.unit :: L) α c (c, cs)).hom := by
  simp only [liftCell, mergeCell_eq]
  exact pantsCarries_assoc α hA (openForest m i q cs)

/-- A cup merged into a letter of a forest disappears. -/
theorem mergeCell_leftUnit
    (hB : BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q c)) (merge m α q c))
      (BicatSquare.id (act m q c)) (pantsLeftUnit l (slots a q)) (absorb m l q c))
    (cs : NestColouring q L) :
    cupHead i (tensorObj a (nest (letterObj a) L)) ◁ (mergeCell α c cs).hom ≫
        (unitCell (L := PUnit.unit :: L) l c (c, cs)).hom =
      (α_ _ _ _).inv ≫ (pantsLeftUnit l (nest (letterObj a) L)).hom ▷ _ ≫ (λ_ _).hom := by
  have h := (pantsLeftUnit_natural (openForest m i q cs) l).comp hB
  rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
  have k : BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (openForest m i q (L := PUnit.unit :: L) (c, cs)))
        (Carries.comp (pantsHeadNat m (openForest m i q cs)) (merge m α q c)))
      (BicatSquare.id (openForest m i q (L := PUnit.unit :: L) (c, cs)))
      (pantsLeftUnit l (nest (letterObj a) L)) (absorb m l q c) := by
    change BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) _ ≫ act m q c)) _) _ _ _
    rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    exact h
  simp only [unitCell, mergeCell_eq]
  exact leftUnit_along k

open Canon.SymmetricMonoidalBicategoryData (tensorId tensorHom₂) in
/-- An absorbed insertion behind a factor, from a square. -/
theorem tensorLeft_unitCell {Y Y' X X' : M} {U₁ : Y ⟶ Y'} {g : Y' ⟶ X'} {f : Y ⟶ X}
    {V : X ⟶ X'} {R : X' ⟶ X} (N₀ : BicatSquare U₁ V f g) (υ : V ≫ R ≅ 𝟙 X) :
    tensorHom (𝟙 a) U₁ ◁ (compTensorLeft a g R).hom ≫ (compTensorLeft a U₁ (g ≫ R)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ N₀.inv ▷ R ≫ (α_ _ _ _).hom ≫ f ◁ υ.hom ≫
          (ρ_ f).hom) =
      (α_ _ _ _).inv ≫ (BicatSquare.tensor (BicatSquare.id (𝟙 a)) N₀).inv ▷ tensorHom (𝟙 a) R ≫
        (α_ _ _ _).hom ≫ tensorHom (𝟙 a) f ◁
          (compTensorLeft a V R ≪≫ tensorIso (Iso.refl _) υ ≪≫ tensorId a X).hom ≫
        (ρ_ _).hom := by
  have hc : ∀ {x y : M} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 a)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 a)) η ≫ tensorHom₂ (𝟙 (𝟙 a)) θ := by
    intro x y k k₁ k₂ η θ
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  have h₁ := Canon.SymmetricMonoidalBicategoryData.compTensorLeft_assoc a U₁ g R
  have h₁' : tensorHom (𝟙 a) U₁ ◁ (compTensorLeft a g R).hom ≫
      (compTensorLeft a U₁ (g ≫ R)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ U₁ g R).inv =
      (α_ _ _ _).inv ≫ (compTensorLeft a U₁ g).hom ▷ tensorHom (𝟙 a) R ≫
        (compTensorLeft a (U₁ ≫ g) R).hom := by
    rw [← cancel_epi (α_ (tensorHom (𝟙 a) U₁) (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) R)).hom,
      ← reassoc_of% h₁, ← hc, Iso.hom_inv_id, Canon.HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have h₂ := Canon.HomFunctor.compTensorLeft_natural_left a N₀.inv R
  have h₃ := Canon.SymmetricMonoidalBicategoryData.compTensorLeft_assoc a f V R
  have h₄ := Canon.HomFunctor.compTensorLeft_natural_right a f υ.hom
  have h₅ := Canon.SymmetricMonoidalBicategoryData.compTensorLeft_comp_id a f
  have h₃' : (compTensorLeft a (f ≫ V) R).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ f V R).hom =
      (compTensorLeft a f V).inv ▷ tensorHom (𝟙 a) R ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) f ◁ (compTensorLeft a V R).hom ≫ (compTensorLeft a f (V ≫ R)).hom := by
    rw [← h₃, inv_hom_whiskerRight_assoc]
  have h₅' : (compTensorLeft a f (𝟙 X)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ρ_ f).hom =
      tensorHom (𝟙 a) f ◁ (tensorId a X).hom ≫ (ρ_ _).hom := by
    rw [← h₅, whiskerLeft_hom_inv_assoc]
  simp only [hc]
  rw [reassoc_of% h₁', ← reassoc_of% h₂, reassoc_of% h₃', ← reassoc_of% h₄, h₅',
    tensor_id_eq_compTensorLeft]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_comp]
  rfl

open Canon.SymmetricMonoidalBicategoryData (tensorId) in
/-- A cup absorbed by a colour, behind a further slot. -/
abbrev absorbBehind (q : ℕ) (c : Fin q) :
    tensorHom (𝟙 a) (cupHead i (slots a q)) ≫ tensorHom (𝟙 a) (act m q c) ≅
      𝟙 (tensorObj a (slots a q)) :=
  compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (absorb m l q c) ≪≫ tensorId a _

variable (r : tensorHom (𝟙 a) i ≫ m ≅
  (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv)

/-- The right unit at the slots carried along the action of a colour. -/
theorem rightTriangle_act (hT : HeadTriangle α l r (slots a q))
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
        (merge m α q c))
      (BicatSquare.paste (pantsHeadNat m (act m q c)) (merge m α q c))
      (pantsAssoc α (slots a q)) (merge m α q c))
    (hB : BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q c)) (merge m α q c))
      (BicatSquare.id (act m q c)) (pantsLeftUnit l (slots a q)) (absorb m l q c)) :
    tensorHom (𝟙 a) (cupHead i (slots a q)) ◁ (merge m α q c).hom ≫ (α_ _ _ _).inv ≫
        (pantsRightUnit r (slots a q)).hom ▷ act m q c =
      (α_ _ _ _).inv ≫ (absorbBehind l q c).hom ▷ act m q c := by
  have hR := pantsRightUnit_natural r (act m q c)
  have hC := (Canon.SymmetricMonoidalBicategoryData.isCompatible_compTensorLeft (𝟙 a)
    (cupHeadNat i (act m q c)) (merge m α q c)).trans
    (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor hB).trans
      (BicatSquare.isCompatible_tensor_id (𝟙 a) (act m q c)))
  unfold HeadTriangle at hT
  simp only [BicatSquare.IsCompatible] at hR hC hA
  refine Canon.whiskerLeft_injective_of_iso (absorbBehind l q c) ?_
  exact triangle_along hT hC hR hA

/-- A cup merged from the right into a letter of a forest disappears. -/
theorem mergeCell_rightUnit
    (hR : tensorHom (𝟙 a) (cupHead i (slots a q)) ◁ (merge m α q c).hom ≫ (α_ _ _ _).inv ≫
        (pantsRightUnit r (slots a q)).hom ▷ act m q c =
      (α_ _ _ _).inv ≫ (absorbBehind l q c).hom ▷ act m q c)
    (cs : NestColouring q L) :
    tensorHom (𝟙 a) (cupHead i (nest (letterObj a) L)) ◁ (mergeCell α c cs).hom ≫
        (liftCell (m := m) (i := i) (L := L) (L' := PUnit.unit :: L)
          (f := cupHead i (nest (letterObj a) L)) (cs := ((c, cs) : NestColouring q _))
          (cs' := cs) c (unitCell l c cs)).hom =
      (α_ _ _ _).inv ≫ (pantsRightUnit r (nest (letterObj a) L)).hom ▷ _ ≫ (λ_ _).hom := by
  have hΦ := tensorLeft_unitCell (a := a) (cupHeadNat i (openForest m i q cs)) (absorb m l q c)
  have hn := pantsRightUnit_natural r (openForest m i q cs)
  simp only [BicatSquare.IsCompatible] at hn
  refine Eq.trans ?_ (triangle_pullback hΦ hR hn)
  simp [mergeCell, liftCell, unitCell]

end BordismPresentation.Push.Forest
