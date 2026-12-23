/-
The hexagon equations of a braided pseudomonoid as relations between pasted squares.
-/
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.Bicategory.PseudomonoidPentagonSquares

/-!
# The hexagon equations as relations between squares

A braiding `c : m ≅ b ≫ m` of a multiplication `m : A ⊗ A → A` is read as a square `braidSquare`
on the braiding `b` of the bicategory.  Tensored with an identity through `m` it gives the squares
`braidLeft` of `c ⊗ 1` and `braidRight` of `1 ⊗ c`; pasted with a naturality square of `b` it gives
the squares `braidOuter` and `braidOuterLeft` on the braidings of `A` with `A ⊗ A` and of `A ⊗ A`
with `A`.

## Main results

* `hexagonLaw_iff_legsComm`: the hexagon equation for one factor braided past two is the relation
  of the two pastings of these squares and of the square of the associator with the hexagonator.
* `hexagonLaw'_iff_legsComm`: the same for two factors braided past one and the inverse associator,
  whose square is the mate of that of the associator (`assocInvSquare_eq`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PseudomonoidSquares

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {β : Braiding S} {A : B}
  (m : S.tensorObj A A ⟶ A) (c : m ≅ β.bApp A A ≫ m)

/-- A braiding of `m` as a square on the braiding of the bicategory. -/
def braidSquare : β.bApp A A ≫ m ≅ m ≫ 𝟙 A :=
  c.symm ≪≫ (ρ_ m).symm

/-- The square of `c ⊗ 1`. -/
def braidLeft : S.tensorHom (β.bApp A A) (𝟙 A) ≫ mulEnd m m (𝟙 A) ≅ mulEnd m m (𝟙 A) ≫ 𝟙 A :=
  mulSquare m (braidSquare m c) (Iso.refl (𝟙 A ≫ 𝟙 A))

/-- The square of `1 ⊗ c`. -/
def braidRight : S.tensorHom (𝟙 A) (β.bApp A A) ≫ mulEnd m (𝟙 A) m ≅ mulEnd m (𝟙 A) m ≫ 𝟙 A :=
  mulSquare m (Iso.refl (𝟙 A ≫ 𝟙 A)) (braidSquare m c)

/-- The square of `c` on the braiding of `A` with `A ⊗ A`. -/
def braidOuter : β.bApp A (S.tensorObj A A) ≫ mulEnd m m (𝟙 A) ≅ mulEnd m (𝟙 A) m ≫ 𝟙 A :=
  pasteNat (β.bNat (𝟙 A) m).symm (braidSquare m c)

/-- The square of `c` on the braiding of `A ⊗ A` with `A`. -/
def braidOuterLeft : β.bApp (S.tensorObj A A) A ≫ mulEnd m (𝟙 A) m ≅ mulEnd m m (𝟙 A) ≫ 𝟙 A :=
  pasteNat (β.bNat m (𝟙 A)).symm (braidSquare m c)

/-- The square of `c ⊗ 1` is `c ⊗ 1` whiskered by `m`. -/
theorem braidLeft_inv :
    (braidLeft m c).inv = (ρ_ _).hom ≫
      (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A).hom ▷ m ≫
        (α_ _ _ _).hom := by
  refine (mulSquare_inv m _ _).trans (whisker_eq _ (eq_whisker (congrArg (· ▷ m) ?_) _))
  refine Eq.trans (eq_whisker ?_ _) (Category.assoc _ _ _)
  refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
  exact congrArg S.tensor.map₂ (Prod.ext (by simp [braidSquare]) (by simp [unitors_inv_equal]))

/-- The square of `1 ⊗ c` is `1 ⊗ c` whiskered by `m`. -/
theorem braidRight_inv :
    (braidRight m c).inv = (ρ_ _).hom ≫
      (S.tensorHomIso (Iso.refl (𝟙 A)) c ≪≫ S.tensorCompLeft A (β.bApp A A) m).hom ▷ m ≫
        (α_ _ _ _).hom := by
  refine (mulSquare_inv m _ _).trans (whisker_eq _ (eq_whisker (congrArg (· ▷ m) ?_) _))
  refine Eq.trans (eq_whisker ?_ _) (Category.assoc _ _ _)
  refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
  exact congrArg S.tensor.map₂ (Prod.ext (by simp [unitors_inv_equal]) (by simp [braidSquare]))

/-- The two sides of the hexagon, over plain cells. -/
theorem core_hexagon {D : Type*} [Bicategory D] {P₀ P₁ R G : D} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₀}
    {e₀ : P₀ ⟶ R} {e₁ : P₁ ⟶ R} {m : R ⟶ G} {b₂ : R ⟶ R} {l : P₀ ⟶ P₀} {r : P₁ ⟶ P₁}
    (α : e₀ ≫ m ≅ a ≫ e₁ ≫ m) (c : m ≅ b₂ ≫ m) (n : e₁ ≫ b₂ ≅ b ≫ e₀) (p : e₀ ⟶ l ≫ e₀)
    (q : e₁ ⟶ r ≫ e₁) (h : a ≫ b ≫ a ≅ l ≫ a ≫ r) (sL : l ≫ e₀ ≫ m ≅ (e₀ ≫ m) ≫ 𝟙 G)
    (sR : r ≫ e₁ ≫ m ≅ (e₁ ≫ m) ≫ 𝟙 G) (hL : sL.inv = (ρ_ _).hom ≫ p ▷ m ≫ (α_ _ _ _).hom)
    (hR : sR.inv = (ρ_ _).hom ≫ q ▷ m ≫ (α_ _ _ _).hom) :
    LegsComm
        (sqVPaste (α.symm ≪≫ (ρ_ _).symm)
          (sqVPaste (pasteNat n.symm (c.symm ≪≫ (ρ_ m).symm)) (α.symm ≪≫ (ρ_ _).symm)))
        (sqVPaste sL (sqVPaste (α.symm ≪≫ (ρ_ _).symm) sR)) h.hom (𝟙 (𝟙 G ≫ 𝟙 G ≫ 𝟙 G)) ↔
      α.hom ⊗≫ (a ≫ e₁) ◁ c.hom ⊗≫ a ◁ n.hom ▷ m ⊗≫ (a ≫ b) ◁ α.hom ⊗≫
          𝟙 (a ≫ b ≫ a ≫ e₁ ≫ m) =
        p ▷ m ⊗≫ l ◁ α.hom ⊗≫ (l ≫ a) ◁ q ▷ m ⊗≫ h.inv ▷ (e₁ ≫ m) ⊗≫
          𝟙 (a ≫ b ≫ a ≫ e₁ ≫ m) := by
  rw [legsComm_iff_inv, whiskerLeft_id, Category.id_comp, ← cancel_mono (h.inv ▷ (e₁ ≫ m)),
    Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  let k : (e₀ ≫ m) ≫ 𝟙 G ≫ 𝟙 G ≫ 𝟙 G ≅ e₀ ≫ m :=
    whiskerLeftIso _ (λ_ _ ≪≫ λ_ _) ≪≫ ρ_ _
  let k' : a ≫ b ≫ a ≫ e₁ ≫ m ≅ (a ≫ b ≫ a) ≫ e₁ ≫ m :=
    whiskerLeftIso a (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm
  have h₁ : (sqVPaste (α.symm ≪≫ (ρ_ _).symm)
          (sqVPaste (pasteNat n.symm (c.symm ≪≫ (ρ_ m).symm)) (α.symm ≪≫ (ρ_ _).symm))).inv =
      k.hom ≫ (α.hom ⊗≫ (a ≫ e₁) ◁ c.hom ⊗≫ a ◁ n.hom ▷ m ⊗≫ (a ≫ b) ◁ α.hom ⊗≫
          𝟙 (a ≫ b ≫ a ≫ e₁ ≫ m)) ≫ k'.hom := by
    simp only [k, k', sqVPaste, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv, whiskerLeftIso_hom]
    bicategory
  have h₂ : (sqVPaste sL (sqVPaste (α.symm ≪≫ (ρ_ _).symm) sR)).inv ≫ h.inv ▷ (e₁ ≫ m) =
      k.hom ≫ (p ▷ m ⊗≫ l ◁ α.hom ⊗≫ (l ≫ a) ◁ q ▷ m ⊗≫ h.inv ▷ (e₁ ≫ m) ⊗≫
          𝟙 (a ≫ b ≫ a ≫ e₁ ≫ m)) ≫ k'.hom := by
    simp only [k, k', sqVPaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv, whiskerLeftIso_hom, hL, hR]
    bicategory
  rw [h₁, h₂, cancel_epi, cancel_mono]

/-- The hexagon equation for one factor braided past two as a relation between squares. -/
theorem hexagonLaw_iff_legsComm (H : Hexagonators β)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    BalancedPseudomonoid.HexagonLaw H m α c ↔
      LegsComm (sqVPaste (assocSquare m α) (sqVPaste (braidOuter m c) (assocSquare m α)))
        (sqVPaste (braidLeft m c) (sqVPaste (assocSquare m α) (braidRight m c)))
        (H.hexR A A A).hom (𝟙 (𝟙 A ≫ 𝟙 A ≫ 𝟙 A)) :=
  (core_hexagon α c (β.bNat (𝟙 A) m) _ _ (H.hexR A A A) _ _ (braidLeft_inv m c)
    (braidRight_inv m c)).symm

/-- The inverse associator as a square on the inverse associativity equivalence. -/
def assocInvSquare
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    S.assocInvApp A A A ≫ (S.tensorHom m (𝟙 A) ≫ m) ≅ (S.tensorHom (𝟙 A) m ≫ m) ≫ 𝟙 A :=
  (Pseudomonoid.assocInv m α).symm ≪≫ (ρ_ _).symm

/-- The inverse associator is the mate of the associator, over plain cells. -/
theorem core_assocInv {D : Type*} [Bicategory D] {P₀ P₁ G : D} {l : P₀ ⟶ P₁} {r : P₁ ⟶ P₀}
    {X : P₀ ⟶ G} {X' : P₁ ⟶ G} (ε : r ≫ l ≅ 𝟙 P₁) (α : X ≅ l ≫ X') :
    ((λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ α.symm).symm ≪≫ (ρ_ _).symm =
      mateSquare (λ_ (𝟙 G)).symm ε (α.symm ≪≫ (ρ_ X).symm) := by
  ext
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  bicategory

/-- The square of the inverse associator is the mate of that of the associator. -/
theorem assocInvSquare_eq
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    assocInvSquare m α =
      mateSquare (λ_ (𝟙 A)).symm (S.assocCounitIso A A A) (assocSquare m α) :=
  core_assocInv (S.assocCounitIso A A A) α

/-- The hexagon equation for two factors braided past one as a relation between squares. -/
theorem hexagonLaw'_iff_legsComm (H : Hexagonators β)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    BalancedPseudomonoid.HexagonLaw' H m α c ↔
      LegsComm
        (sqVPaste (assocInvSquare m α) (sqVPaste (braidOuterLeft m c) (assocInvSquare m α)))
        (sqVPaste (braidRight m c) (sqVPaste (assocInvSquare m α) (braidLeft m c)))
        (H.hexS A A A).hom (𝟙 (𝟙 A ≫ 𝟙 A ≫ 𝟙 A)) :=
  (core_hexagon (Pseudomonoid.assocInv m α) c (β.bNat m (𝟙 A)) _ _ (H.hexS A A A) _ _
    (braidRight_inv m c) (braidLeft_inv m c)).symm

end CategoryTheory.Bicategory.PseudomonoidSquares
