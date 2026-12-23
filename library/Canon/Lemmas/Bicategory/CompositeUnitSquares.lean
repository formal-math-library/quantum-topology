/-
The unit squares of a composite monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.UnitSquares

/-!
# The unit squares of a composite

The squares of `δ` and of `γ` of a composite `KH` are, through the comparisons of the ends, the
pastings of those of `K` with the images of those of `H` (`compδEndSquare`, `compγSquare`), and
so is the mate `δSquare` (`compδSquare`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Pastings

variable {D : Type*} [Bicategory D] {E : Type*} [Bicategory E] (K : E ⥤ᵖ D)

/-- A right unit cell of a composite as a square, over plain cells. -/
theorem core_compRightUnit {P Q Q' : D} {a₀ a₁ a₂ a₃ : E} {W : P ⟶ Q} {f : Q ⟶ Q'}
    {xc : P ⟶ Q'} {κ₀ : Q ⟶ K.obj a₀} {κ₁ : Q' ⟶ K.obj a₁} {j : a₀ ⟶ a₁} {h : a₁ ⟶ a₂}
    {hR : a₂ ⟶ a₃} {rA : a₀ ⟶ a₃} {rA' : P ⟶ K.obj a₃} (M : W ≫ f ≅ xc)
    (N : f ≫ κ₁ ≅ κ₀ ≫ K.map j) (δH : j ≫ h ≫ hR ≅ rA) (δK : W ≫ κ₀ ≫ K.map rA ≅ rA')
    (F : xc ≅ W ≫ f) (hF : F = M.symm) :
    SquareComm
      (pasteNat (ρ_ rA' ≪≫ δK.symm ≪≫ (α_ W κ₀ _).symm)
        (K.mapSquare (ρ_ rA ≪≫ δH.symm ≪≫ (α_ j h hR).symm)))
      (ρ_ rA' ≪≫ (whiskerRightIso F _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso W (whiskerLeftIso f (α_ κ₁ (K.map h) (K.map hR)) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso W (whiskerRightIso N _) ≪≫ whiskerLeftIso W (α_ _ _ _) ≪≫
          whiskerLeftIso W (whiskerLeftIso κ₀ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso δH)) ≪≫
          δK).symm ≪≫ (α_ xc (κ₁ ≫ K.map h) (K.map hR)).symm)
      (whiskerLeftIso (W ≫ κ₀) (K.mapComp j h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso W N.symm ≪≫ (α_ _ _ _).symm) _ ≪≫
        α_ _ _ _ ≪≫ whiskerRightIso M (κ₁ ≫ K.map h)).hom
      (λ_ (K.map (𝟙 a₃)) ≪≫ K.mapId a₃).hom := by
  subst hF
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [pasteNat, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator]
  simp [Pseudofunctor.map₂_right_unitor, K.map₂_iso_inv]
  rw [← whisker_exchange δK.hom]
  simp
  bicategory

/-- A left unit cell of a composite as a square, over plain cells. -/
theorem core_compLeftUnit {P Q Q' : D} {a₀ a₁ a₂ a₃ : E} {W : P ⟶ Q} {f : Q ⟶ Q'}
    {xc : P ⟶ Q'} {κ₀ : Q ⟶ K.obj a₀} {κ₁ : Q' ⟶ K.obj a₁} {j : a₀ ⟶ a₁} {h : a₁ ⟶ a₂}
    {hL : a₂ ⟶ a₃} {lA : a₀ ⟶ a₃} {lA' : P ⟶ K.obj a₃} (M : W ≫ f ≅ xc)
    (N : f ≫ κ₁ ≅ κ₀ ≫ K.map j) (γH : lA ≅ j ≫ h ≫ hL) (γK : lA' ≅ W ≫ κ₀ ≫ K.map lA)
    (F : W ≫ f ≅ xc) (hF : F = M) :
    SquareComm
      (pasteNat (ρ_ lA' ≪≫ γK ≪≫ (α_ W κ₀ _).symm)
        (K.mapSquare (ρ_ lA ≪≫ γH ≪≫ (α_ j h hL).symm)))
      (ρ_ lA' ≪≫ (γK ≪≫ whiskerLeftIso W (whiskerLeftIso κ₀ (K.map₂Iso γH ≪≫
            K.mapComp₃ _ _ _)) ≪≫
          whiskerLeftIso W (α_ _ _ _).symm ≪≫ whiskerLeftIso W (whiskerRightIso N.symm _) ≪≫
          whiskerLeftIso W (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso F _ ≪≫
          whiskerLeftIso xc (α_ κ₁ (K.map h) (K.map hL)).symm) ≪≫
        (α_ xc (κ₁ ≫ K.map h) (K.map hL)).symm)
      (whiskerLeftIso (W ≫ κ₀) (K.mapComp j h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso W N.symm ≪≫ (α_ _ _ _).symm) _ ≪≫
        α_ _ _ _ ≪≫ whiskerRightIso M (κ₁ ≫ K.map h)).hom
      (λ_ (K.map (𝟙 a₃)) ≪≫ K.mapId a₃).hom := by
  subst hF
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [pasteNat, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator]
  simp [Pseudofunctor.map₂_right_unitor, K.map₂_iso_inv]
  rw [← whisker_exchange γK.inv]
  simp
  bicategory

/-- The inverse of a merge written cell by cell. -/
theorem core_front_right {a b c : D} {W : a ⟶ b} {f g : b ⟶ c} {xc z : a ⟶ c} {M : W ≫ g ≅ xc}
    (Y : g ≅ f) (T : W ≫ f ≅ z) (X : z ≅ xc) (h : M.hom = W ◁ Y.hom ≫ (T ≪≫ X).hom) :
    X.symm ≪≫ T.symm ≪≫ whiskerLeftIso W Y.symm = M.symm := by
  ext
  rw [Iso.symm_hom, ← cancel_mono M.hom, Iso.inv_hom_id, h]
  simp

/-- A merge written cell by cell. -/
theorem core_front_left {a b c : D} {W : a ⟶ b} {f g : b ⟶ c} {xc z : a ⟶ c} {M : W ≫ g ≅ xc}
    (Y : g ≅ f) (T : W ≫ f ≅ z) (X : z ≅ xc)
    (h : M.inv = (X.symm ≪≫ T.symm).hom ≫ W ◁ Y.symm.hom) :
    whiskerLeftIso W Y ≪≫ T ≪≫ X = M := by
  ext
  rw [← cancel_mono M.inv, Iso.hom_inv_id, h]
  simp

end Pastings

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The comparison of the end `(1 ⊗ ι) ≫ χ` of a composite. -/
abbrev unitEndRight (A : M) :=
  compTensorEnd (H := H) (Z₂ := (SymBicatComp.compMonoidal H K).ι.hom) (X₂ := K.ι.hom)
    (Y₂ := H.ι.hom) (H.idEndIso K A) (Iso.refl _)

/-- The comparison of the end `(ι ⊗ 1) ≫ χ` of a composite. -/
abbrev unitEndLeft (A : M) :=
  compTensorEnd (H := H) (Z₁ := (SymBicatComp.compMonoidal H K).ι.hom) (X₁ := K.ι.hom)
    (Y₁ := H.ι.hom) (Iso.refl _) (H.idEndIso K A)

/-- The right unit square of a composite. -/
theorem compδEndSquare (A : M) :
    SquareComm (pasteNat (K.δEndSquare (H.obj A)) (K.mapSquare (H.δEndSquare A)))
      ((SymBicatComp.compMonoidal H K).δEndSquare A) (H.unitEndRight K A).hom
      (H.idEndIso K A).hom := by
  refine core_compRightUnit K.toPseudofunctor
    (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (λ_ _ ≪≫ K.mapId _) (Iso.refl _))
    (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) H.ι.hom) (H.δ A) (K.δ (H.obj A))
    (S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫ (tensorator S''.tensor _ _ _ _).symm ≪≫
      whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))) ?_
  exact core_front_right (S''.tensorHomIso (K.mapId (H.obj A)) (Iso.refl _))
    (tensorator S''.tensor _ _ _ _) (S''.tensorHomIso (λ_ _) (Iso.refl _))
    (tensorator_unit_left _ _ _)

/-- The left unit square of a composite. -/
theorem compγSquare (A : M) :
    SquareComm (pasteNat (K.γSquare (H.obj A)) (K.mapSquare (H.γSquare A)))
      ((SymBicatComp.compMonoidal H K).γSquare A) (H.unitEndLeft K A).hom
      (H.idEndIso K A).hom := by
  refine core_compLeftUnit K.toPseudofunctor
    (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _ ≪≫ K.mapId _))
    (tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj A))) (H.γ A) (K.γ (H.obj A))
    (whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
      tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)) ?_
  exact core_front_left (S''.tensorHomIso (Iso.refl _) (K.mapId (H.obj A)))
    (tensorator S''.tensor _ _ _ _) (S''.tensorHomIso (Iso.refl _) (λ_ _))
    (tensorator_unit_right _ _ _)

/-- The mate of the right unit square of a composite. -/
theorem compδSquare (A : M) :
    SquareComm (pasteNat (K.δSquare (H.obj A)) (K.mapSquare (H.δSquare A)))
      ((SymBicatComp.compMonoidal H K).δSquare A) (H.idEndIso K A).hom
      (H.unitEndRight K A).hom := by
  simp only [δSquare]
  rw [Pseudofunctor.mapSquare_mateSquare]
  exact SquareComm.pasteNat_mateSquare _ _
    (K.toPseudofunctor.mapAdjunction
      (Equivalence.appAdjunction U'.rightUnitor (H.obj A))).left_triangle
    (H.toPseudofunctor.mapUnitIso_comp K.toPseudofunctor _).symm _
    (H.compδEndSquare K A)

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
