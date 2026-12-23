/-
Unit squares at arbitrary ends and the middle 2-unitors.
-/
import Canon.Lemmas.Bicategory.OverCubes

/-!
# The unit squares at arbitrary ends

The squares of `γ`, `δ` and of the mate of `δ` are transported along a 1-cell `e : z ⟶ H A` by
the naturality of the unitors (`γSquareAt`, `δEndSquareAt`, `δSquareAt`); each closes a cube with
the one at identity ends.  So (HTA2) gives the relation of the middle 2-unitors at two arbitrary
1-cells (`middleAt_legsComm`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H : MonoidalHomomorphismData U U'}

variable {P : M'} {A : M} (e : P ⟶ H.obj A)

/-- The square of `γ` along a 1-cell. -/
def γSquareAt :
    U'.lApp P ≫ e ≅ H.tensorEnd H.ι.hom e ≫ H.map (U.lApp A) :=
  conjSquare (pasteNat (U'.lNat e).symm (H.γSquare A)) (endMerge (λ_ H.ι.hom) (ρ_ e)) (ρ_ e)

/-- The square of `δ` along a 1-cell. -/
def δEndSquareAt :
    U'.rApp P ≫ e ≅ H.tensorEnd e H.ι.hom ≫ H.map (U.rApp A) :=
  conjSquare (pasteNat (U'.rNat e).symm (H.δEndSquare A)) (endMerge (ρ_ e) (λ_ H.ι.hom)) (ρ_ e)

/-- The mate of the square of `δ` along a 1-cell. -/
def δSquareAt :
    U'.rInvApp P ≫ H.tensorEnd e H.ι.hom ≅ e ≫ H.map (U.rInvApp A) :=
  conjSquare (pasteNat (U'.rInvNat e).symm (H.δSquare A)) (ρ_ e) (endMerge (ρ_ e) (λ_ H.ι.hom))

/-- The square of `γ` along a 1-cell closes a cube with the one at identity ends. -/
theorem γSquareAt_cube :
    SquareComm (pasteNat (U'.lNat e) (rhoFace (ρ_ e)))
      (pasteNat ((SymBicatGeneral.idMTD H).endFace (rhoFace (λ_ H.ι.hom)) (rhoFace (ρ_ e)))
        ((SymBicatGeneral.idMTD H).naturality (U.lApp A)).symm)
      (γSquareAt e).hom (H.γSquare A).hom := by
  rw [endFace_rhoFace]
  exact core_conjCube (U'.lNat e) (H.γSquare A) (endMerge (λ_ H.ι.hom) (ρ_ e)) (ρ_ e) _
    (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- The square of `δ` along a 1-cell closes a cube with the one at identity ends. -/
theorem δEndSquareAt_cube :
    SquareComm (pasteNat (U'.rNat e) (rhoFace (ρ_ e)))
      (pasteNat ((SymBicatGeneral.idMTD H).endFace (rhoFace (ρ_ e)) (rhoFace (λ_ H.ι.hom)))
        ((SymBicatGeneral.idMTD H).naturality (U.rApp A)).symm)
      (δEndSquareAt e).hom (H.δEndSquare A).hom := by
  rw [endFace_rhoFace]
  exact core_conjCube (U'.rNat e) (H.δEndSquare A) (endMerge (ρ_ e) (λ_ H.ι.hom)) (ρ_ e) _
    (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- The mate of the square of `δ` along a 1-cell closes a cube with the one at identity ends. -/
theorem δSquareAt_cube :
    SquareComm (pasteNat (U'.rInvNat e) ((SymBicatGeneral.idMTD H).endFace (rhoFace (ρ_ e))
        (rhoFace (λ_ H.ι.hom))))
      (pasteNat (rhoFace (ρ_ e)) ((SymBicatGeneral.idMTD H).naturality (U.rInvApp A)).symm)
      (δSquareAt e).hom (H.δSquare A).hom := by
  rw [endFace_rhoFace]
  exact core_conjCube (U'.rInvNat e) (H.δSquare A) (ρ_ e) (endMerge (ρ_ e) (λ_ H.ι.hom)) _
    (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

end

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- (HTA2) at two arbitrary 1-cells: the pasting of the unit squares commutes with the unit
square, along the two middle 2-unitors. -/
theorem middleAt_legsComm (hH : H.HTA2 MB MB') {P Q : M'} {A B : M} (e₁ : P ⟶ H.obj A)
    (e₂ : Q ⟶ H.obj B) :
    LegsComm
      (sqVPaste (H.tensorSquare (δSquareAt e₁) (H.toPseudofunctor.idOver e₂))
        (sqVPaste (H.ωSquareAt e₁ H.ι.hom e₂)
          (H.tensorSquare (H.toPseudofunctor.idOver e₁) (γSquareAt e₂))))
      (unitSquare (H.tensorEnd e₁ e₂)) (MB'.twoUnitors.μFig P Q).hom
      ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.twoUnitors.μFig A B) ≪≫ H.mapId _).hom := by
  let θ' := SymBicatGeneral.idMTD H
  have hω : θ'.AssocCube := θ'.mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H)
  let f₁ := rhoFace (ρ_ e₁)
  let f₂ := rhoFace (ρ_ e₂)
  let fι := rhoFace (λ_ H.ι.hom)
  let f₁₂ := rhoFace (Iso.refl (MB'.tensorHom e₁ e₂ ≫ H.χApp A B))
  have h₁ := (θ'.tensorSquareCube (δSquareAt_cube e₁) (idOver_cube (H := H) e₂)).congr_cube
    (eR := Iso.refl _) (eR' := Iso.refl _) (eL := Iso.refl _) (eL' := H.unitEnd A B)
    (L' := f₁₂) (W := H.tensorSquare (δSquareAt e₁) (H.toPseudofunctor.idOver e₂))
    (W' := H.unitFirst A B)
    (SquareComm.refl _) (endFace_unitEnd_squareComm e₁ e₂) (SquareComm.refl _)
    (conjSquare_squareComm _ _ _)
  have h₂ := θ'.ωAtCube hω f₁ fι f₂
  have h₃ := (θ'.tensorSquareCube (idOver_cube (H := H) e₁) (γSquareAt_cube e₂)).congr_cube
    (eR := Iso.refl _) (eR' := H.unitEnd A B) (eL := Iso.refl _) (eL' := Iso.refl _)
    (R' := f₁₂) (W := H.tensorSquare (H.toPseudofunctor.idOver e₁) (γSquareAt e₂))
    (W' := H.unitLast A B)
    (endFace_unitEnd_squareComm e₁ e₂) (SquareComm.refl _) (SquareComm.refl _)
    (conjSquare_squareComm _ _ _)
  refine LegsComm.of_cubes (λ_ (𝟙 _)) (SquareComm.stack h₁ (SquareComm.stack h₂ h₃))
    (A₀ := idNat (MB'.tensorHom e₁ e₂)) (N₀ := idNat (θ'.app (MB.tensorObj A B)))
    ((SquareComm.leftUnitor_hom _).comp (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)))
    ?_ ?_ ((hta2_iff H).1 hH A B)
  · exact (SquareComm.whiskerLeft _ (MB'.twoUnitors.middle_naturality e₁ e₂)).comp <|
      (MB'.tensorator_squareComm _ _ _ _).comp <|
      (MB'.tensorNat_squareComm (MB'.tensorUnit.rightUnitor.counit.hom.as.naturality e₁)
        (SquareComm.leftUnitor_hom _)).comp <|
      SquareComm.mapId_hom MB'.tensor (a := (P, Q)) (a' := (H.obj A, H.obj B)) (e₁ ×ₘ e₂)
  · exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp <|
      (θ'.naturality_symm_map₂ _).comp (θ'.naturality_symm_mapId _)

end CategoryTheory.Bicategory.MonoidalHomomorphismData
