import Canon.Lemmas.Bicategory.OverUnits
import Canon.Lemmas.Bicategory.TransformedEnds

/-!
# Unit squares along a monoidal transformation

The squares that put the unitors over one another along a monoidal homomorphism `H`, at arbitrary
ends, correspond to those along `H'` when there is a monoidal transformation from `H` to `H'`.

## Main results

* `CategoryTheory.Bicategory.MonoidalTransformationData.γSquareAt_squareComm`: the left unitors.
* `CategoryTheory.Bicategory.MonoidalTransformationData.δSquareAt_squareComm`: the inverse right
  unitors.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalTransformationData

open MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData H H')
  {P P' : M'} {A : M}

section Faces

variable {m : P ⟶ P'} {X : P ⟶ H.obj A} {X' : P' ⟶ H'.obj A} (σ : m ≫ X' ≅ X ≫ θ.app A)

/-- The left unitor closes a cube with a square tensored with the unit. -/
theorem lFaceCube :
    SquareComm (pasteNat (U'.lNat m) σ)
      (pasteNat (S'.tensorNat (idNat (𝟙 U'.unit)) σ) (U'.lNat (θ.app A)))
      (U'.lNat X).symm.hom (U'.lNat X').symm.hom := by
  have h := SquareComm.inv _ _
    (SquareComm.transpose _ _ _ _ _ _ (U'.leftUnitor.hom.naturality_cube σ))
  have e₁ : ((Bicategory.Prod.sectR U'.unit M').toPseudofunctor.comp S'.tensor).mapSquare σ =
      S'.tensorNat (idNat (𝟙 U'.unit)) σ := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans (congrArg S'.tensor.mapSquare ?_)
    refine Iso.ext (Prod.ext ?_ ?_)
    · change (ρ_ (𝟙 U'.unit)).hom ≫ 𝟙 _ ≫ (ρ_ (𝟙 U'.unit)).inv =
        (ρ_ (𝟙 U'.unit)).hom ≫ (λ_ (𝟙 U'.unit)).inv
      simp
    · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
      simp
  have e₂ : (Pseudofunctor.id M').mapSquare σ = σ := by
    ext
    change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  rw [e₁, e₂] at h
  exact h

/-- The inverse right unitor closes a cube with a square tensored with the unit. -/
theorem rInvFaceCube :
    SquareComm (pasteNat (U'.rInvNat m) (S'.tensorNat σ (idNat (𝟙 U'.unit))))
      (pasteNat σ (U'.rInvNat (θ.app A))) (U'.rInvNat X).symm.hom (U'.rInvNat X').symm.hom := by
  have h := SquareComm.inv _ _
    (SquareComm.transpose _ _ _ _ _ _ (U'.rightUnitor.inv.naturality_cube σ))
  have e₁ : ((Bicategory.Prod.sectL M' U'.unit).toPseudofunctor.comp S'.tensor).mapSquare σ =
      S'.tensorNat σ (idNat (𝟙 U'.unit)) := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans (congrArg S'.tensor.mapSquare ?_)
    refine Iso.ext (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
      simp
    · change (λ_ (𝟙 U'.unit)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙 U'.unit)).inv =
        (ρ_ (𝟙 U'.unit)).hom ≫ (λ_ (𝟙 U'.unit)).inv
      simp
  have e₂ : (Pseudofunctor.id M').mapSquare σ = σ := by
    ext
    change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  rw [e₁, e₂] at h
  exact h

/-- The squares of the left unitor at arbitrary ends close a cube. -/
theorem γAtCube (hγ : θ.LeftUnitCube) :
    SquareComm (pasteNat (U'.lNat m) σ)
      (pasteNat (θ.endFace θ.unitFace σ) (θ.naturality (U.lApp A)).symm)
      (γSquareAt X).hom (γSquareAt X').hom :=
  ((θ.lFaceCube σ).pasteNat_cube (θ.leftUnitCube_iff.1 hγ A)).congr_cube
    (SquareComm.rightUnitor_hom _)
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.leftUnitor_hom _) (SquareComm.rightUnitor_hom _))) _)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

/-- The squares of the inverse right unitor at arbitrary ends close a cube. -/
theorem δAtCube (hδ : θ.MateRightUnitCube) :
    SquareComm (pasteNat (U'.rInvNat m) (θ.endFace σ θ.unitFace))
      (pasteNat σ (θ.naturality (U.rInvApp A)).symm) (δSquareAt X).hom (δSquareAt X').hom :=
  ((θ.rInvFaceCube σ).pasteNat_cube (hδ A)).congr_cube
    ((SquareComm.associator_inv _ _ _).comp <|
      SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
        (S'.tensorNat_squareComm (SquareComm.rightUnitor_hom _) (SquareComm.leftUnitor_hom _))) _)
    (SquareComm.rightUnitor_hom _)
    (conjSquare_squareComm _ _ _) (conjSquare_squareComm _ _ _)

end Faces

variable {X : P ⟶ H.obj A} {X' : P ⟶ H'.obj A}

/-- The squares of the left unitor along a transformation. -/
theorem γSquareAt_squareComm (hγ : θ.LeftUnitCube) (c : X ≫ θ.app A ≅ X') :
    SquareComm (pasteNat (γSquareAt X) (θ.naturality (U.lApp A))) (γSquareAt X')
      (θ.tensorEndIso θ.unitMod c).hom c.hom := by
  let I := SymBicatGeneral.idMTD H'
  have h₁ := θ.γAtCube (Iso.refl (X ≫ θ.app A)) hγ
  have h₂ := I.γAtCube (rhoFace c) (I.mbta2_iff_leftUnitCube.1 (SymBicatGeneral.idMTD_mbta2 H'))
  have hι : I.unitFace = rhoFace (λ_ H'.ι.hom) := rfl
  rw [hι] at h₂
  simp only [I, endFace_rhoFace] at h₂
  have h := SquareComm.of_cubes (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])
    h₁ h₂
  simp only [endFace_endMerge] at h
  simpa using h

/-- The squares of the inverse right unitor along a transformation. -/
theorem δSquareAt_squareComm (hδ : θ.MateRightUnitCube) (c : X ≫ θ.app A ≅ X') :
    SquareComm (pasteNat (δSquareAt X) (θ.naturality (U.rInvApp A))) (δSquareAt X')
      c.hom (θ.tensorEndIso c θ.unitMod).hom := by
  let I := SymBicatGeneral.idMTD H'
  have h₁ := θ.δAtCube (Iso.refl (X ≫ θ.app A)) hδ
  have h₂ := I.δAtCube (rhoFace c) (I.rightUnitCube_iff_mate.1
    (I.mbta3_iff_rightUnitCube.1 (SymBicatGeneral.idMTD_mbta3 H')))
  have hι : I.unitFace = rhoFace (λ_ H'.ι.hom) := rfl
  rw [hι] at h₂
  simp only [I, endFace_rhoFace] at h₂
  have h := SquareComm.of_cubes (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])
    h₁ h₂
  simp only [endFace_endMerge] at h
  simpa using h

end CategoryTheory.Bicategory.MonoidalTransformationData
