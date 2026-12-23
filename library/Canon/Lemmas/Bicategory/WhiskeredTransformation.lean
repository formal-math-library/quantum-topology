/-
Whiskered monoidal transformations satisfy the axioms of a monoidal transformation.
-/
import Canon.Lemmas.Bicategory.SymBicatTri
import Canon.Lemmas.Bicategory.TransformationCubes

/-!
# Whiskered monoidal transformations: the axioms

For a monoidal homomorphism `F` before and `K` after a monoidal transformation `θ`, the
whiskerings `θF` and `Kθ` satisfy (MBTA1), (MBTA2) and (MBTA3) as soon as `θ` does: the cube of
`θ` is pasted with the naturality cube of `θ` at the square of `F`, respectively its image
under `K` with the modification law of the cell of `K`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalTransformationData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

section Post

variable {G G' : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData G G')
  (K : MonoidalHomomorphismData U' U'')

/-- The left face of the cube of a post-whiskering. -/
theorem post_faceLeft (A B C : M) :
    SquareComm
      (pasteNat
        (pasteNat (S''.tensorNat (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B))
            (idNat (K.map (θ.app C))))
          (tensorComparisonNat K.χ.hom (S'.tensorHom (θ.app A) (θ.app B)) (θ.app C)))
        (K.mapSquare (θ.faceLeft A B C)))
      ((SymBicatTri.postMTD θ K).faceLeft A B C) (G.compEndLeft K A B C).hom
      (G'.compEndLeft K A B C).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K (θ.tensorMod A B) (idNat (θ.app C)))).whiskerRight _).comp
      (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm (SquareComm.refl _)
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _)))) _

/-- The right face of the cube of a post-whiskering. -/
theorem post_faceRight (A B C : M) :
    SquareComm
      (pasteNat
        (pasteNat (S''.tensorNat (idNat (K.map (θ.app A)))
            (tensorComparisonNat K.χ.hom (θ.app B) (θ.app C)))
          (tensorComparisonNat K.χ.hom (θ.app A) (S'.tensorHom (θ.app B) (θ.app C))))
        (K.mapSquare (θ.faceRight A B C)))
      ((SymBicatTri.postMTD θ K).faceRight A B C) (G.compEndRight K A B C).hom
      (G'.compEndRight K A B C).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K (idNat (θ.app A)) (θ.tensorMod B C))).whiskerRight _).comp
      (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
      (SquareComm.refl _))) _

/-- The post-whiskering of a transformation with (MBTA1) has (MBTA1). -/
theorem postMTD_mbta1 (h : θ.MBTA1) : (SymBicatTri.postMTD θ K).MBTA1 := by
  rw [mbta1_iff_assocCube] at h ⊢
  intro A B C
  have h₁ : SquareComm
      (pasteNat (S''.assocNat (K.map (θ.app A)) (K.map (θ.app B)) (K.map (θ.app C)))
        (pasteNat (S''.tensorNat (idNat (K.map (θ.app A)))
            (tensorComparisonNat K.χ.hom (θ.app B) (θ.app C)))
          (tensorComparisonNat K.χ.hom (θ.app A) (S'.tensorHom (θ.app B) (θ.app C)))))
      (pasteNat
        (pasteNat (S''.tensorNat (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B))
            (idNat (K.map (θ.app C))))
          (tensorComparisonNat K.χ.hom (S'.tensorHom (θ.app A) (θ.app B)) (θ.app C)))
        (K.mapSquare (S'.assocNat (θ.app A) (θ.app B) (θ.app C))))
      (K.ωSquare (G.obj A) (G.obj B) (G.obj C)).hom
      (K.ωSquare (G'.obj A) (G'.obj B) (G'.obj C)).hom :=
    (SquareComm.inv _ _ (K.ω_naturality (θ.app A) (θ.app B) (θ.app C))).comp
      (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (S'.assocNat (θ.app A) (θ.app B) (θ.app C)))
        (K.mapSquare (θ.faceRight A B C)))
      (pasteNat (K.mapSquare (θ.faceLeft A B C))
        (K.mapSquare (θ.naturality (S.assocApp A B C))).symm)
      (K.mapSquare (G.ωSquare A B C)).hom (K.mapSquare (G'.ωSquare A B C)).hom := by
    rw [← Pseudofunctor.mapSquare_symm]
    exact (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor (h A B C)).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact (h₁.pasteNat_cube h₂).congr_cube (θ.post_faceRight K A B C) (θ.post_faceLeft K A B C)
    (G.compωSquare K A B C) (G'.compωSquare K A B C)

/-- The unit cell of a post-whiskering, against the image of that of `θ`. -/
theorem post_unitSquare :
    pasteNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm)
        (K.mapSquare (θ.unitMod ≪≫ (λ_ _).symm).symm) =
      ((SymBicatTri.postMTD θ K).unitMod ≪≫ (λ_ _).symm).symm := by
  ext
  change (pasteNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom
      (K.mapId U'.unit).symm) (K.mapSquare (θ.unitMod ≪≫ (λ_ _).symm).symm)).hom =
    (MonoidalTransformationData.postWhiskerUnitMod θ K ≪≫
      (λ_ (K.ι.hom ≫ K.map G'.ι.hom)).symm).symm.hom
  simp only [pasteNat, Pseudofunctor.mapSquare, MonoidalTransformationData.postWhiskerUnitMod,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, K.map₂_left_unitor, Category.assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc]
  calc _ = 𝟙 _ ⊗≫ K.ι.hom ◁ ((K.mapId _).inv ≫ (K.mapId _).hom) ▷ K.map G'.ι.hom ⊗≫
        K.ι.hom ◁ K.map₂ θ.unitMod.inv ⊗≫
        K.ι.hom ◁ (K.mapComp G.ι.hom (θ.app U.unit)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- The left unit face of the cube of a post-whiskering. -/
theorem post_faceUnitLeft (A : M) :
    SquareComm
      (pasteNat
        (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (θ.app A))))
          (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (θ.app A)))
        (K.mapSquare (pasteNat (SymBicatGeneral.unitSquareL θ A).symm (θ.tensorMod U.unit A))))
      (pasteNat (SymBicatGeneral.unitSquareL (SymBicatTri.postMTD θ K) A).symm
        ((SymBicatTri.postMTD θ K).tensorMod U.unit A))
      (G.unitEndLeft K A).hom (G'.unitEndLeft K A).hom := by
  simp only [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (SquareComm.inv _ _
        (SymBicatComp.aux2_chiMove K (θ.unitMod ≪≫ (λ_ _).symm).symm (idNat (θ.app A))))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
      (S''.tensorNat_squareComm (SquareComm.of_eq (congrArg Iso.hom (θ.post_unitSquare K)))
        ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _)))) _

/-- The post-whiskering of a transformation with (MBTA2) has (MBTA2). -/
theorem postMTD_mbta2 (h : θ.MBTA2) : (SymBicatTri.postMTD θ K).MBTA2 := by
  rw [mbta2_iff_leftUnitCube] at h ⊢
  intro A
  have h₁ : SquareComm
      (pasteNat (U''.lNat (K.map (θ.app A))) (idNat (K.map (θ.app A))))
      (pasteNat
        (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (θ.app A))))
          (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (θ.app A)))
        (K.mapSquare (U'.lNat (θ.app A))))
      (K.γSquare (G.obj A)).hom (K.γSquare (G'.obj A)).hom :=
    (SquareComm.rightUnitor_hom _).comp <|
      SquareComm.comp (K.γ_naturality (θ.app A)) (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (U'.lNat (θ.app A))) (K.mapSquare (idNat (θ.app A))))
      (pasteNat
        (K.mapSquare (pasteNat (SymBicatGeneral.unitSquareL θ A).symm (θ.tensorMod U.unit A)))
        (K.mapSquare (θ.naturality (U.lApp A))).symm)
      (K.mapSquare (G.γSquare A)).hom (K.mapSquare (G'.γSquare A)).hom := by
    rw [← Pseudofunctor.mapSquare_symm]
    exact (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor (h A)).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact (h₁.pasteNat_cube h₂).congr_cube
    (eR := G.idEndIso K A) (eR' := G'.idEndIso K A)
    ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
    (θ.post_faceUnitLeft K A) (G.compγSquare K A) (G'.compγSquare K A)

/-- The right unit face of the cube of a post-whiskering. -/
theorem post_faceUnitRight (A : M) :
    SquareComm
      (pasteNat
        (pasteNat (S''.tensorNat (idNat (K.map (θ.app A))) (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (tensorComparisonNat K.χ.hom (θ.app A) (𝟙 U'.unit)))
        (K.mapSquare (pasteNat (SymBicatGeneral.unitSquareR θ A).symm (θ.tensorMod A U.unit))))
      (pasteNat (SymBicatGeneral.unitSquareR (SymBicatTri.postMTD θ K) A).symm
        ((SymBicatTri.postMTD θ K).tensorMod A U.unit))
      (G.unitEndRight K A).hom (G'.unitEndRight K A).hom := by
  simp only [SymBicatGeneral.unitSquareR, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (SquareComm.inv _ _
        (SymBicatComp.aux2_chiMove K (idNat (θ.app A)) (θ.unitMod ≪≫ (λ_ _).symm).symm))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
      (S''.tensorNat_squareComm
        ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
        (SquareComm.of_eq (congrArg Iso.hom (θ.post_unitSquare K))))) _

/-- The post-whiskering of a transformation with (MBTA3) has (MBTA3). -/
theorem postMTD_mbta3 (h : θ.MBTA3) : (SymBicatTri.postMTD θ K).MBTA3 := by
  rw [mbta3_iff_rightUnitCube] at h ⊢
  intro A
  have h₁ : SquareComm
      (pasteNat (U''.rNat (K.map (θ.app A))) (idNat (K.map (θ.app A))))
      (pasteNat
        (pasteNat (S''.tensorNat (idNat (K.map (θ.app A))) (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (tensorComparisonNat K.χ.hom (θ.app A) (𝟙 U'.unit)))
        (K.mapSquare (U'.rNat (θ.app A))))
      (K.δEndSquare (G.obj A)).hom (K.δEndSquare (G'.obj A)).hom :=
    (SquareComm.rightUnitor_hom _).comp <|
      (SquareComm.inv _ _ (K.δ_naturality (θ.app A))).comp (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (U'.rNat (θ.app A))) (K.mapSquare (idNat (θ.app A))))
      (pasteNat
        (K.mapSquare (pasteNat (SymBicatGeneral.unitSquareR θ A).symm (θ.tensorMod A U.unit)))
        (K.mapSquare (θ.naturality (U.rApp A))).symm)
      (K.mapSquare (G.δEndSquare A)).hom (K.mapSquare (G'.δEndSquare A)).hom := by
    rw [← Pseudofunctor.mapSquare_symm]
    exact (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor (h A)).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact (h₁.pasteNat_cube h₂).congr_cube
    (eR := G.idEndIso K A) (eR' := G'.idEndIso K A)
    ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
    (θ.post_faceUnitRight K A) (G.compδEndSquare K A) (G'.compδEndSquare K A)

end Post

section Pre

variable (F : MonoidalHomomorphismData U U') {G G' : MonoidalHomomorphismData U' U''}
  (θ : MonoidalTransformationData G G')

/-- The inverse naturality squares of `θ` at 1-cells `x`, `y` tensored, through `Π`. -/
theorem tensorMod_move {a a' b b' : M'} (x : a ⟶ a') (y : b ⟶ b') :
    SquareComm (pasteNat (θ.tensorMod a b) (θ.naturality (S'.tensorHom x y)).symm)
      (pasteNat (S''.tensorNat (θ.naturality x).symm (θ.naturality y).symm) (θ.tensorMod a' b'))
      (tensorComparisonNat G.χ.hom x y).inv (tensorComparisonNat G'.χ.hom x y).inv := by
  rw [← S''.tensorNat_symm]
  exact SquareComm.transpose _ _ _ _ _ _ (θ.tensorMod_naturality x y)

/-- The left face of the cube of a pre-whiskering. -/
theorem pre_faceLeft (A B C : M) :
    SquareComm
      (pasteNat (θ.faceLeft (F.obj A) (F.obj B) (F.obj C))
        (θ.naturality (F.χLeft A B C)).symm)
      ((SymBicatTri.preMTD F θ).faceLeft A B C) (F.compEndLeft G A B C).hom
      (F.compEndLeft G' A B C).hom :=
  (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((θ.tensorMod_move _ _).whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm (SquareComm.refl _)
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _)))) _

/-- The right face of the cube of a pre-whiskering. -/
theorem pre_faceRight (A B C : M) :
    SquareComm
      (pasteNat (θ.faceRight (F.obj A) (F.obj B) (F.obj C))
        (θ.naturality (F.χRight A B C)).symm)
      ((SymBicatTri.preMTD F θ).faceRight A B C) (F.compEndRight G A B C).hom
      (F.compEndRight G' A B C).hom :=
  (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((θ.tensorMod_move _ _).whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (SquareComm.refl _))) _

/-- The pre-whiskering of a transformation with (MBTA1) has (MBTA1). -/
theorem preMTD_mbta1 (h : θ.MBTA1) : (SymBicatTri.preMTD F θ).MBTA1 := by
  rw [mbta1_iff_assocCube] at h ⊢
  intro A B C
  exact ((h (F.obj A) (F.obj B) (F.obj C)).pasteNat_cube
    (θ.toStrongTrans.naturality_cube (F.ωSquare A B C))).congr_cube
      (θ.pre_faceRight F A B C) (θ.pre_faceLeft F A B C)
      (F.compωSquare G A B C) (F.compωSquare G' A B C)

/-- The unit cell of a pre-whiskering, against that of `θ`. -/
theorem pre_unitSquare :
    pasteNat (θ.unitMod ≪≫ (λ_ _).symm).symm (θ.naturality F.ι.hom).symm =
      ((SymBicatTri.preMTD F θ).unitMod ≪≫ (λ_ _).symm).symm := by
  ext
  change (pasteNat (θ.unitMod ≪≫ (λ_ _).symm).symm (θ.naturality F.ι.hom).symm).hom =
    (MonoidalTransformationData.preWhiskerUnitMod F θ ≪≫
      (λ_ (G'.ι.hom ≫ G'.map F.ι.hom)).symm).symm.hom
  simp only [pasteNat,
    MonoidalTransformationData.preWhiskerUnitMod, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]
  bicategory

/-- The left unit face of the cube of a pre-whiskering. -/
theorem pre_faceUnitLeft (A : M) :
    SquareComm
      (pasteNat
        (pasteNat (SymBicatGeneral.unitSquareL θ (F.obj A)).symm
          (θ.tensorMod U'.unit (F.obj A)))
        (θ.naturality (F.tensorEnd F.ι.hom (𝟙 (F.obj A)))).symm)
      (pasteNat (SymBicatGeneral.unitSquareL (SymBicatTri.preMTD F θ) A).symm
        ((SymBicatTri.preMTD F θ).tensorMod U.unit A))
      (F.unitEndLeft G A).hom (F.unitEndLeft G' A).hom := by
  simp only [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (θ.tensorMod_move F.ι.hom (𝟙 (F.obj A)))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
      (S''.tensorNat_squareComm (SquareComm.of_eq (congrArg Iso.hom (θ.pre_unitSquare F)))
        ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _)))) _

/-- The pre-whiskering of a transformation with (MBTA2) has (MBTA2). -/
theorem preMTD_mbta2 (h : θ.MBTA2) : (SymBicatTri.preMTD F θ).MBTA2 := by
  rw [mbta2_iff_leftUnitCube] at h ⊢
  intro A
  exact ((h (F.obj A)).pasteNat_cube
    (θ.toStrongTrans.naturality_cube (F.γSquare A))).congr_cube
      (eR := F.idEndIso G A) (eR' := F.idEndIso G' A)
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (θ.pre_faceUnitLeft F A) (F.compγSquare G A) (F.compγSquare G' A)

/-- The right unit face of the cube of a pre-whiskering. -/
theorem pre_faceUnitRight (A : M) :
    SquareComm
      (pasteNat
        (pasteNat (SymBicatGeneral.unitSquareR θ (F.obj A)).symm
          (θ.tensorMod (F.obj A) U'.unit))
        (θ.naturality (F.tensorEnd (𝟙 (F.obj A)) F.ι.hom)).symm)
      (pasteNat (SymBicatGeneral.unitSquareR (SymBicatTri.preMTD F θ) A).symm
        ((SymBicatTri.preMTD F θ).tensorMod A U.unit))
      (F.unitEndRight G A).hom (F.unitEndRight G' A).hom := by
  simp only [SymBicatGeneral.unitSquareR, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (θ.tensorMod_move (𝟙 (F.obj A)) F.ι.hom)).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
      (S''.tensorNat_squareComm ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
        (SquareComm.of_eq (congrArg Iso.hom (θ.pre_unitSquare F))))) _

/-- The pre-whiskering of a transformation with (MBTA3) has (MBTA3). -/
theorem preMTD_mbta3 (h : θ.MBTA3) : (SymBicatTri.preMTD F θ).MBTA3 := by
  rw [mbta3_iff_rightUnitCube] at h ⊢
  intro A
  exact ((h (F.obj A)).pasteNat_cube
    (θ.toStrongTrans.naturality_cube (F.δEndSquare A))).congr_cube
      (eR := F.idEndIso G A) (eR' := F.idEndIso G' A)
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (θ.pre_faceUnitRight F A) (F.compδEndSquare G A) (F.compδEndSquare G' A)

end Pre

end CategoryTheory.Bicategory.MonoidalTransformationData
