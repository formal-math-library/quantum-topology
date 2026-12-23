/-
A transformation of symmetric monoidal homomorphisms compares the images of a balanced
pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.PseudomonoidImageSquares
import Canon.Lemmas.Bicategory.WhiskeredTransformation

/-!
# The images of a balanced pseudomonoid along a transformation

For a monoidal transformation `θ : H₁ → H₂` and a pseudomonoid on `A`, the cells `Π`, `M` pasted
with the naturality squares of `θ` at the multiplication and at the unit are squares of `θ A`
between the two images.  The axioms (MBTA1)–(MBTA3) pasted with the naturality cubes of `θ` at
the associator and at the unitors say that these squares commute with the associators and the
unitors of the images; (BTA1) says this for the braidings.

* `MonoidalTransformationData.mapAssoc_squareComm`, `mapLeftUnit_squareComm`,
  `mapRightUnit_squareComm`: the comparisons of the three cells.
* `BordismPresentation.Classification.exists_cellsCompare_transformation`: a symmetric monoidal
  transformation compares the images of a balanced pseudomonoid.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SquareComm

/-- A compatibility of a braiding cell with two pairs of squares, over plain cells. -/
theorem core_of_bta1 {C : Type u₂} [Bicategory.{w₂, v₂} C] {a b c a' b' c' : C} {u : a ⟶ a'}
    {v : b ⟶ b'} {v₂ : c ⟶ c'} {x : a ⟶ c} {x' : a' ⟶ c'} {h : c ⟶ b} {h' : c' ⟶ b'}
    {d : C} {d' : C} {p : a ⟶ d} {p' : a' ⟶ d'} {q : d ⟶ b} {q' : d' ⟶ b'} {k : d ⟶ d'}
    (B : u ≫ p' ≅ p ≫ k) (P : k ≫ q' ≅ q ≫ v) (P' : u ≫ x' ≅ x ≫ v₂) (N : h ≫ v ≅ v₂ ≫ h')
    (U : p ≫ q ≅ x ≫ h) (U' : p' ≫ q' ≅ x' ≫ h')
    (e : u ◁ U'.hom ≫ (α_ _ _ _).inv ≫ P'.hom ▷ h' ≫ (α_ _ _ _).hom ≫ x ◁ N.inv =
      (α_ _ _ _).inv ≫ B.hom ▷ q' ≫ (α_ _ _ _).hom ≫ p ◁ P.hom ≫ (α_ _ _ _).inv ≫
        U.hom ▷ v ≫ (α_ _ _ _).hom) :
    SquareComm (pasteNat B P) (pasteNat P' N.symm) U.hom U'.hom := by
  unfold SquareComm
  rw [← cancel_mono (α_ _ _ _).hom]
  simpa [pasteNat] using e

end CategoryTheory.Bicategory.SquareComm

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C} (η : StrongTrans F G)

/-- The naturality squares at the images of an invertible 2-cell of an identity commute with
the twists. -/
theorem squareComm_mapTwist {a : B} (t : 𝟙 a ≅ 𝟙 a) :
    SquareComm (idNat (η.app a)) (idNat (η.app a)) (F.mapTwist t).hom (G.mapTwist t).hom :=
  (SquareComm.inv _ _ (η.naturality_symm_mapId a)).comp <|
    (η.naturality_symm_map₂ t.hom).comp (η.naturality_symm_mapId a)

/-- Squares that form a cube with the image of an identity as common right leg commute with the
2-cells between their ends. -/
theorem squareComm_of_imageLeg {Q Q' : C} {a : B} {u : Q ⟶ Q'} {x y : Q ⟶ F.obj a}
    {x' y' : Q' ⟶ G.obj a} {X : u ≫ x' ≅ x ≫ η.app a} {Y : u ≫ y' ≅ y ≫ η.app a} (e : y ≅ x)
    (e' : y' ≅ x')
    (h : SquareComm X (pasteNat Y (η.naturality (𝟙 a)).symm)
      ((e.symm ≪≫ (ρ_ y).symm) ≪≫ whiskerLeftIso y (F.mapId a).symm).hom
      ((e'.symm ≪≫ (ρ_ y').symm) ≪≫ whiskerLeftIso y' (G.mapId a).symm).hom) :
    SquareComm Y X e.hom e'.hom := by
  have := h.comp (((η.naturality_symm_mapId a).whiskerLeft Y).comp (SquareComm.rightUnitor_hom Y))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id] at this
  exact SquareComm.inv e.symm e'.symm this

/-- The same for a cube whose first face ends with an identity. -/
theorem squareComm_of_imageLeg_whiskerRight {Q Q' : C} {a : B} {u : Q ⟶ Q'}
    {x y : Q ⟶ F.obj a} {x' y' : Q' ⟶ G.obj a} {X : u ≫ x' ≅ x ≫ η.app a}
    {Y : u ≫ y' ≅ y ≫ η.app a} (e : y ≅ x) (e' : y' ≅ x')
    (h : SquareComm (pasteNat X (idNat (η.app a))) (pasteNat Y (η.naturality (𝟙 a)).symm)
      (whiskerRightIso e.symm (𝟙 _) ≪≫ whiskerLeftIso y (F.mapId a).symm).hom
      (whiskerRightIso e'.symm (𝟙 _) ≪≫ whiskerLeftIso y' (G.mapId a).symm).hom) :
    SquareComm Y X e.hom e'.hom := by
  have := (SquareComm.inv _ _ (SquareComm.rightUnitor_hom X)).comp <|
    h.comp (((η.naturality_symm_mapId a).whiskerLeft Y).comp (SquareComm.rightUnitor_hom Y))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc] at this
  exact SquareComm.inv e.symm e'.symm this

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalTransformationData

open PseudomonoidSquares

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  {H₁ H₂ : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit}
  (θ : MonoidalTransformationData H₁ H₂) (P : Pseudomonoid C)

/-- The square of `θ` between the multiplications of the two images. -/
abbrev mulFace :
    C'.tensorHom (θ.app P.carrier) (θ.app P.carrier) ≫ PseudomonoidImage.mul H₂ P ≅
      PseudomonoidImage.mul H₁ P ≫ θ.app P.carrier :=
  pasteNat (θ.tensorMod P.carrier P.carrier) (θ.naturality P.mul).symm

/-- The square of `θ` between the units of the two images. -/
abbrev oneFace :
    𝟙 C'.tensorUnit.unit ≫ PseudomonoidImage.one H₂ P ≅
      PseudomonoidImage.one H₁ P ≫ θ.app P.carrier :=
  pasteNat (θ.unitMod ≪≫ (λ_ _).symm).symm (θ.naturality P.one).symm

/-- The faces of `θ` at the ends `(m ⊗ 1) ≫ m` of the images. -/
theorem image_faceLeft :
    SquareComm
      (pasteNat (θ.faceLeft P.carrier P.carrier P.carrier)
        (θ.naturality (C.tensorHom P.mul (𝟙 P.carrier) ≫ P.mul)).symm)
      (pasteNat (C'.tensorNat (θ.mulFace P) (idNat (θ.app P.carrier))) (θ.mulFace P))
      (PseudomonoidImage.leftEnd H₁ P).hom (PseudomonoidImage.leftEnd H₂ P).hom :=
  (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((θ.tensorMod_move _ _).whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm (SquareComm.refl _)
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _)))) _

/-- The faces of `θ` at the ends `(1 ⊗ m) ≫ m` of the images. -/
theorem image_faceRight :
    SquareComm
      (pasteNat (θ.faceRight P.carrier P.carrier P.carrier)
        (θ.naturality (C.tensorHom (𝟙 P.carrier) P.mul ≫ P.mul)).symm)
      (pasteNat (C'.tensorNat (idNat (θ.app P.carrier)) (θ.mulFace P)) (θ.mulFace P))
      (PseudomonoidImage.rightEnd H₁ P).hom (PseudomonoidImage.rightEnd H₂ P).hom :=
  (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((θ.tensorMod_move _ _).whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (SquareComm.refl _))) _

/-- The squares of `θ` commute with the associators of the images. -/
theorem mapAssoc_squareComm (h : θ.MBTA1) :
    SquareComm
      (pasteNat (C'.tensorNat (θ.mulFace P) (idNat (θ.app P.carrier))) (θ.mulFace P))
      (pasteNat (C'.assocNat (θ.app P.carrier) (θ.app P.carrier) (θ.app P.carrier))
        (pasteNat (C'.tensorNat (idNat (θ.app P.carrier)) (θ.mulFace P)) (θ.mulFace P)))
      (TensorComparison.mapAssoc H₁.χ.hom P H₁.ω).hom
      (TensorComparison.mapAssoc H₂.χ.hom P H₂.ω).hom :=
  θ.squareComm_of_imageLeg _ _ <|
    (((θ.mbta1_iff_assocCube.1 h) P.carrier P.carrier P.carrier).pasteNat_cube
      (θ.toStrongTrans.naturality_cube (assocSquare P.mul P.assoc))).congr_cube
      (θ.image_faceRight P) (θ.image_faceLeft P) (PseudomonoidImage.assocSquare_image H₁ P)
      (PseudomonoidImage.assocSquare_image H₂ P)

/-- The faces of `θ` at the ends `(u ⊗ 1) ≫ m` of the images. -/
theorem image_faceUnitLeft :
    SquareComm
      (pasteNat
        (pasteNat (SymBicatGeneral.unitSquareL θ P.carrier).symm
          (θ.tensorMod C.tensorUnit.unit P.carrier))
        (θ.naturality (mulEnd P.mul P.one (𝟙 P.carrier))).symm)
      (pasteNat (C'.tensorNat (θ.oneFace P) (idNat (θ.app P.carrier))) (θ.mulFace P))
      (PseudomonoidImage.imageEnd (K := H₁) (X₁ := H₁.ι.hom) (Y₁ := P.one) (Iso.refl _)
        (PseudomonoidImage.idEnd H₁ P)).hom
      (PseudomonoidImage.imageEnd (K := H₂) (X₁ := H₂.ι.hom) (Y₁ := P.one) (Iso.refl _)
        (PseudomonoidImage.idEnd H₂ P)).hom := by
  simp only [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (θ.tensorMod_move P.one (𝟙 P.carrier))).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
      (C'.tensorNat_squareComm (SquareComm.refl _)
        ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _)))) _

/-- The squares of `θ` commute with the left unitors of the images. -/
theorem mapLeftUnit_squareComm (h : θ.MBTA2) :
    SquareComm
      (pasteNat (C'.tensorNat (θ.oneFace P) (idNat (θ.app P.carrier))) (θ.mulFace P))
      (C'.tensorUnit.lNat (θ.app P.carrier))
      (TensorComparison.mapLeftUnit H₁.χ.hom P H₁.γ).hom
      (TensorComparison.mapLeftUnit H₂.χ.hom P H₂.γ).hom :=
  θ.squareComm_of_imageLeg_whiskerRight _ _ <|
    (((θ.mbta2_iff_leftUnitCube.1 h) P.carrier).pasteNat_cube
      (θ.toStrongTrans.naturality_cube (leftUnitSquare P.mul P.leftUnit))).congr_cube
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (θ.image_faceUnitLeft P) (PseudomonoidImage.leftUnitSquare_image H₁ P)
      (PseudomonoidImage.leftUnitSquare_image H₂ P)

/-- The faces of `θ` at the ends `(1 ⊗ u) ≫ m` of the images. -/
theorem image_faceUnitRight :
    SquareComm
      (pasteNat
        (pasteNat (SymBicatGeneral.unitSquareR θ P.carrier).symm
          (θ.tensorMod P.carrier C.tensorUnit.unit))
        (θ.naturality (mulEnd P.mul (𝟙 P.carrier) P.one)).symm)
      (pasteNat (C'.tensorNat (idNat (θ.app P.carrier)) (θ.oneFace P)) (θ.mulFace P))
      (PseudomonoidImage.imageEnd (K := H₁) (X₂ := H₁.ι.hom) (Y₂ := P.one)
        (PseudomonoidImage.idEnd H₁ P) (Iso.refl _)).hom
      (PseudomonoidImage.imageEnd (K := H₂) (X₂ := H₂.ι.hom) (Y₂ := P.one)
        (PseudomonoidImage.idEnd H₂ P) (Iso.refl _)).hom := by
  simp only [SymBicatGeneral.unitSquareR, TensorAssociator.tensorNat_symm]
  exact (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
      (SquareComm.whiskerLeft _ (θ.tensorMod_move (𝟙 P.carrier) P.one)).comp
        (SquareComm.associator_inv _ _ _)) _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
      (C'.tensorNat_squareComm ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
        (SquareComm.refl _))) _

/-- The squares of `θ` commute with the right unitors of the images. -/
theorem mapRightUnit_squareComm (h : θ.MBTA3) :
    SquareComm
      (pasteNat (C'.tensorNat (idNat (θ.app P.carrier)) (θ.oneFace P)) (θ.mulFace P))
      (C'.tensorUnit.rNat (θ.app P.carrier))
      (TensorComparison.mapRightUnit H₁.χ.hom P H₁.δ).hom
      (TensorComparison.mapRightUnit H₂.χ.hom P H₂.δ).hom :=
  θ.squareComm_of_imageLeg_whiskerRight _ _ <|
    (((θ.mbta3_iff_rightUnitCube.1 h) P.carrier).pasteNat_cube
      (θ.toStrongTrans.naturality_cube (rightUnitSquare P.mul P.rightUnit))).congr_cube
      ((SquareComm.leftUnitor_hom _).comp (θ.naturality_symm_mapId _))
      (θ.image_faceUnitRight P) (PseudomonoidImage.rightUnitSquare_image H₁ P)
      (PseudomonoidImage.rightUnitSquare_image H₂ P)

end CategoryTheory.Bicategory.MonoidalTransformationData

namespace CategoryTheory.Bicategory.SymmetricMonoidalTransformation

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {H₁ H₂ : SymmetricMonoidalHomomorphism M M'} (θ : SymmetricMonoidalTransformation H₁ H₂)

/-- (BTA1) says that `Π` and the naturality at the braiding commute with the braiding cells. -/
theorem u_squareComm (A B : M.carrier) :
    SquareComm
      (pasteNat (M'.symmetric.braiding.bNat (θ.app A) (θ.app B)) (θ.tensorMod B A))
      (pasteNat (θ.tensorMod A B) (θ.naturality (M.symmetric.braiding.bApp A B)).symm)
      (H₁.u A B).hom (H₂.u A B).hom :=
  SquareComm.core_of_bta1 _ _ _ _ _ _ (θ.bta1 A B)

/-- The squares of `θ` commute with the braidings of the images. -/
theorem mapBraid_squareComm (Q : Pseudomonoid M.monoidal)
    (β : Q.mul ≅ M.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul) :
    SquareComm (θ.toMonoidalTransformationData.mulFace Q)
      (pasteNat (M'.symmetric.braiding.bNat (θ.app Q.carrier) (θ.app Q.carrier))
        (θ.toMonoidalTransformationData.mulFace Q))
      (H₁.mapBraid β).hom (H₂.mapBraid β).hom :=
  (SquareComm.whiskerLeft _ ((θ.toStrongTrans.naturality_symm_map₂ β.hom).comp
    (θ.toStrongTrans.naturality_symm_mapComp _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  ((SquareComm.inv _ _ (θ.u_squareComm Q.carrier Q.carrier)).whiskerRight _).comp
    (SquareComm.associator_hom _ _ _)

end CategoryTheory.Bicategory.SymmetricMonoidalTransformation

namespace BordismPresentation.Classification

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A symmetric monoidal transformation compares the images of a balanced pseudomonoid along
its component at the carrier. -/
theorem exists_cellsCompare_transformation {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
    (θ : SymmetricMonoidalTransformation H₁ H₂) (Q : Pseudomonoid M.monoidal)
    (β : Q.mul ≅ M.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul)
    (t : 𝟙 Q.carrier ≅ 𝟙 Q.carrier) :
    ∃ sm se, CellsCompare M' (θ.app Q.carrier) sm se (H₁.mapAssoc Q) (H₁.mapLeftUnit Q)
      (H₁.mapRightUnit Q) (H₁.mapBraid β) (H₁.mapTwist t) (H₂.mapAssoc Q) (H₂.mapLeftUnit Q)
      (H₂.mapRightUnit Q) (H₂.mapBraid β) (H₂.mapTwist t) :=
  ⟨θ.toMonoidalTransformationData.mulFace Q, θ.toMonoidalTransformationData.oneFace Q,
    ⟨θ.toMonoidalTransformationData.mapAssoc_squareComm Q θ.mbta1,
      θ.toMonoidalTransformationData.mapLeftUnit_squareComm Q θ.mbta2,
      θ.toMonoidalTransformationData.mapRightUnit_squareComm Q θ.mbta3,
      θ.mapBraid_squareComm Q β, θ.toStrongTrans.squareComm_mapTwist t⟩⟩

end BordismPresentation.Classification
