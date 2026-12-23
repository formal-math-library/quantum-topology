/-
A homomorphism takes compared pseudomonoids to compared images.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.PseudomonoidImageSquares
import Canon.Lemmas.Bicategory.WhiskeredTransformation

/-!
# The images of compared pseudomonoids

For a homomorphism `K`, squares of a 1-cell `g` at two multiplications and at two units have
images, pasted with the naturality of `χ` and with the identity square at `ι`, which are squares
of `K g` at the multiplications and the units of the two images.  If the given squares commute
with the cells of two balanced pseudomonoids, the images commute with the cells of the images:
the cubes of the given squares, mapped by `K`, are pasted with the naturality of the constraint
cells.

* `MonoidalHomomorphismData.imageAssoc_squareComm`, `imageLeftUnit_squareComm`,
  `imageRightUnit_squareComm`: the comparisons of the three cells.
* `BordismPresentation.Classification.exists_cellsCompare_image`: the comparison of the images
  of compared balanced pseudomonoids.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

open PseudomonoidSquares

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (P P' : Pseudomonoid C)
  {g : P.carrier ⟶ P'.carrier} (sm : C.tensorHom g g ≫ P'.mul ≅ P.mul ≫ g)
  (se : 𝟙 C.tensorUnit.unit ≫ P'.one ≅ P.one ≫ g)

/-- The image of a square at two multiplications. -/
abbrev mulImage :
    C'.tensorHom (K.map g) (K.map g) ≫ PseudomonoidImage.mul K P' ≅
      PseudomonoidImage.mul K P ≫ K.map g :=
  pasteNat (tensorComparisonNat K.χ.hom g g) (K.mapSquare sm)

/-- The identity square at `ι`. -/
abbrev iotaSquare : 𝟙 C'.tensorUnit.unit ≫ K.ι.hom ≅ K.ι.hom ≫ K.map (𝟙 C.tensorUnit.unit) :=
  λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId C.tensorUnit.unit).symm

/-- The image of a square at two units. -/
abbrev oneImage :
    𝟙 C'.tensorUnit.unit ≫ PseudomonoidImage.one K P' ≅
      PseudomonoidImage.one K P ≫ K.map g :=
  pasteNat K.iotaSquare (K.mapSquare se)

/-- The images of squares at the ends `(m ⊗ 1) ≫ m`. -/
theorem image_compareLeft :
    SquareComm
      (pasteNat
        (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom g g) (idNat (K.map g)))
          (tensorComparisonNat K.χ.hom (C.tensorHom g g) g))
        (K.mapSquare (pasteNat (C.tensorNat sm (idNat g)) sm)))
      (pasteNat (C'.tensorNat (K.mulImage P P' sm) (idNat (K.map g))) (K.mulImage P P' sm))
      (PseudomonoidImage.leftEnd K P).hom (PseudomonoidImage.leftEnd K P').hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K sm (idNat g))).whiskerRight _).comp
      (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm (SquareComm.refl _)
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _)))) _

/-- The images of squares at the ends `(1 ⊗ m) ≫ m`. -/
theorem image_compareRight :
    SquareComm
      (pasteNat
        (pasteNat (C'.tensorNat (idNat (K.map g)) (tensorComparisonNat K.χ.hom g g))
          (tensorComparisonNat K.χ.hom g (C.tensorHom g g)))
        (K.mapSquare (pasteNat (C.tensorNat (idNat g) sm) sm)))
      (pasteNat (C'.tensorNat (idNat (K.map g)) (K.mulImage P P' sm)) (K.mulImage P P' sm))
      (PseudomonoidImage.rightEnd K P).hom (PseudomonoidImage.rightEnd K P').hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    ((SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K (idNat g) sm)).whiskerRight _).comp
      (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
      (SquareComm.refl _))) _

/-- The images of squares at the ends `(e ⊗ 1) ≫ m`. -/
theorem image_compareUnitLeft :
    SquareComm
      (pasteNat
        (pasteNat (C'.tensorNat K.iotaSquare (idNat (K.map g)))
          (tensorComparisonNat K.χ.hom (𝟙 C.tensorUnit.unit) g))
        (K.mapSquare (pasteNat (C.tensorNat se (idNat g)) sm)))
      (pasteNat (C'.tensorNat (K.oneImage P P' se) (idNat (K.map g))) (K.mulImage P P' sm))
      (PseudomonoidImage.imageEnd (K := K) (X₁ := K.ι.hom) (Y₁ := P.one) (Iso.refl _)
        (PseudomonoidImage.idEnd K P)).hom
      (PseudomonoidImage.imageEnd (K := K) (X₁ := K.ι.hom) (Y₁ := P'.one) (Iso.refl _)
        (PseudomonoidImage.idEnd K P')).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K se (idNat g)))).comp
      (SquareComm.associator_inv _ _ _)) _).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm (SquareComm.refl _)
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _)))) _

/-- The images of squares at the ends `(1 ⊗ e) ≫ m`. -/
theorem image_compareUnitRight :
    SquareComm
      (pasteNat
        (pasteNat (C'.tensorNat (idNat (K.map g)) K.iotaSquare)
          (tensorComparisonNat K.χ.hom g (𝟙 C.tensorUnit.unit)))
        (K.mapSquare (pasteNat (C.tensorNat (idNat g) se) sm)))
      (pasteNat (C'.tensorNat (idNat (K.map g)) (K.oneImage P P' se)) (K.mulImage P P' sm))
      (PseudomonoidImage.imageEnd (K := K) (X₂ := K.ι.hom) (Y₂ := P.one)
        (PseudomonoidImage.idEnd K P) (Iso.refl _)).hom
      (PseudomonoidImage.imageEnd (K := K) (X₂ := K.ι.hom) (Y₂ := P'.one)
        (PseudomonoidImage.idEnd K P') (Iso.refl _)).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  (SquareComm.whiskerRight ((SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.inv _ _
      (SymBicatComp.aux2_chiMove K (idNat g) se))).comp
      (SquareComm.associator_inv _ _ _)) _).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  SquareComm.whiskerRight ((C'.tensorator_squareComm _ _ _ _).comp
    (C'.tensorNat_squareComm
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
      (SquareComm.refl _))) _

/-- A square with the image of an identity as right leg commutes as soon as the squares pasted
with the image of the identity square of a 1-cell do. -/
theorem squareComm_of_imageSquare {Q Q' : M'} {a a' : M} {g : a ⟶ a'} {u : Q ⟶ Q'}
    {x y : Q ⟶ K.obj a} {x' y' : Q' ⟶ K.obj a'} {X : u ≫ x' ≅ x ≫ K.map g}
    {Y : u ≫ y' ≅ y ≫ K.map g} (e : y ≅ x) (e' : y' ≅ x')
    (h : SquareComm X (pasteNat Y (K.mapSquare (idNat g)))
      ((e.symm ≪≫ (ρ_ y).symm) ≪≫ whiskerLeftIso y (K.mapId a).symm).hom
      ((e'.symm ≪≫ (ρ_ y').symm) ≪≫ whiskerLeftIso y' (K.mapId a').symm).hom) :
    SquareComm Y X e.hom e'.hom := by
  have := h.comp (((SquareComm.mapId_hom K.toPseudofunctor g).whiskerLeft Y).comp
    (SquareComm.rightUnitor_hom Y))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id] at this
  exact SquareComm.inv e.symm e'.symm this

/-- The same for a cube whose first face ends with an identity. -/
theorem squareComm_of_imageSquare_whiskerRight {Q Q' : M'} {a a' : M} {g : a ⟶ a'}
    {u : Q ⟶ Q'} {x y : Q ⟶ K.obj a} {x' y' : Q' ⟶ K.obj a'} {X : u ≫ x' ≅ x ≫ K.map g}
    {Y : u ≫ y' ≅ y ≫ K.map g} (e : y ≅ x) (e' : y' ≅ x')
    (h : SquareComm (pasteNat X (idNat (K.map g))) (pasteNat Y (K.mapSquare (idNat g)))
      (whiskerRightIso e.symm (𝟙 _) ≪≫ whiskerLeftIso y (K.mapId a).symm).hom
      (whiskerRightIso e'.symm (𝟙 _) ≪≫ whiskerLeftIso y' (K.mapId a').symm).hom) :
    SquareComm Y X e.hom e'.hom := by
  have := (SquareComm.inv _ _ (SquareComm.rightUnitor_hom X)).comp <|
    h.comp (((SquareComm.mapId_hom K.toPseudofunctor g).whiskerLeft Y).comp
      (SquareComm.rightUnitor_hom Y))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc] at this
  exact SquareComm.inv e.symm e'.symm this

/-- The images of squares which commute with the associators commute with those of the images. -/
theorem imageAssoc_squareComm
    (h : SquareComm (pasteNat (C.tensorNat sm (idNat g)) sm)
      (pasteNat (C.assocNat g g g) (pasteNat (C.tensorNat (idNat g) sm) sm))
      P.assoc.hom P'.assoc.hom) :
    SquareComm
      (pasteNat (C'.tensorNat (K.mulImage P P' sm) (idNat (K.map g))) (K.mulImage P P' sm))
      (pasteNat (C'.assocNat (K.map g) (K.map g) (K.map g))
        (pasteNat (C'.tensorNat (idNat (K.map g)) (K.mulImage P P' sm)) (K.mulImage P P' sm)))
      (TensorComparison.mapAssoc K.χ.hom P K.ω).hom
      (TensorComparison.mapAssoc K.χ.hom P' K.ω).hom := by
  have h₁ : SquareComm
      (pasteNat (C'.assocNat (K.map g) (K.map g) (K.map g))
        (pasteNat (C'.tensorNat (idNat (K.map g)) (tensorComparisonNat K.χ.hom g g))
          (tensorComparisonNat K.χ.hom g (C.tensorHom g g))))
      (pasteNat
        (pasteNat (C'.tensorNat (tensorComparisonNat K.χ.hom g g) (idNat (K.map g)))
          (tensorComparisonNat K.χ.hom (C.tensorHom g g) g))
        (K.mapSquare (C.assocNat g g g)))
      (K.ωSquare P.carrier P.carrier P.carrier).hom
      (K.ωSquare P'.carrier P'.carrier P'.carrier).hom :=
    (SquareComm.inv _ _ (K.ω_naturality g g g)).comp (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (C.assocNat g g g))
        (K.mapSquare (pasteNat (C.tensorNat (idNat g) sm) sm)))
      (pasteNat (K.mapSquare (pasteNat (C.tensorNat sm (idNat g)) sm)) (K.mapSquare (idNat g)))
      (K.mapSquare (assocSquare P.mul P.assoc)).hom
      (K.mapSquare (assocSquare P'.mul P'.assoc)).hom :=
    (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor ((SquareComm.inv _ _ h).comp
        (SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)))).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact K.squareComm_of_imageSquare _ _ <|
    (h₁.pasteNat_cube h₂).congr_cube (K.image_compareRight P P' sm)
      (K.image_compareLeft P P' sm) (PseudomonoidImage.assocSquare_image K P)
      (PseudomonoidImage.assocSquare_image K P')

/-- The images of squares which commute with the left unitors commute with those of the
images. -/
theorem imageLeftUnit_squareComm
    (h : SquareComm (pasteNat (C.tensorNat se (idNat g)) sm) (C.tensorUnit.lNat g)
      P.leftUnit.hom P'.leftUnit.hom) :
    SquareComm
      (pasteNat (C'.tensorNat (K.oneImage P P' se) (idNat (K.map g))) (K.mulImage P P' sm))
      (C'.tensorUnit.lNat (K.map g))
      (TensorComparison.mapLeftUnit K.χ.hom P K.γ).hom
      (TensorComparison.mapLeftUnit K.χ.hom P' K.γ).hom := by
  have h₁ : SquareComm
      (pasteNat (C'.tensorUnit.lNat (K.map g)) (idNat (K.map g)))
      (pasteNat
        (pasteNat (C'.tensorNat K.iotaSquare (idNat (K.map g)))
          (tensorComparisonNat K.χ.hom (𝟙 C.tensorUnit.unit) g))
        (K.mapSquare (C.tensorUnit.lNat g)))
      (K.γSquare P.carrier).hom (K.γSquare P'.carrier).hom :=
    (SquareComm.rightUnitor_hom _).comp <|
      SquareComm.comp (K.γ_naturality g) (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (C.tensorUnit.lNat g)) (K.mapSquare (idNat g)))
      (pasteNat (K.mapSquare (pasteNat (C.tensorNat se (idNat g)) sm)) (K.mapSquare (idNat g)))
      (K.mapSquare (leftUnitSquare P.mul P.leftUnit)).hom
      (K.mapSquare (leftUnitSquare P'.mul P'.leftUnit)).hom :=
    (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor ((SquareComm.inv _ _ h).whiskerRight (idNat g))).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact K.squareComm_of_imageSquare_whiskerRight _ _ <|
    (h₁.pasteNat_cube h₂).congr_cube
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
      (K.image_compareUnitLeft P P' sm se) (PseudomonoidImage.leftUnitSquare_image K P)
      (PseudomonoidImage.leftUnitSquare_image K P')

/-- The images of squares which commute with the right unitors commute with those of the
images. -/
theorem imageRightUnit_squareComm
    (h : SquareComm (pasteNat (C.tensorNat (idNat g) se) sm) (C.tensorUnit.rNat g)
      P.rightUnit.hom P'.rightUnit.hom) :
    SquareComm
      (pasteNat (C'.tensorNat (idNat (K.map g)) (K.oneImage P P' se)) (K.mulImage P P' sm))
      (C'.tensorUnit.rNat (K.map g))
      (TensorComparison.mapRightUnit K.χ.hom P K.δ).hom
      (TensorComparison.mapRightUnit K.χ.hom P' K.δ).hom := by
  have h₁ : SquareComm
      (pasteNat (C'.tensorUnit.rNat (K.map g)) (idNat (K.map g)))
      (pasteNat
        (pasteNat (C'.tensorNat (idNat (K.map g)) K.iotaSquare)
          (tensorComparisonNat K.χ.hom g (𝟙 C.tensorUnit.unit)))
        (K.mapSquare (C.tensorUnit.rNat g)))
      (K.δEndSquare P.carrier).hom (K.δEndSquare P'.carrier).hom :=
    (SquareComm.rightUnitor_hom _).comp <|
      (SquareComm.inv _ _ (K.δ_naturality g)).comp (SquareComm.associator_inv _ _ _)
  have h₂ : SquareComm
      (pasteNat (K.mapSquare (C.tensorUnit.rNat g)) (K.mapSquare (idNat g)))
      (pasteNat (K.mapSquare (pasteNat (C.tensorNat (idNat g) se) sm)) (K.mapSquare (idNat g)))
      (K.mapSquare (rightUnitSquare P.mul P.rightUnit)).hom
      (K.mapSquare (rightUnitSquare P'.mul P'.rightUnit)).hom :=
    (SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
      (SquareComm.map K.toPseudofunctor ((SquareComm.inv _ _ h).whiskerRight (idNat g))).comp
        (SquareComm.mapComp_hom K.toPseudofunctor _ _)
  exact K.squareComm_of_imageSquare_whiskerRight _ _ <|
    (h₁.pasteNat_cube h₂).congr_cube
      ((SquareComm.leftUnitor_hom _).comp (SquareComm.mapId_hom K.toPseudofunctor _))
      (K.image_compareUnitRight P P' sm se) (PseudomonoidImage.rightUnitSquare_image K P)
      (PseudomonoidImage.rightUnitSquare_image K P')

end CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace BordismPresentation.Classification

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  (Z : SymmetricMonoidalHomomorphism M M')

/-- A symmetric monoidal homomorphism takes compared balanced pseudomonoids to compared
images. -/
theorem exists_cellsCompare_image {Q Q' : Pseudomonoid M.monoidal}
    {g : Q.carrier ⟶ Q'.carrier} {sm : M.monoidal.tensorHom g g ≫ Q'.mul ≅ Q.mul ≫ g}
    {se : 𝟙 M.monoidal.tensorUnit.unit ≫ Q'.one ≅ Q.one ≫ g}
    {β : Q.mul ≅ M.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul}
    {β' : Q'.mul ≅ M.symmetric.braiding.bApp Q'.carrier Q'.carrier ≫ Q'.mul}
    {t : 𝟙 Q.carrier ≅ 𝟙 Q.carrier} {t' : 𝟙 Q'.carrier ≅ 𝟙 Q'.carrier}
    (h : CellsCompare M g sm se Q.assoc Q.leftUnit Q.rightUnit β t
      Q'.assoc Q'.leftUnit Q'.rightUnit β' t') :
    ∃ sm' se', CellsCompare M' (Z.map g) sm' se' (Z.mapAssoc Q) (Z.mapLeftUnit Q)
      (Z.mapRightUnit Q) (Z.mapBraid β) (Z.mapTwist t) (Z.mapAssoc Q') (Z.mapLeftUnit Q')
      (Z.mapRightUnit Q') (Z.mapBraid β') (Z.mapTwist t') :=
  let K := Z.toMonoidalHomomorphismData
  ⟨K.mulImage Q Q' sm, K.oneImage Q Q' se,
    ⟨K.imageAssoc_squareComm Q Q' sm h.assoc,
      K.imageLeftUnit_squareComm Q Q' sm se h.leftUnit,
      K.imageRightUnit_squareComm Q Q' sm se h.rightUnit,
      (SquareComm.whiskerLeft _ ((SquareComm.map Z.toPseudofunctor h.braid).comp
        (SquareComm.mapComp_hom Z.toPseudofunctor _ _))).comp <|
      (SquareComm.associator_inv _ _ _).comp <|
      ((SquareComm.inv _ _ (Z.u_naturality g g)).whiskerRight _).comp
        (SquareComm.associator_hom _ _ _),
      (SquareComm.inv _ _ (SquareComm.mapId_hom Z.toPseudofunctor g)).comp <|
        (SquareComm.map Z.toPseudofunctor h.twist).comp
          (SquareComm.mapId_hom Z.toPseudofunctor g)⟩⟩

end BordismPresentation.Classification
