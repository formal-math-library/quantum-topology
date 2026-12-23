import Canon.Lemmas.Bicategory.UnitsAlong
import Canon.Lemmas.Bicategory.WhiskeredTransformation

/-!
# Images of corresponding endomorphisms of the units

Squares that correspond along a monoidal transformation have images under a monoidal homomorphism
that correspond along the image of the transformation.

## Main results

* `MonoidalTransformationData.UnitsAlong.postMTD`: the images correspond.
* `MonoidalTransformationData.IsMonoidalTransformation.postMTD` and `preMTD`: whiskered monoidal
  transformations are monoidal.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalTransformationData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {H H' : MonoidalHomomorphismData U U'}

/-- The images of corresponding squares correspond along the image of the transformation. -/
theorem UnitsAlong.postMTD {z : U.unit ⟶ U.unit} {z' : U'.unit ⟶ U'.unit}
    {z'' : U''.unit ⟶ U''.unit} {θ : MonoidalTransformationData H H'}
    {s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z} {t : z' ≫ H'.ι.hom ≅ H'.ι.hom ≫ H'.map z}
    (h : θ.UnitsAlong s t) (K : MonoidalHomomorphismData U' U'')
    (r : z'' ≫ K.ι.hom ≅ K.ι.hom ≫ K.map z') :
    (SymBicatTri.postMTD θ K).UnitsAlong (pasteNat r (K.mapSquare s))
      (pasteNat r (K.mapSquare t)) :=
  (SquareComm.associator_hom _ _ _).comp <|
    ((SquareComm.inv _ _ (SquareComm.mapComp_hom K.toPseudofunctor s (θ.naturality z))).comp
      (SquareComm.map K.toPseudofunctor h)).whiskerLeft r

/-- The image of a monoidal transformation is monoidal. -/
theorem IsMonoidalTransformation.postMTD {θ : MonoidalTransformationData H H'}
    (h : θ.IsMonoidalTransformation) (K : MonoidalHomomorphismData U' U'') :
    (SymBicatTri.postMTD θ K).IsMonoidalTransformation :=
  ⟨postMTD_mbta1 _ _ h.1, postMTD_mbta2 _ _ h.2, postMTD_mbta3 _ _ h.3⟩

/-- The restriction of a monoidal transformation is monoidal. -/
theorem IsMonoidalTransformation.preMTD {K K' : MonoidalHomomorphismData U' U''}
    {θ : MonoidalTransformationData K K'} (h : θ.IsMonoidalTransformation)
    (H : MonoidalHomomorphismData U U') : (SymBicatTri.preMTD H θ).IsMonoidalTransformation :=
  ⟨preMTD_mbta1 _ _ h.1, preMTD_mbta2 _ _ h.2, preMTD_mbta3 _ _ h.3⟩

end CategoryTheory.Bicategory.MonoidalTransformationData
