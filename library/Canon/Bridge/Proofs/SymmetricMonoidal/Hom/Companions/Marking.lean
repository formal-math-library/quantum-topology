/-
Markings of the images of structure 1-morphisms.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Structure

/-!
# Markings of the images of structure 1-morphisms

Let `F` be a pseudofunctor from a symmetric monoidal bicategory to a bicategory with companions.
The structure 1-morphisms of the source are those built from the identities, the associators with
their inverses, the unitors and the braidings by composition and tensor product.  A marking of `F`
marks their images.  It is compatible when the comparisons of `F` between them and the images of
the structure cells are canonical.

## Main definitions

* `Canon.IsStructural`: structure 1-morphisms.
* `Canon.Bridge.ImageMarking`, `Canon.Bridge.IsCanonicalImage`: markings of `F` and their
  compatibility.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Canon

open SymmetricMonoidalBicategoryData

variable {S : Type u'} [Bicategory.{w', v'} S] [SymmetricMonoidalBicategoryData S]

/-- A structure 1-morphism: built from identities, associators and their inverses, unitors and
braidings by composition and tensor product. -/
class inductive IsStructural : ∀ {a b : S}, (a ⟶ b) → Prop
  /-- An identity. -/
  | id (a : S) : IsStructural (𝟙 a)
  /-- A composite. -/
  | comp {a b c : S} (f : a ⟶ b) (g : b ⟶ c) (hf : IsStructural f) (hg : IsStructural g) :
      IsStructural (f ≫ g)
  /-- A tensor product. -/
  | tensor {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') (hf : IsStructural f)
      (hg : IsStructural g) : IsStructural (tensorHom f g)
  /-- An associator. -/
  | assoc (a b c : S) : IsStructural (associator a b c).hom
  /-- An inverse associator. -/
  | assocInv (a b c : S) : IsStructural (associator a b c).inv
  /-- A left unitor. -/
  | left (a : S) : IsStructural (leftUnitor a).hom
  /-- A right unitor. -/
  | right (a : S) : IsStructural (rightUnitor a).hom
  /-- A braiding. -/
  | braid (a b : S) : IsStructural (braiding a b)

namespace IsStructural

/-- An identity is structural. -/
instance structuralId (a : S) : IsStructural (𝟙 a) := .id a

/-- A composite of structural 1-morphisms is structural. -/
instance structuralComp {a b c : S} (f : a ⟶ b) (g : b ⟶ c) [hf : IsStructural f]
    [hg : IsStructural g] : IsStructural (f ≫ g) :=
  .comp f g hf hg

/-- A tensor product of structural 1-morphisms is structural. -/
instance structuralTensor {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') [hf : IsStructural f]
    [hg : IsStructural g] : IsStructural (tensorHom f g) :=
  .tensor f g hf hg

/-- An associator is structural. -/
instance structuralAssoc (a b c : S) : IsStructural (associator a b c).hom := .assoc a b c

/-- An inverse associator is structural. -/
instance structuralAssocInv (a b c : S) : IsStructural (associator a b c).inv := .assocInv a b c

/-- A left unitor is structural. -/
instance structuralLeft (a : S) : IsStructural (leftUnitor a).hom := .left a

/-- A right unitor is structural. -/
instance structuralRight (a : S) : IsStructural (rightUnitor a).hom := .right a

/-- A braiding is structural. -/
instance structuralBraid (a b : S) : IsStructural (braiding a b) := .braid a b

end IsStructural

namespace Bridge

variable {B : Type u} [Bicategory.{w, v} B] (K : TensorCompanions.{t, s} B) (F : S ⥤ᵖ B)

/-- Markings of the images of the structure 1-morphisms under `F`. -/
class ImageMarking where
  /-- The marking of the image of a structure 1-morphism. -/
  marked {a b : S} (f : a ⟶ b) [IsStructural f] : K.toCompanions.Marked (F.map f)

/-- The image of a structure 1-morphism is marked. -/
instance markedMap [ImageMarking K F] {a b : S} (f : a ⟶ b) [IsStructural f] :
    K.toCompanions.Marked (F.map f) :=
  ImageMarking.marked f

/-- A marking is compatible when the comparisons of `F` between structure 1-morphisms and the
images of the structure cells are canonical. -/
class IsCanonicalImage [ImageMarking K F] : Prop where
  /-- The comparison at an identity is canonical. -/
  mapId (a : S) : K.toCompanions.IsCanonical (F.mapId a).hom
  /-- The comparison at a composite is canonical. -/
  mapComp {a b c : S} (f : a ⟶ b) (g : b ⟶ c) [IsStructural f] [IsStructural g] :
    K.toCompanions.IsCanonical (F.mapComp f g).hom
  /-- The image of the unit of an associator is canonical. -/
  associatorUnit (a b c : S) : K.toCompanions.IsCanonical (F.map₂ (associator a b c).unit.hom)
  /-- The image of the pentagonator is canonical. -/
  pentagonator (a b c d : S) :
    K.toCompanions.IsCanonical (F.map₂ (pentagonator a b c d).hom)
  /-- The image of the middle unit cell is canonical. -/
  middleUnit (a b : S) : K.toCompanions.IsCanonical (F.map₂ (middleUnit a b).hom)
  /-- The image of the first hexagonator is canonical. -/
  hexagonatorForward (a b c : S) :
    K.toCompanions.IsCanonical (F.map₂ (hexagonatorForward a b c).hom)
  /-- The image of the second hexagonator is canonical. -/
  hexagonatorReverse (a b c : S) :
    K.toCompanions.IsCanonical (F.map₂ (hexagonatorReverse a b c).hom)
  /-- The image of the syllepsis is canonical. -/
  syllepsis (a b : S) : K.toCompanions.IsCanonical (F.map₂ (syllepsis a b).hom)

variable [ImageMarking K F] [IsCanonicalImage K F]

/-- The comparison at an identity is canonical. -/
instance isCanonical_mapIdImage (a : S) : K.toCompanions.IsCanonical (F.mapId a).hom :=
  IsCanonicalImage.mapId a

/-- The comparison at a composite is canonical. -/
instance isCanonical_mapCompImage {a b c : S} (f : a ⟶ b) (g : b ⟶ c) [IsStructural f]
    [IsStructural g] : K.toCompanions.IsCanonical (F.mapComp f g).hom :=
  IsCanonicalImage.mapComp f g

/-- The image of the unit of an associator is canonical. -/
instance isCanonical_map₂_associatorUnit (a b c : S) :
    K.toCompanions.IsCanonical (F.map₂ (associator a b c).unit.hom) :=
  IsCanonicalImage.associatorUnit a b c

/-- The image of the pentagonator is canonical. -/
instance isCanonical_map₂_pentagonator (a b c d : S) :
    K.toCompanions.IsCanonical (F.map₂ (SymmetricMonoidalBicategoryData.pentagonator a b c d).hom) :=
  IsCanonicalImage.pentagonator a b c d

/-- The image of the middle unit cell is canonical. -/
instance isCanonical_map₂_middleUnit (a b : S) :
    K.toCompanions.IsCanonical (F.map₂ (SymmetricMonoidalBicategoryData.middleUnit a b).hom) :=
  IsCanonicalImage.middleUnit a b

/-- The image of the first hexagonator is canonical. -/
instance isCanonical_map₂_hexagonatorForward (a b c : S) :
    K.toCompanions.IsCanonical
      (F.map₂ (SymmetricMonoidalBicategoryData.hexagonatorForward a b c).hom) :=
  IsCanonicalImage.hexagonatorForward a b c

/-- The image of the second hexagonator is canonical. -/
instance isCanonical_map₂_hexagonatorReverse (a b c : S) :
    K.toCompanions.IsCanonical
      (F.map₂ (SymmetricMonoidalBicategoryData.hexagonatorReverse a b c).hom) :=
  IsCanonicalImage.hexagonatorReverse a b c

/-- The image of the syllepsis is canonical. -/
instance isCanonical_map₂_syllepsis (a b : S) :
    K.toCompanions.IsCanonical (F.map₂ (SymmetricMonoidalBicategoryData.syllepsis a b).hom) :=
  IsCanonicalImage.syllepsis a b

omit [SymmetricMonoidalBicategoryData S] [ImageMarking K F] [IsCanonicalImage K F] in
/-- The image of the inverse of a cell with canonical image is canonical. -/
instance isCanonical_map₂_inv {a b : S} {f g : a ⟶ b} [K.toCompanions.Marked (F.map f)]
    [K.toCompanions.Marked (F.map g)] (e : f ≅ g)
    [K.toCompanions.IsCanonical (F.map₂ e.hom)] : K.toCompanions.IsCanonical (F.map₂ e.inv) :=
  haveI : K.toCompanions.IsCanonical (F.map₂Iso e).hom :=
    inferInstanceAs (K.toCompanions.IsCanonical (F.map₂ e.hom))
  Companions.isCanonical_inv K.toCompanions (F.map₂Iso e)

omit [SymmetricMonoidalBicategoryData S] [ImageMarking K F] [IsCanonicalImage K F] in
/-- The image of an isomorphism with canonical image is canonical. -/
instance isCanonical_map₂IsoImage {a b : S} {f g : a ⟶ b} [K.toCompanions.Marked (F.map f)]
    [K.toCompanions.Marked (F.map g)] (e : f ≅ g)
    [h : K.toCompanions.IsCanonical (F.map₂ e.hom)] :
    K.toCompanions.IsCanonical (F.map₂Iso e).hom :=
  h

end Bridge

end Canon
