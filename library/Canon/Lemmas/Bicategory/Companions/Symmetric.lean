/-
The symmetric monoidal bicategory of companions and natural families of squares.
-/
import Canon.Lemmas.Bicategory.Companions.Monoidal
import Canon.Lemmas.Bicategory.Companions.Adjunction
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat

/-!
# Symmetric monoidal bicategories from companions

If moreover the braiding is a pair of inverse natural families of squares, equal to each other
after the swap, and the hexagon equations hold for tight morphisms and for cores, the monoidal
bicategory of the companions is symmetric monoidal: the hexagonators and the syllepsis are the
comparisons of the markings, and the axioms hold as canonical 2-morphisms are unique.

## Main definitions

* `CategoryTheory.Bicategory.SymMonCompanions K`: the data.
* `CategoryTheory.Bicategory.SymMonCompanions.toSymMonBicat`: the symmetric monoidal bicategory.
-/

universe t s w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] (K : TensorCompanions.{t, s} B)

namespace TensorCompanions

/-- The swapped tensor product of marked 1-morphisms is marked. -/
instance markedSwap {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') [mf : K.toCompanions.Marked f]
    [mg : K.toCompanions.Marked g] :
    K.toCompanions.Marked
      (((Prod.swap B B).toPseudofunctor.comp K.tensor).map (f ×ₘ g)) :=
  inferInstanceAs (K.toCompanions.Marked (K.tensor.map (g ×ₘ f)))

end TensorCompanions

open TensorCompanions

/-- The data of a symmetric monoidal bicategory in a bicategory with companions and tensor
product. -/
structure SymMonCompanions extends MonoidalCompanions K where
  /-- The braiding. -/
  braid : K.toCompanions.NaturalEquiv K.tensor
    ((Bicategory.Prod.swap B B).toPseudofunctor.comp K.tensor)
  braid_canonical {a b a' b' : B} (φ : K.Tight a a') (ψ : K.Tight b b') :
    K.toCompanions.IsCanonical
      (K.cell _ _ (braid.hom.core (K.companion φ ×ₘ K.companion ψ)) (braid.hom.isOver _)).hom
  symm_app (A B₁ : B) : braid.hom.app (A, B₁) = braid.inv.app (B₁, A)
  hexR_app (A B₁ C : B) :
    K.trans (assoc.hom.app ((A, B₁), C))
        (K.trans (braid.hom.app (A, K.tensor.obj (B₁, C))) (assoc.hom.app ((B₁, C), A))) =
      K.trans (K.sumTight (braid.hom.app (A, B₁)) (K.refl C))
        (K.trans (assoc.hom.app ((B₁, A), C)) (K.sumTight (K.refl B₁) (braid.hom.app (A, C))))
  hexS_app (A B₁ C : B) :
    K.trans (assoc.inv.app ((A, B₁), C))
        (K.trans (braid.hom.app (K.tensor.obj (A, B₁), C)) (assoc.inv.app ((C, A), B₁))) =
      K.trans (K.sumTight (K.refl A) (braid.hom.app (B₁, C)))
        (K.trans (assoc.inv.app ((A, C), B₁)) (K.sumTight (braid.hom.app (A, C)) (K.refl B₁)))
  symm_core {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    braid.hom.core (f ×ₘ g) = braid.inv.core (g ×ₘ f)
  hexR_core {a b c a' b' c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    K.transCore (assoc.hom.core ((f ×ₘ g) ×ₘ h))
        (K.transCore (braid.hom.core (f ×ₘ K.tensor.map (g ×ₘ h)))
          (assoc.hom.core ((g ×ₘ h) ×ₘ f))) =
      K.transCore (K.sumCore (braid.hom.core (f ×ₘ g)) (K.idCore h))
        (K.transCore (assoc.hom.core ((g ×ₘ f) ×ₘ h))
          (K.sumCore (K.idCore g) (braid.hom.core (f ×ₘ h))))
  hexS_core {a b c a' b' c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    K.transCore (assoc.inv.core ((f ×ₘ g) ×ₘ h))
        (K.transCore (braid.hom.core (K.tensor.map (f ×ₘ g) ×ₘ h))
          (assoc.inv.core ((h ×ₘ f) ×ₘ g))) =
      K.transCore (K.sumCore (K.idCore f) (braid.hom.core (g ×ₘ h)))
        (K.transCore (assoc.inv.core ((f ×ₘ h) ×ₘ g))
          (K.sumCore (braid.hom.core (f ×ₘ h)) (K.idCore g)))

namespace SymMonCompanions

open MonoidalCompanions

variable {K} (M : SymMonCompanions K) {a b a' b' : B}

/-- The braiding. -/
abbrev braiding : Braiding M.tensorAssociator :=
  M.braid.toEquivalence

/-- A braiding component is marked. -/
instance markedBApp (X Y : B) : K.toCompanions.Marked ((M.braiding).bApp X Y) :=
  ⟨M.braid.hom.app (X, Y), Iso.refl _⟩

/-- An inverse braiding component is marked. -/
instance markedBInvApp (X Y : B) : K.toCompanions.Marked ((M.braiding).bInvApp X Y) :=
  ⟨M.braid.inv.app (X, Y), Iso.refl _⟩

/-- The braiding at marked 1-morphisms is canonical. -/
instance isCanonical_bNat (f : a ⟶ a') (g : b ⟶ b') [mf : K.toCompanions.Marked f]
    [mg : K.toCompanions.Marked g] : K.toCompanions.IsCanonical ((M.braiding).bNat f g).hom := by
  let e : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅ K.companion mf.tight ×ₘ K.companion mg.tight :=
    Iso.prod mf.iso mg.iso
  exact M.braid.hom.isCanonical_of_iso e (mf := markedTensor K f g)
    (mf' := markedTensor K _ _) (mg := markedSwap K f g) (mg' := markedSwap K _ _)
    (hF := isCanonical_map₂ K mf.iso.hom mg.iso.hom)
    (hG := isCanonical_map₂ K mg.iso.inv mf.iso.inv)
    (hcell := M.braid_canonical mf.tight mg.tight)

/-- The counit of the braiding is canonical. -/
instance isCanonical_bCounitIso (X Y : B) :
    K.toCompanions.IsCanonical ((M.braiding).bCounitIso X Y).hom :=
  Companions.isCanonical_cancelIso (M.braid.inv_hom_app (X, Y))

/-- The adjunction of the braiding is canonical. -/
instance isCanonicalAdjunction_bAdjunction (X Y : B) :
    K.toCompanions.IsCanonicalAdjunction ((M.braiding).bAdjunction X Y) where
  unit := Companions.isCanonical_inv K.toCompanions
    (K.toCompanions.cancelIso (M.braid.hom_inv_app (X, Y)))
  counit := M.isCanonical_bCounitIso X Y

/-- The adjunction of the associator is canonical. -/
instance isCanonicalAdjunction_assocAdjunction (X Y Z : B) :
    K.toCompanions.IsCanonicalAdjunction ((M.tensorAssociator).assocAdjunction X Y Z) where
  unit := M.isCanonical_assocUnitIso X Y Z
  counit := M.isCanonical_assocCounitIso X Y Z

/-- The adjunction of the inverse associator is canonical. -/
instance isCanonicalAdjunction_assocInvAdjunction (X Y Z : B) :
    K.toCompanions.IsCanonicalAdjunction ((M.tensorAssociator).assocInvAdjunction X Y Z) where
  unit := Companions.isCanonical_inv K.toCompanions ((M.tensorAssociator).assocCounitIso X Y Z)
  counit := Companions.isCanonical_inv K.toCompanions ((M.tensorAssociator).assocUnitIso X Y Z)

/-- A tensor product of canonical adjunctions is canonical. -/
instance isCanonicalAdjunction_tensorAdjunction {f : a ⟶ a'} {g : a' ⟶ a} {f' : b ⟶ b'}
    {g' : b' ⟶ b} [K.toCompanions.Marked f] [K.toCompanions.Marked g]
    [K.toCompanions.Marked f'] [K.toCompanions.Marked g'] (adj : f ⊣ g) (adj' : f' ⊣ g')
    [h : K.toCompanions.IsCanonicalAdjunction adj]
    [h' : K.toCompanions.IsCanonicalAdjunction adj'] :
    K.toCompanions.IsCanonicalAdjunction ((M.tensorAssociator).tensorAdjunction adj adj') := by
  have := h.unit; have := h.counit; have := h'.unit; have := h'.counit
  constructor
  · change K.toCompanions.IsCanonical (((M.tensorAssociator).tensorIdIso a b).inv ≫
      K.tensor.map₂ (f := 𝟙 a ×ₘ 𝟙 b) (g := (f ≫ g) ×ₘ (f' ≫ g')) (adj.unit ×ₘ adj'.unit) ≫
      (tensorator K.tensor f g f' g').inv)
    infer_instance
  · change K.toCompanions.IsCanonical ((tensorator K.tensor g f g' f').hom ≫
      K.tensor.map₂ (f := (g ≫ f) ×ₘ (g' ≫ f')) (g := 𝟙 a' ×ₘ 𝟙 b')
        (adj.counit ×ₘ adj'.counit) ≫ (K.tensor.mapId (a', b')).hom)
    infer_instance

/-- The comparison of the two sides of the first hexagon. -/
def hexRIso (A B₁ C : B) :
    (M.tensorAssociator).assocApp A B₁ C ≫ (M.braiding).bApp A
    ((M.tensorAssociator).tensorObj B₁ C) ≫ (M.tensorAssociator).assocApp B₁ C A ≅
      (M.tensorAssociator).tensorHom ((M.braiding).bApp A B₁) (𝟙 C) ≫ (M.tensorAssociator).assocApp
      B₁ A C ≫
        (M.tensorAssociator).tensorHom (𝟙 B₁) ((M.braiding).bApp A C) :=
  K.toCompanions.comparison _ _ (M.hexR_app A B₁ C)

/-- The comparison of the two sides of the first hexagon is canonical. -/
instance isCanonical_hexRIso (A B₁ C : B) :
    K.toCompanions.IsCanonical (M.hexRIso A B₁ C).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.hexR_app A B₁ C)

/-- The comparison of the two sides of the second hexagon. -/
def hexSIso (A B₁ C : B) :
    (M.tensorAssociator).assocInvApp A B₁ C ≫ (M.braiding).bApp
    ((M.tensorAssociator).tensorObj A B₁) C ≫ (M.tensorAssociator).assocInvApp C A B₁ ≅
      (M.tensorAssociator).tensorHom (𝟙 A) ((M.braiding).bApp B₁ C) ≫
      (M.tensorAssociator).assocInvApp A C B₁ ≫
        (M.tensorAssociator).tensorHom ((M.braiding).bApp A C) (𝟙 B₁) :=
  K.toCompanions.comparison _ _ (M.hexS_app A B₁ C)

/-- The comparison of the two sides of the second hexagon is canonical. -/
instance isCanonical_hexSIso (A B₁ C : B) :
    K.toCompanions.IsCanonical (M.hexSIso A B₁ C).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.hexS_app A B₁ C)

/-- The comparison of the braiding with its inverse after the swap. -/
def syllepsisIso (A B₁ : B) : (M.braiding).bApp A B₁ ≅ (M.braiding).bInvApp B₁ A :=
  K.toCompanions.comparison _ _ (M.symm_app A B₁)

/-- The comparison of the braiding with its inverse is canonical. -/
instance isCanonical_syllepsisIso (A B₁ : B) :
    K.toCompanions.IsCanonical (M.syllepsisIso A B₁).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.symm_app A B₁)

/-- The hexagonators: the comparisons of the markings. -/
def hexagonators : Hexagonators (M.braiding) where
  hexR := M.hexRIso
  hexR_naturality {A B₁ C A' B₁' C'} f g h := by
    have hs := (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((f ×ₘ g) ×ₘ h))).paste
      ((K.toCompanions.isSquare_cell (M.braid.hom.isOver (f ×ₘ K.tensor.map (g ×ₘ h)))).paste
        (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((g ×ₘ h) ×ₘ f))))
    have ht := (isSquare_tensor K (K.toCompanions.isSquare_cell (M.braid.hom.isOver (f ×ₘ g)))
        (K.toCompanions.isSquare_idNat h)).paste
      ((K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((g ×ₘ f) ×ₘ h))).paste
        (isSquare_tensor K (K.toCompanions.isSquare_idNat g)
          (K.toCompanions.isSquare_cell (M.braid.hom.isOver (f ×ₘ h)))))
    exact (hs.congr (M.hexR_core f g h)).modification ht _ _
      (hμ := M.isCanonical_hexRIso A B₁ C) (hμ' := M.isCanonical_hexRIso A' B₁' C')
  hexS := M.hexSIso
  hexS_naturality {A B₁ C A' B₁' C'} f g h := by
    have hs := (K.toCompanions.isSquare_cell (M.assoc.inv.isOver ((f ×ₘ g) ×ₘ h))).paste
      ((K.toCompanions.isSquare_cell (M.braid.hom.isOver (K.tensor.map (f ×ₘ g) ×ₘ h))).paste
        (K.toCompanions.isSquare_cell (M.assoc.inv.isOver ((h ×ₘ f) ×ₘ g))))
    have ht := (isSquare_tensor K (K.toCompanions.isSquare_idNat f)
        (K.toCompanions.isSquare_cell (M.braid.hom.isOver (g ×ₘ h)))).paste
      ((K.toCompanions.isSquare_cell (M.assoc.inv.isOver ((f ×ₘ h) ×ₘ g))).paste
        (isSquare_tensor K (K.toCompanions.isSquare_cell (M.braid.hom.isOver (f ×ₘ h)))
          (K.toCompanions.isSquare_idNat g)))
    exact (hs.congr (M.hexS_core f g h)).modification ht _ _
      (hμ := M.isCanonical_hexSIso A B₁ C) (hμ' := M.isCanonical_hexSIso A' B₁' C')

/-- The syllepsis: the comparison of the markings. -/
def syllepsis : Syllepsis (M.braiding) where
  app := M.syllepsisIso
  naturality {A B₁ A' B₁'} f g := by
    have hs := K.toCompanions.isSquare_cell (M.braid.hom.isOver (f ×ₘ g))
    have ht := K.toCompanions.isSquare_cell (M.braid.inv.isOver (g ×ₘ f))
    exact (hs.congr (M.symm_core f g)).modification ht _ _
      (hμ := M.isCanonical_syllepsisIso A B₁) (hμ' := M.isCanonical_syllepsisIso A' B₁')

/-- A component of the first hexagonator is canonical. -/
instance isCanonical_hexR (A B₁ C : B) : K.toCompanions.IsCanonical
    ((M.hexagonators).hexR A B₁ C).hom :=
  M.isCanonical_hexRIso A B₁ C

/-- A component of the second hexagonator is canonical. -/
instance isCanonical_hexS (A B₁ C : B) : K.toCompanions.IsCanonical
    ((M.hexagonators).hexS A B₁ C).hom :=
  M.isCanonical_hexSIso A B₁ C

/-- A component of the syllepsis is canonical. -/
instance isCanonical_syllepsis (A B₁ : B) : K.toCompanions.IsCanonical ((M.syllepsis).app A B₁).hom
    :=
  M.isCanonical_syllepsisIso A B₁

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

/-- The symmetric structure of the data. -/
def toSymmetric : SymmetricMonoidalBicategory (M.tensorAssociator) M.pentagonator M.associahedron
    M.tensorUnit
    M.twoUnitors where
  unitLaws := ⟨rfl, M.toMonoidalBicategory.unitPrism₂, M.toMonoidalBicategory.unitPrism₃⟩
  braiding := M.braiding
  hexagonators := M.hexagonators
  shuffleOneThree A B₁ C D := by
    simp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB,
      TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  shuffleThreeOne A B₁ C D := by
    simp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB,
      TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3, Pentagonator.conjApp]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  shuffleTwoTwo A B₁ C D := by
    simp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB,
      TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3, Pentagonator.conjApp,
      Pentagonator.leftMate, Pentagonator.rightMate, TensorAssociator.whiskerTensorLeft,
      TensorAssociator.whiskerTensorRight, TensorAssociator.tensorInterchange]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  breenPolytope A B₁ C := by
    simp only [Hexagonators.breenA, Hexagonators.breenB, Hexagonators.hexR₁]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  syllepsis := M.syllepsis
  compatR A B₁ C := by
    simp only [Syllepsis.compatRSide, Hexagonators.hexSConj]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  compatS A B₁ C := by
    simp only [Syllepsis.compatSSide, Hexagonators.hexRConj]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _
  symmetric A B₁ := by
    simp only [Syllepsis.fullTwistIso]
    exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The symmetric monoidal bicategory of the data. -/
def toSymMonBicat : SymMonBicat.{w, v, u} where
  carrier := B
  monoidal := M.toMonoidalBicategory
  sylleptic := M.toSymmetric.toSyllepticMonoidalBicategory
  isSymmetric := M.toSymmetric.symmetric

end SymMonCompanions

end CategoryTheory.Bicategory
