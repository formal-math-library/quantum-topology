/-
Symmetric monoidal homomorphism data on squares and pairs of 2-cells.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairCoherence

/-!
# Homomorphism data on squares and pairs of 2-cells

Homomorphism data `W : C → D` act componentwise on 1-morphisms, squares and pairs of 2-cells. The
squares of the comparisons are the naturality squares of `W`, and the naturality laws of `W` say
that all comparison cells of this action are compatible pairs.

## Main definitions

* `Canon.SymmetricMonoidalHomomorphismData.mapPair`: the action on squares and pairs.

## Main results

* `Canon.SymmetricMonoidalHomomorphismData.isCompatibleData_mapPair`: its cells are compatible.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon

open CategoryTheory Bicategory

/-- The image of a square under a composite is the image of its image. -/
theorem BicatSquare.mapPseudofunctor_comp_pseudofunctor {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D] (F : B ⥤ᵖ C)
    (K : C ⥤ᵖ D) {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    BicatSquare.mapPseudofunctor (F.comp K) s =
      BicatSquare.mapPseudofunctor K (BicatSquare.mapPseudofunctor F s) := by
  ext
  change ((K.mapComp (F.map f) (F.map v)).inv ≫ K.map₂ (F.mapComp f v).inv) ≫
      K.map₂ (F.map₂ s.hom) ≫ K.map₂ (F.mapComp u g).hom ≫ (K.mapComp (F.map u) (F.map g)).hom =
    (K.mapComp (F.map f) (F.map v)).inv ≫ K.map₂ ((F.mapComp f v).inv ≫ F.map₂ s.hom ≫
      (F.mapComp u g).hom) ≫ (K.mapComp (F.map u) (F.map g)).hom
  simp

end Canon

namespace Canon.SymmetricMonoidalHomomorphismData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData ArrowPair

section

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] [SymmetricMonoidalBicategoryData C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [SymmetricMonoidalBicategoryData D]
  (W : SymmetricMonoidalHomomorphismData C D)

/-- The underlying pseudofunctor on squares and pairs. -/
abbrev mapPairPseudofunctor : Pseudofunctor (ArrowPair C) (ArrowPair D) where
  obj X := ⟨W.obj X.left, W.obj X.right, W.map X.hom⟩
  map f := Hom.mk (W.map (Hom.left f)) (W.map (Hom.right f))
    (BicatSquare.mapPseudofunctor W.toPseudofunctor (Hom.square f))
  map₂ η := Hom₂.mk (W.map₂ (Hom₂.left η)) (W.map₂ (Hom₂.right η))
  map₂_id _ := Hom₂.ext (W.map₂_id _) (W.map₂_id _)
  map₂_comp _ _ := Hom₂.ext (W.map₂_comp _ _) (W.map₂_comp _ _)
  mapId X := isoMk (W.mapId X.left) (W.mapId X.right)
  mapComp f g := isoMk (W.mapComp (Hom.left f) (Hom.left g))
    (W.mapComp (Hom.right f) (Hom.right g))
  map₂_whisker_left _ _ _ _ := Hom₂.ext (W.map₂_whisker_left _ _) (W.map₂_whisker_left _ _)
  map₂_whisker_right _ _ := Hom₂.ext (W.map₂_whisker_right _ _) (W.map₂_whisker_right _ _)
  map₂_associator _ _ _ := Hom₂.ext (W.map₂_associator _ _ _) (W.map₂_associator _ _ _)
  map₂_left_unitor _ := Hom₂.ext (W.map₂_left_unitor _) (W.map₂_left_unitor _)
  map₂_right_unitor _ := Hom₂.ext (W.map₂_right_unitor _) (W.map₂_right_unitor _)

/-- The square of `χ` at a pair of 1-morphisms. -/
abbrev mapPairTensor (X Y : ArrowPair C) :
    tensorObj (W.mapPairPseudofunctor.obj X) (W.mapPairPseudofunctor.obj Y) ≌
      W.mapPairPseudofunctor.obj (tensorObj X Y) where
  hom := Hom.mk (W.tensorComparison X.left Y.left).hom (W.tensorComparison X.right Y.right).hom
    (W.tensorComparisonNat X.hom Y.hom)
  inv := Hom.mk (W.tensorComparison X.left Y.left).inv (W.tensorComparison X.right Y.right).inv
    (W.tensorComparisonNat X.hom Y.hom).mate
  unit := isoMk (W.tensorComparison X.left Y.left).unit (W.tensorComparison X.right Y.right).unit
  counit := isoMk (W.tensorComparison X.left Y.left).counit
    (W.tensorComparison X.right Y.right).counit
  left_triangle := Iso.ext (Hom₂.ext (W.tensorComparison X.left Y.left).left_triangle_hom
    (W.tensorComparison X.right Y.right).left_triangle_hom)

/-- The square of `ι`. -/
abbrev mapPairUnit : (unit : ArrowPair D) ≌ W.mapPairPseudofunctor.obj unit where
  hom := Hom.mk W.unitComparison.hom W.unitComparison.hom W.unitComparisonSquare
  inv := Hom.mk W.unitComparison.inv W.unitComparison.inv W.unitComparisonSquare.mate
  unit := isoMk W.unitComparison.unit W.unitComparison.unit
  counit := isoMk W.unitComparison.counit W.unitComparison.counit
  left_triangle := Iso.ext (Hom₂.ext W.unitComparison.left_triangle_hom
    W.unitComparison.left_triangle_hom)

/-- Homomorphism data acting componentwise on 1-morphisms, squares and pairs of 2-cells. -/
def mapPair : SymmetricMonoidalHomomorphismData (ArrowPair C) (ArrowPair D) where
  toPseudofunctor := W.mapPairPseudofunctor
  tensorComparison X Y := W.mapPairTensor X Y
  tensorComparisonNat f g := isoMk (W.tensorComparisonNat (Hom.left f) (Hom.left g))
    (W.tensorComparisonNat (Hom.right f) (Hom.right g))
  unitComparison := W.mapPairUnit
  associativityCell X Y Z := isoMk (W.associativityCell X.left Y.left Z.left)
    (W.associativityCell X.right Y.right Z.right)
  leftUnitCell X := isoMk (W.leftUnitCell X.left) (W.leftUnitCell X.right)
  rightUnitCell X := isoMk (W.rightUnitCell X.left) (W.rightUnitCell X.right)
  braidingCell X Y := isoMk (W.braidingCell X.left Y.left) (W.braidingCell X.right Y.right)
  tensorComparisonNat_natural _ _ := Hom₂.ext (W.tensorComparisonNat_natural _ _)
    (W.tensorComparisonNat_natural _ _)
  tensorComparisonNat_id X Y := Iso.ext (Hom₂.ext
    (congrArg Iso.hom (W.tensorComparisonNat_id X.left Y.left))
    (congrArg Iso.hom (W.tensorComparisonNat_id X.right Y.right)))
  tensorComparisonNat_comp f f' g g' := Iso.ext (Hom₂.ext
    (congrArg Iso.hom (W.tensorComparisonNat_comp (Hom.left f) (Hom.left f') (Hom.left g)
      (Hom.left g')))
    (congrArg Iso.hom (W.tensorComparisonNat_comp (Hom.right f) (Hom.right f') (Hom.right g)
      (Hom.right g'))))
  associativityCell_natural _ _ _ := Hom₂.ext (W.associativityCell_natural _ _ _)
    (W.associativityCell_natural _ _ _)
  leftUnitCell_natural _ := Hom₂.ext (W.leftUnitCell_natural _) (W.leftUnitCell_natural _)
  rightUnitCell_natural _ := Hom₂.ext (W.rightUnitCell_natural _) (W.rightUnitCell_natural _)
  braidingCell_natural _ _ := Hom₂.ext (W.braidingCell_natural _ _) (W.braidingCell_natural _ _)

variable {W}

/-- The image of a compatible pair is compatible. -/
instance isCompatiblePair_mapPair_map₂ {X Y : ArrowPair C} {f g : X ⟶ Y} (η : f ⟶ g)
    [hη : IsCompatiblePair η] : IsCompatiblePair (W.mapPair.map₂ η) := by
  refine ⟨?_⟩
  have h' := congrArg W.map₂ hη.commutes
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc] at h'
  change W.map X.hom ◁ W.map₂ (Hom₂.right η) ≫
      (BicatSquare.mapPseudofunctor W.toPseudofunctor (Hom.square g)).hom =
    (BicatSquare.mapPseudofunctor W.toPseudofunctor (Hom.square f)).hom ≫
      W.map₂ (Hom₂.left η) ▷ W.map Y.hom
  simp only [BicatSquare.mapPseudofunctor_hom]
  rw [← cancel_epi (W.mapComp X.hom (Hom.right f)).hom,
    ← cancel_mono (W.mapComp (Hom.left g) Y.hom).inv]
  simpa using h'

/-- The image of an invertible compatible pair is compatible. -/
instance isCompatiblePair_mapPair_map₂Iso {X Y : ArrowPair C} {f g : X ⟶ Y} (e : f ≅ g)
    [IsCompatiblePair e.hom] : IsCompatiblePair (W.mapPair.toPseudofunctor.map₂Iso e).hom :=
  isCompatiblePair_mapPair_map₂ e.hom

variable (W)

/-- The square of `χ` at identities has identity sides, up to the comparisons. -/
theorem tensorComparisonNat_id_eq (a b : C) :
    W.tensorComparisonNat (𝟙 a) (𝟙 b) = BicatSquare.changeSides
      (tensorIso (W.mapId a) (W.mapId b) ≪≫ tensorId (W.obj a) (W.obj b)).symm
      (W.toPseudofunctor.map₂Iso (tensorId a b) ≪≫ W.mapId (tensorObj a b)).symm
      (BicatSquare.idSides (W.tensorComparison a b).hom) := by
  ext
  have h := congrArg Iso.hom (W.tensorComparisonNat_id a b)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at h
  simp only [BicatSquare.changeSides, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_inv]
  rw [← Category.assoc, ← h]
  simp [← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]

/-- The square of `χ` at a composite is that pasted from the squares at the factors. -/
theorem tensorComparisonNat_comp_eq {a a' a'' b b' b'' : C} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    W.tensorComparisonNat (f ≫ f') (g ≫ g') = BicatSquare.changeSides
      (tensorComp (W.map f) (W.map g) (W.map f') (W.map g') ≪≫
        tensorIso (W.mapComp f f').symm (W.mapComp g g').symm)
      ((W.mapComp _ _).symm ≪≫ W.toPseudofunctor.map₂Iso (tensorComp f g f' g'))
      (BicatSquare.comp (W.tensorComparisonNat f g) (W.tensorComparisonNat f' g')) := by
  rw [BicatSquare.changeSides, ← W.tensorComparisonNat_comp f f' g g']
  exact Iso.ext ((whiskerRightIso _ _).inv_hom_id_assoc _).symm

/-- The square of `χ` commutes with the images of two squares. -/
theorem isCompatible_tensorComparisonNat {a a' b b' c c' d d' : C} {u : a ⟶ b} {v : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} {u' : c ⟶ d} {v' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    (s : BicatSquare u v f g) (t : BicatSquare u' v' f' g') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.mapPseudofunctor W.toPseudofunctor s)
          (BicatSquare.mapPseudofunctor W.toPseudofunctor t)) (W.tensorComparisonNat g g'))
      (BicatSquare.paste (W.tensorComparisonNat f f')
        (BicatSquare.mapPseudofunctor W.toPseudofunctor (BicatSquare.tensor s t)))
      (W.tensorComparisonNat u u') (W.tensorComparisonNat v v') := by
  have h : BicatSquare.IsNatural (W.tensorComparisonNat (f ≫ v) (f' ≫ v'))
      (W.tensorComparisonNat (u ≫ g) (u' ≫ g')) (tensorHom₂ (W.map₂ s.hom) (W.map₂ t.hom))
      (W.map₂ (tensorHom₂ s.hom t.hom)) :=
    W.tensorComparisonNat_natural s.hom t.hom
  rw [W.tensorComparisonNat_comp_eq, W.tensorComparisonNat_comp_eq] at h
  refine BicatSquare.IsNatural.isCompatible_paste ?_
  convert BicatSquare.IsNatural.of_changeSides h using 1
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    change _ ≫ tensor.map₂ _ ≫ _ = _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ _
    rw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    exact congrArg tensor.map₂ (Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  · simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      PrelaxFunctor.map₂_comp, Category.assoc]
    rfl

end

section

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] [SymmetricMonoidalBicategoryData C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [SymmetricMonoidalBicategory D]
  (W : SymmetricMonoidalHomomorphismData C D)

/-- The comparison cells of the action on squares and pairs are compatible. -/
instance isCompatibleData_mapPair : IsCompatibleData W.mapPair where
  mapId X := ⟨BicatSquare.isCompatible_mapPseudofunctor_id W.toPseudofunctor X.hom⟩
  mapComp f g := ⟨BicatSquare.isCompatible_mapPseudofunctor_paste W.toPseudofunctor
    (Hom.square f) (Hom.square g)⟩
  tensorComparisonNat f g :=
    ⟨W.isCompatible_tensorComparisonNat (Hom.square f) (Hom.square g)⟩
  associativityCell X Y Z := ⟨W.associativityCell_natural X.hom Y.hom Z.hom⟩
  leftUnitCell X := ⟨W.leftUnitCell_natural X.hom⟩
  rightUnitCell X := ⟨W.rightUnitCell_natural X.hom⟩
  braidingCell X Y := ⟨W.braidingCell_natural X.hom Y.hom⟩

end

end Canon.SymmetricMonoidalHomomorphismData
