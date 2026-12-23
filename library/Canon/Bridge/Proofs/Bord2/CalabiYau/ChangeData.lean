/-
Evaluations and changes of duality data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.MapPair
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.CalabiYauTransport

/-!
# Transported trivialisations and changes of duality data

A homomorphism takes a lift to the duals that respects trivialisations of Serre automorphisms to
one that respects the transported trivialisations. Hence the transported trivialisation, and with
it the notion of evaluation at an object, does not depend on the duality data.

## Main results

* `Canon.SymmetricMonoidalHomomorphism.isCompatible_map`: images of compatible lifts.
* `Canon.SymmetricMonoidalHomomorphism.trivialisationImage_eq`: independence of the data.
* `Canon.IsEvaluationAt.of_lift`: evaluations for one choice of data are ones for another.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData ArrowPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C] {x y : B} {f : x ⟶ y}
  {d : SerreData x} {d' : SerreData y}

namespace ArrowPair

/-- The units of the associators commute with their squares. -/
instance isCompatiblePair_associator_unit_inv (X Y Z : ArrowPair B) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.associator X Y Z).unit.inv :=
  ⟨BicatSquare.isCompatible_paste_mate _⟩

/-- The units of the right unitors commute with their squares. -/
instance isCompatiblePair_rightUnitor_unit_inv (X : ArrowPair B) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.rightUnitor X).unit.inv :=
  ⟨BicatSquare.isCompatible_paste_mate _⟩

variable (W : SymmetricMonoidalHomomorphismData B C)

/-- The units of the comparisons of tensor products commute with their squares. -/
instance isCompatiblePair_mapPair_tensorComparison_unit (X Y : ArrowPair B) :
    IsCompatiblePair (W.mapPair.tensorComparison X Y).unit.hom :=
  IsCompatiblePair.inv (W.mapPair.tensorComparison X Y).unit.symm
    (he := ⟨BicatSquare.isCompatible_paste_mate (W.tensorComparisonNat X.hom Y.hom)⟩)

/-- The counits of the comparisons of tensor products commute with their squares. -/
instance isCompatiblePair_mapPair_tensorComparison_counit (X Y : ArrowPair B) :
    IsCompatiblePair (W.mapPair.tensorComparison X Y).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste (W.tensorComparisonNat X.hom Y.hom)⟩

/-- The counit of the comparison of units commutes with its square. -/
instance isCompatiblePair_mapPair_unitComparison_counit :
    IsCompatiblePair W.mapPair.unitComparison.counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste W.unitComparisonSquare⟩

end ArrowPair

namespace SerreData.EvalLift

variable (l : SerreData.EvalLift f d d')

/-- The evaluations as a morphism of 1-morphisms, by the square of the lift. -/
abbrev evHom :
    (tensorObj (⟨x, y, f⟩ : ArrowPair B) ⟨d.dual, d'.dual, l.dualMap⟩) ⟶ (unit : ArrowPair B) :=
  ArrowPair.Hom.mk d.ev d'.ev l.evSquare

/-- The right adjoints as a morphism of 1-morphisms, by the square of the lift. -/
abbrev evRightHom :
    (unit : ArrowPair B) ⟶ (tensorObj (⟨x, y, f⟩ : ArrowPair B) ⟨d.dual, d'.dual, l.dualMap⟩) :=
  ArrowPair.Hom.mk d.evRight d'.evRight l.evRightSquare

/-- The two adjunctions as an adjunction of morphisms of 1-morphisms. -/
abbrev pairAdjunction : l.evHom ⊣ l.evRightHom where
  unit := ⟨d.adj.unit, d'.adj.unit⟩
  counit := ⟨d.adj.counit, d'.adj.counit⟩
  left_triangle := Hom₂.ext d.adj.left_triangle d'.adj.left_triangle
  right_triangle := Hom₂.ext d.adj.right_triangle d'.adj.right_triangle

/-- The units commute with the squares of a lift. -/
theorem isCompatiblePair_unit : IsCompatiblePair l.pairAdjunction.unit :=
  ⟨BicatSquare.unit_of_mateEquiv l.isMate⟩

variable (Z : SymmetricMonoidalHomomorphismData B C)

/-- The image adjunction of morphisms of 1-morphisms. -/
abbrev imageAdjunction : Z.mapPair.imageEv l.evHom ⊣ Z.mapPair.imageCoev l.evRightHom :=
  (Equivalence.homAdjunction (Z.mapPair.tensorComparison _ _)).comp
    ((Z.mapPair.toPseudofunctor.mapAdjunction l.pairAdjunction).comp
      (Equivalence.invAdjunction Z.mapPair.unitComparison))

/-- The units of the image adjunctions commute with the squares. -/
theorem isCompatiblePair_imageAdjunction : IsCompatiblePair (l.imageAdjunction Z).unit := by
  have := l.isCompatiblePair_unit
  dsimp only [imageAdjunction, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, Pseudofunctor.mapAdjunction, bicategoricalComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

/-- The image of a lift, as a lift to the image data. -/
def map : SerreData.EvalLift (Z.map f) (Z.imageSerreData d) (Z.imageSerreData d') where
  dualMap := Z.map l.dualMap
  evSquare := ArrowPair.Hom.square (Z.mapPair.imageEv l.evHom)
  evRightSquare := ArrowPair.Hom.square (Z.mapPair.imageCoev l.evRightHom)
  isMate := BicatSquare.inv_eq_mateEquiv (Z.imageSerreData d).adj (Z.imageSerreData d').adj _ _
    (l.isCompatiblePair_imageAdjunction Z).commutes

set_option maxHeartbeats 2000000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxHeartbeats 400000 in
-- The pasting is long.
set_option synthInstance.maxSize 4000 in
/-- The comparisons of Serre automorphisms commute with the squares of a lift and of its image. -/
theorem isCompatible_imageSerreIso :
    BicatSquare.IsCompatible (serreSquare (l.map Z)).symm
      (BicatSquare.mapPseudofunctor Z.toPseudofunctor (serreSquare l).symm)
      (Z.imageSerreIso d) (Z.imageSerreIso d') := by
  have : ∀ {a b : ArrowPair B} {u v : a ⟶ b} (e : u ≅ v) [IsCompatiblePair e.inv],
      IsCompatiblePair (Z.mapPair.map₂Iso e.symm).hom := fun e =>
    SymmetricMonoidalHomomorphismData.isCompatiblePair_mapPair_map₂ e.inv
  let G := Z.mapPair
  let X : ArrowPair B := ⟨x, y, f⟩
  let D : ArrowPair B := ⟨d.dual, d'.dual, l.dualMap⟩
  have h : IsCompatiblePair (BicatSquare.isoOfIdSides
      (BicatSquare.paste (G.rightUnitorSquare X) <|
        BicatSquare.paste (G.tensorLeftSquare X (G.imageCoevSquare l.evRightHom)) <|
        BicatSquare.paste (BicatSquare.mateMap G.toPseudofunctor (G.associatorSquare X X D)) <|
        BicatSquare.paste (G.tensorRightSquare D (G.braidingCell X X)) <|
        BicatSquare.paste (G.associatorSquare X X D) <|
        BicatSquare.paste (G.tensorLeftSquare X (G.imageEvSquare l.evHom))
          (BicatSquare.mateMap G.toPseudofunctor (G.rightUnitorSquare X))) ≪≫
    (G.mapComp _ _ ≪≫ whiskerLeftIso _ (G.mapComp _ _ ≪≫ whiskerLeftIso _
      (G.mapComp _ _ ≪≫ whiskerLeftIso _ (G.mapComp _ _ ≪≫ whiskerLeftIso _
        (G.mapComp _ _ ≪≫ whiskerLeftIso _ (G.mapComp _ _)))))).symm).hom := by
    infer_instance
  exact h.commutes

end SerreData.EvalLift

namespace SymmetricMonoidalHomomorphism

variable (Z : SymmetricMonoidalHomomorphism B C)

/-- The image of an equivalence with a lift respecting trivialisations respects the transported
trivialisations. -/
theorem isCompatible_map (hX : IsFullyDualizableObject (Z.obj x))
    (hY : IsFullyDualizableObject (Z.obj y)) (hf : IsInternalEquivalence (Z.map f))
    (l : SerreData.EvalLift f d d') {t : serreAutomorphism d ≅ 𝟙 x}
    {t' : serreAutomorphism d' ≅ 𝟙 y}
    (h : BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id f) t t') :
    CalabiYauObject.IsCompatible ⟨Z.obj x, hX, Z.trivialisationImage hX t⟩
      ⟨Z.obj y, hY, Z.trivialisationImage hY t'⟩ (Z.map f) := by
  obtain ⟨l₀⟩ := SerreData.exists_lift hX.serreData hY.serreData hf
  refine ⟨l₀, ?_⟩
  let L := l.map Z.toSymmetricMonoidalHomomorphismData
  have h₁ : BicatSquare.IsCompatible (serreSquare l₀).symm (serreSquare L).symm
      (BicatSquare.isoOfIdSides (serreSquare (Z.changeLift d hX)).symm)
      (BicatSquare.isoOfIdSides (serreSquare (Z.changeLift d' hY)).symm) := by
    obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := hf
    have e := SerreData.serrePasting_of_iso
      (Bicategory.rightUnitor (Z.map f) ≪≫ (Bicategory.leftUnitor (Z.map f)).symm)
      ⟨g, ⟨u ≪≫ whiskerRightIso (Bicategory.leftUnitor _).symm _⟩,
        ⟨whiskerLeftIso _ (Bicategory.leftUnitor _) ≪≫ c⟩⟩
      (l₀.comp (Z.changeLift d' hY)) ((Z.changeLift d hX).comp L)
    rw [← serreSquare_symm, ← serreSquare_symm,
      BicatSquare.serreSquare_comp, BicatSquare.serreSquare_comp] at e
    exact BicatSquare.isCompatible_of_comp_eq e
  have h₂ : BicatSquare.IsCompatible
      (BicatSquare.mapPseudofunctor Z.toPseudofunctor (serreSquare l).symm)
      (BicatSquare.id (Z.map f)) (Z.map₂Iso t ≪≫ Z.mapId x) (Z.map₂Iso t' ≪≫ Z.mapId y) := by
    let q : (⟨x, y, f⟩ : ArrowPair B) ⟶ ⟨x, y, f⟩ :=
      ArrowPair.Hom.mk (serreAutomorphism d) (serreAutomorphism d') (serreSquare l).symm
    let p : q ⟶ 𝟙 _ :=
      ⟨t.hom, t'.hom⟩
    have hp : IsCompatiblePair p := ⟨h⟩
    have : IsCompatiblePair
        (Z.mapPair.map₂ p ≫ (Z.mapPair.mapId (⟨x, y, f⟩ : ArrowPair B)).hom) := inferInstance
    exact this.commutes
  simpa only [SymmetricMonoidalHomomorphism.trivialisationImage,
    SymmetricMonoidalHomomorphism.serreComparison, Iso.trans_assoc] using
      (h₁.trans (l.isCompatible_imageSerreIso Z.toSymmetricMonoidalHomomorphismData)).trans h₂

/-- The transported trivialisation is the same for duality data joined by a lift of the identity
that respects the trivialisations. -/
theorem trivialisationImage_eq {d₁ : SerreData x} (hX : IsFullyDualizableObject (Z.obj x))
    (l : SerreData.EvalLift (𝟙 x) d d₁) {t : serreAutomorphism d ≅ 𝟙 x}
    {t₁ : serreAutomorphism d₁ ≅ 𝟙 x}
    (h : BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id (𝟙 x)) t t₁) :
    Z.trivialisationImage hX t = Z.trivialisationImage hX t₁ := by
  let X : CalabiYauObject C := ⟨Z.obj x, hX, Z.trivialisationImage hX t⟩
  have hid : IsInternalEquivalence (𝟙 (Z.obj x)) :=
    ⟨𝟙 _, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩
  have hf : IsInternalEquivalence (Z.map (𝟙 x)) :=
    ⟨𝟙 _, ⟨(Bicategory.leftUnitor _).symm ≪≫ whiskerRightIso (Z.mapId x).symm _⟩,
      ⟨whiskerLeftIso _ (Z.mapId x) ≪≫ Bicategory.leftUnitor _⟩⟩
  exact X.trivialisation_unique hid (CalabiYauObject.isCompatible_id X)
    ((Z.isCompatible_map hX hX hf l h).of_iso (Z.mapId x))

end SymmetricMonoidalHomomorphism

/-- An evaluation at an object stays one when the duality data and the trivialisation are changed
along a lift of the identity that respects the trivialisations. -/
theorem IsEvaluationAt.of_lift {d₁ : SerreData x} {t : serreAutomorphism d ≅ 𝟙 x}
    {t₁ : serreAutomorphism d₁ ≅ 𝟙 x} {F : SymmetricMonoidalHomomorphism B C ⥤ᵖ CalabiYauObject C}
    (hF : IsEvaluationAt t F) (l : SerreData.EvalLift (𝟙 x) d d₁)
    (h : BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id (𝟙 x)) t t₁) :
    IsEvaluationAt t₁ F where
  obj_eq Z := by
    obtain ⟨hX, e⟩ := hF.obj_eq Z
    exact ⟨hX, e.trans (congrArg (CalabiYauObject.mk _ hX)
      (Z.trivialisationImage_eq hX l h))⟩
  map_eq θ := hF.map_eq θ
  map₂_eq m := hF.map₂_eq m
  mapId_eq Z := hF.mapId_eq Z
  mapComp_eq θ θ' := hF.mapComp_eq θ θ'

end Canon
