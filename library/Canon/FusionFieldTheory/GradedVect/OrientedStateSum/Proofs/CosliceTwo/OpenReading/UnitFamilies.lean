/-
The cells of the décalages starting at the unit, over all labels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelProducts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedUnits
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary

/-!
# Cells starting at the unit, naturally in the label

The label zero has one map to and one map from every label, so the units of the labels form a
fibrant family and maps out of them are rigid.  The steps resolved at the units, the points and
the squares of the décalages in them, and their pins at the units are natural in the label.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.fromLabelZero`: the units of a family.
* `FusionFieldTheory.CosliceTwo.unitResolvedFamily`, `closedPinsFamily`: the cells and the pins.
* `FusionFieldTheory.CosliceTwo.unitPointFamily`, `unitSquareFamily`, `pinStartFamily`: **the
  cells of the décalages and their pinning, natural in the label.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (colLevels rowLevels pairIndex pairHom)
open CobordismLow.Local (Index)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Zero

variable {K : Type} [SmallCategory K] (F : SegalGamma ⥤ K ⥤ SSet.{0})

/-- The units of a family: its value at the label zero, over all labels. -/
def fromLabelZero : (Functor.const SegalGamma).obj (F.obj (0 : ℕ)) ⟶ F where
  app r := F.map (SegalGamma.unitHom r)
  naturality r r' f := (Category.id_comp _).trans
    ((congrArg F.map (SegalGamma.hom_zero_ext (SegalGamma.unitHom r')
      (SegalGamma.unitHom r ≫ f))).trans (F.map_comp _ _))

variable {F}

/-- The units of a fibrant family form one. -/
theorem isFibrantFamily_labelZero (hF : IsFibrantFamily F) :
    IsFibrantFamily ((Functor.const SegalGamma).obj (F.obj (0 : ℕ))) :=
  isFibrantFamily_const (J := SegalGamma) (0 : ℕ) SegalGamma.zeroHom
    (fun u v ↦ SegalGamma.hom_to_zero_ext u v)
    (hF.obj (0 : ℕ))

/-- Maps out of the units in one class at the label zero are in one class. -/
theorem sameFamily_of_labelZero {G : SegalGamma ⥤ K ⥤ SSet.{0}} (hG : IsFibrantFamily G)
    {W : K ⥤ SSet.{0}} {α β : (Functor.const SegalGamma).obj W ⟶ G}
    (h : SameClass (α.app (0 : ℕ)) (β.app (0 : ℕ))) : SameFamily α β :=
  sameFamily_of_initial (J := SegalGamma) (0 : ℕ) SegalGamma.unitHom
    (fun u v ↦ SegalGamma.hom_zero_ext u v) hG h

end Zero

variable (Z : Canon.GammaSpace.{0} 3)

/-- The ends of the steps starting at the units. -/
abbrev unitPairFamily : (Functor.const SegalGamma).obj ((stepFamily Z ⦋0⦌).obj (0 : ℕ)) ⊗
      stepFamily Z ⦋0⦌ ⟶ stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌ :=
  fromLabelZero (stepFamily Z ⦋0⦌) ⊗ₘ 𝟙 _

/-- **The steps resolved at the units, over all labels.** -/
abbrev unitResolvedFamily : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoFamily (stepEndsFamily Z) (unitPairFamily Z)

/-- The strict end of a step resolved at a unit, over all labels. -/
abbrev unitTailFamily : unitResolvedFamily Z ⟶ stepFamily Z ⦋0⦌ :=
  hoFamilySnd _ _ ≫ snd _ _

/-- The unit under a cell of a décalage does not depend on the label. -/
theorem map_label_headUnit {r r' : SegalGamma} (f : r ⟶ r') (p : Fin 2 → SimplexCategory) :
    (gridDecalageFamily Z p).map f ≫ headUnit Z r' p = headUnit Z r p := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let C := (gridPower Z).obj q
  let v : Index.mk r p ⟶ Index.mk r' p := (f, 𝟙 _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((hoPullbackFunctor.snd (Codiagonal.decalageLeg C) (Codiagonal.unitLeg C)).naturality
      v)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (CartesianMonoidalCategory.tensorHom_snd _ _).trans (Category.comp_id _)

/-- The units under the cells, over all labels. -/
def headUnitFamily (p : Fin 2 → SimplexCategory) : gridDecalageFamily Z p ⟶
    (Functor.const SegalGamma).obj ((stepFamily Z ⦋0⦌).obj (0 : ℕ)) where
  app r := headUnit Z r p
  naturality _ _ f := (map_label_headUnit Z f p).trans (Category.comp_id _).symm

/-- The cells of the first row at a place, over all labels. -/
abbrev placeRowsFamily (p : Fin 2 → SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  evaluation SegalGamma (NUpleSimplicialSpace.{0} 2) ⋙
    (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op p)) ⋙
      (Functor.whiskeringLeft _ _ _).obj (gridPower Z ⋙ rowsConstant)

/-- A cell of a décalage lies over its row, over all labels. -/
def placeProjFamily (p : Fin 2 → SimplexCategory) :
    gridDecalageFamily Z p ⟶ placeRowsFamily Z p where
  app r := placeProj Z r p
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    NatTrans.congr_app ((decalageProjNat.app ((gridPower Z).obj q)).naturality f) (op p))

/-- A vertex of the cells at a place is natural in the label. -/
theorem map_label_vertexCell {r r' : SegalGamma} (f : r ⟶ r')
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) {p : Fin 2 → SimplexCategory}
    (h : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) :
    (((gridPower Z).obj q).map f).app (op p) ≫ (((gridPower Z).obj q).obj r').map h.op ≫
        (vertexCell Z r').app q =
      ((((gridPower Z).obj q).obj r).map h.op ≫ (vertexCell Z r).app q) ≫
        ((stepFamily Z ⦋0⦌).map f).app q :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((((gridPower Z).obj q).map f).naturality h.op).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (map_label_gridCellValue Z f _ _)).trans (Category.assoc _ _ _).symm)))

/-- A vertex of the cells of the rows, over all labels. -/
def rowsVertexFamily {p : Fin 2 → SimplexCategory} (h : pairIndex ⦋0⦌ ⦋0⦌ ⟶ rowLevels.obj p) :
    placeRowsFamily Z p ⟶ stepFamily Z ⦋0⦌ where
  app r := rowsVertex Z r h
  naturality _ _ f := NatTrans.ext (funext fun q ↦ map_label_vertexCell Z f q h)

/-- The vertex of the row of a point, over all labels. -/
abbrev pointTailFamily : placeRowsFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋0⦌ :=
  rowsVertexFamily Z (𝟙 _ ≫ Codiagonal.rowCollapse.app (sidePlace ⦋0⦌))

/-- The cells at a place and at its first column along a change of label. -/
abbrev legsLabel {r r' : SegalGamma} (f : r ⟶ r') (p : Fin 2 → SimplexCategory) :
    gridLegs Z r p ⟶ gridLegs Z r' p :=
  Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight ((evaluation _ _).map f)
      ((evaluation _ _).obj (op p))) ⊗ₘ
    Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight ((evaluation _ _).map f)
      ((evaluation _ _).obj (op (colLevels.obj p))))

/-- The paths of the cells are natural in the label. -/
theorem map_label_legsPath {r r' : SegalGamma} (f : r ⟶ r') (p : Fin 2 → SimplexCategory) :
    (gridDecalageFamily Z p).map f ≫ legsPath Z r' p =
      legsPath Z r p ≫ Functor.whiskerRight (legsLabel Z f p) (ihom Δ[1]) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let C := (gridPower Z).obj q
  let v : Index.mk r p ⟶ Index.mk r' p := (f, 𝟙 _)
  refine ((hoPullbackPaths (Codiagonal.decalageLeg C) (Codiagonal.unitLeg C)).naturality v).trans
    (congrArg (_ ≫ ·) (congrArg (ihom Δ[1]).map ?_))
  exact congrArg₂ MonoidalCategory.tensorHom (cellsAt_map_label C (𝟭 _) f p)
    (cellsAt_map_label C colLevels f p)

/-- The ends of a point are natural in the label. -/
theorem legsLabel_pointLegEnds {r r' : SegalGamma} (f : r ⟶ r') :
    legsLabel Z f _ ≫ pointLegEnds Z r' =
      pointLegEnds Z r ≫ (stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌).map f := by
  refine (CartesianMonoidalCategory.comp_lift _ _ _).trans ((congrArg₂ lift ?_ ?_).trans
    (CartesianMonoidalCategory.lift_map _ _ _ _).symm)
  · refine (CartesianMonoidalCategory.tensorHom_snd_assoc _ _ _).trans
      (Eq.trans (congrArg (snd _ _ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact NatTrans.ext (funext fun q ↦ map_label_vertexCell Z f q (headPlace ⦋0⦌))
  · refine (CartesianMonoidalCategory.tensorHom_fst_assoc _ _ _).trans
      (Eq.trans (congrArg (fst _ _ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact NatTrans.ext (funext fun q ↦ map_label_vertexCell Z f q (𝟙 _))

/-- The paths of a point, over all labels. -/
def pointPathFamily : gridDecalageFamily Z (sidePlace ⦋0⦌) ⟶
    pathFamily (stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌) where
  app r := legsPath Z r _ ≫ Functor.whiskerRight (pointLegEnds Z r) (ihom Δ[1])
  naturality r r' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_label_legsPath Z f _)).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact (Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight ·
      (ihom Δ[1])) (legsLabel_pointLegEnds Z f)).trans (Functor.whiskerRight_comp _ _ _))

/-- **The points at the units, natural in the label.** -/
def unitPointFamily : gridDecalageFamily Z (sidePlace ⦋0⦌) ⟶ unitResolvedFamily Z :=
  hoFamilyMk (pointValueFamily Z)
    (lift (headUnitFamily Z _) (placeProjFamily Z _ ≫ pointTailFamily Z))
    (pointPathFamily Z)
    (NatTrans.ext (funext fun r ↦ (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (whiskerRight_eval _ 0)).trans (pointValue_ends Z r).symm)))
    (NatTrans.ext (funext fun r ↦ (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (whiskerRight_eval _ 1)).trans (legsPath_end_pointLegEnds Z r))))

/-- An end of the vertical edges, over all labels. -/
def sideEndFamily (e : Fin 2) :
    gridDecalageFamily Z (sidePlace ⦋1⦌) ⟶ gridDecalageFamily Z (sidePlace ⦋0⦌) where
  app r := sideEnd Z r e
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    (((Codiagonal.decalage ((gridPower Z).obj q)).map f).naturality _).symm)

/-- **The squares at the units, natural in the label.** -/
def unitSquareFamily : chainsFamily (gridDecalageFamily Z (sidePlace ⦋1⦌)) ⟶
    unitResolvedFamily Z :=
  hoFamilyMk (squareFamily Z)
    (sndFamily _ ≫ lift (headUnitFamily Z _)
      (sideEndFamily Z 0 ≫ placeProjFamily Z _ ≫ pointTailFamily Z))
    (endPathFamily Z)
    (NatTrans.ext (funext fun r ↦ squarePath_start Z r))
    (NatTrans.ext (funext fun r ↦ squarePath_end Z r))

/-- The points with a path to the units, over all labels. -/
abbrev unitPinsFamily : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoFamily (𝟙 (stepFamily Z ⦋0⦌)) (fromLabelZero (stepFamily Z ⦋0⦌))

/-- The point of such a pin, over all labels. -/
abbrev unitPinPointFamily : unitPinsFamily Z ⟶ stepFamily Z ⦋0⦌ :=
  hoFamilyFst _ _

/-- The units with constant paths, over all labels. -/
def unitPinsLiftFamily :
    (Functor.const SegalGamma).obj ((stepFamily Z ⦋0⦌).obj (0 : ℕ)) ⟶ unitPinsFamily Z :=
  hoFamilyMk (fromLabelZero _) (𝟙 _) (fromLabelZero _ ≫ constPathFamily _)
    (by rw [Category.assoc, constPathFamily_eval])
    (by rw [Category.assoc, constPathFamily_eval, Category.comp_id, Category.id_comp])

/-- The steps with both ends pinned at the units, over all labels. -/
abbrev closedPinsFamily : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoFamily (hoFamilySnd (stepEndsFamily Z) (𝟙 _))
    (unitPinPointFamily Z ⊗ₘ unitPinPointFamily Z)

/-- Forgetting that the start is a unit, over all labels. -/
def unitToResolvedFamily : unitResolvedFamily Z ⟶ resolvedFamily (stepEndsFamily Z) :=
  hoFamilyMap (𝟙 _) (unitPairFamily Z) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl

/-- The units with constant paths lie over the units. -/
theorem unitPinsLiftFamily_point :
    unitPinsLiftFamily Z ≫ unitPinPointFamily Z = fromLabelZero (stepFamily Z ⦋0⦌) :=
  hoFamilyMk_fst _ _

/-- **A step at a unit with its strict end pinned, as a step with both ends pinned.** -/
def pinStartFamily : hoFamily (unitTailFamily Z) (unitPinPointFamily Z) ⟶ closedPinsFamily Z :=
  hoFamilyMk (hoFamilyFst _ _ ≫ unitToResolvedFamily Z)
    (lift (hoFamilyFst _ _ ≫ hoFamilySnd _ _ ≫ fst _ _ ≫ unitPinsLiftFamily Z)
      (hoFamilySnd _ _))
    (pairedPathsFamily
      ((hoFamilyFst _ _ ≫ hoFamilySnd _ _ ≫ fst _ _ ≫ fromLabelZero (stepFamily Z ⦋0⦌)) ≫
        constPathFamily _)
      (hoFamilyPaths (unitTailFamily Z) (unitPinPointFamily Z)))
    (by
      have h : unitToResolvedFamily Z ≫ hoFamilySnd (stepEndsFamily Z) (𝟙 _) =
          hoFamilySnd _ _ ≫ unitPairFamily Z :=
        NatTrans.ext (funext fun r ↦ unitToResolved_image Z r)
      rw [pairedPathsFamily_eval, Category.assoc, constPathFamily_eval, Category.comp_id,
        hoFamilyPaths_eval_zero, Category.assoc, h]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.tensorHom_snd, Category.comp_id])
    (by
      rw [pairedPathsFamily_eval, Category.assoc, constPathFamily_eval, Category.comp_id,
        hoFamilyPaths_eval_one, CartesianMonoidalCategory.lift_map]
      simp only [Category.assoc, unitPinsLiftFamily_point])

end FusionFieldTheory.CosliceTwo
