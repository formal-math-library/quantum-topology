/-
The values of families of shifted cells at the point, in the décalage of the functor of the model.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.DecalageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.FibreEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LegProjection
import Canon.FusionFieldTheory.Proofs.Powers.FamilyValue
import Canon.HigherCat.Cell

/-!
# Values at the point

The value of a family of shifted cells on the curve which stays at the point is a shifted cell at
the index of the point. When the first column is the unit it is, with constant paths, a point of
the décalage of the functor of the model. For the cells read from theories of curves in the
undercategory this is, up to homotopy, the value at the point followed by a weak equivalence.

## Main definitions

* `FusionFieldTheory.CircleValue.pointValue`: the value of a family at the point.
* `FusionFieldTheory.CircleValue.headedPoint`: a headed cell as a point of the décalage.
* `FusionFieldTheory.CircleValue.readPoint`: values at the point as cells at the point.
* `FusionFieldTheory.CircleValue.underPoint`: the décalage in that of the functor of the model.

## Main results

* `FusionFieldTheory.CircleValue.unit_map_pointCurveMap`: restrictions at a curve.
* `FusionFieldTheory.CircleValue.isHomotopic_pointValue_strictHom`: families of theories.
* `FusionFieldTheory.CircleValue.isHomotopic_headedPoint_underPoint`: **the comparison.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherBord CobordismLow
open HigherCat hiding cellIndex decalage
open CobordismLow.Local (Index IsTarget model vertexIndex)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (toModel)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead shiftTail cellsAt
  cellsMap decalage decalageMap decalageLeg unitLeg unitColumn joinIndex joinRestrict lineMap
  planeHom sideCell restrict isBelow_point ofPoint pointLevel rowLevels rowCollapse pointIndex)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The index of the point as that of one cell in no direction. -/
abbrev pointToCell : pointLevel ⟶ Index.mk 1 (cellIndex 0 0) :=
  vertexIndex 1 (planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) ≫ sideCell 1 0 0

instance : IsIso pointToCell :=
  ⟨vertexIndex 1 fun i ↦ match i with
    | 0 => (𝟙 ⦋0⦌ : _)
    | 1 => (𝟙 ⦋0⦌ : _),
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _)),
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _))⟩

/-- The operator of the curve which stays at the point. -/
abbrev pointCurveMap : objectIndex 1 ⟶ joinIndex.obj pointLevel :=
  lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ joinIndex.map (inv pointToCell)

/-- The curve which stays at the point. -/
abbrev pointCurve : (joinCurves.obj pointLevel) _⦋0⦌ :=
  (curves.map pointCurveMap).app (op ⦋0⦌) (framesPoint 1)

section Values

variable {C} {Z : Local.Diagram 2} {K L : SSet.{0}}

/-- The value of a family on the curve which stays at the point. -/
def pointValue (V : joinCurves ⋙ tensorRight K ⟶ Z) : K ⟶ Z.obj pointLevel :=
  lift (SSet.const pointCurve) (𝟙 K) ≫ V.app pointLevel

/-- Values are natural in the cells. -/
theorem pointValue_comp (V : joinCurves ⋙ tensorRight K ⟶ Z) {Z' : Local.Diagram 2} (t : Z ⟶ Z') :
    pointValue (V ≫ t) = pointValue V ≫ t.app pointLevel :=
  (Category.assoc _ _ _).symm

/-- Values are natural in the parameters. -/
theorem comp_pointValue (l : L ⟶ K) (V : joinCurves ⋙ tensorRight K ⟶ Z) :
    l ≫ pointValue V =
      pointValue (Functor.whiskerLeft joinCurves ((tensoringRight SSet.{0}).map l) ≫ V) := by
  change l ≫ lift _ _ ≫ _ = lift _ _ ≫ _ ◁ l ≫ _
  rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const,
    Category.comp_id]

/-- The value of a constant family. -/
theorem pointValue_proj (r : joinCurves ⟶ Z) :
    pointValue (Canon.mapSpace.proj joinCurves K ≫ r) =
      SSet.const ((r.app pointLevel).app (op ⦋0⦌) pointCurve) := by
  change lift _ _ ≫ fst _ _ ≫ _ = _
  rw [lift_fst_assoc, SSet.const_comp]

end Values

/-- The value at the point of the total simplicial space as a cell at the point. -/
def readPoint (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (Functor.uncurry.obj (Codiagonal.obj D)).obj (objectIndex 1) ⟶ (model D).obj pointLevel :=
  restrict D 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) ≫ (model D).map (sideCell 1 0 0) ≫
    (model D).map (inv pointToCell)

/-- The square at the point is read as the cell. -/
theorem ofPoint_readPoint (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    ofPoint D ≫ readPoint D =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app pointLevel := by
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)
  have h : ofPoint D ≫ restrict D 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) ≫
      (model D).map (sideCell 1 0 0) =
        (Functor.uncurry.obj D).map pointToCell ≫ u.app (Index.mk 1 (cellIndex 0 0)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Codiagonal.ofPoint_restrict D)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (u.naturality (sideCell 1 0 0)).symm).trans
        ((congrArg (· ≫ _) (CobordismLow.Local.uncurry_map_vertexIndex (C := D) 1 _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.app _)
            ((Functor.uncurry.obj D).map_comp _ _).symm))))))
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)))
  rw [Category.assoc, ← u.naturality, ← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id]
  exact (congrArg (· ≫ u.app _) ((Functor.uncurry.obj D).map_id _)).trans (Category.id_comp _)

/-- Extended restrictions read a curve over one label at its cell at the point. -/
theorem unit_map_pointCurveMap {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj D)) ⟶ model D}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal D) ≫ joinRestrict D) :
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))).app
        (objectIndex 1) ≫
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).map pointCurveMap ≫
        e.app pointLevel = readPoint D := by
  have hd : (Canon.InjectiveReplacement.unit _).app (joinIndex.obj pointLevel) ≫
      e.app pointLevel =
        (fromTotal D).app (joinIndex.obj pointLevel) ≫ (joinRestrict D).app pointLevel :=
    congrArg (fun t ↦ NatTrans.app t pointLevel) he
  have hj : (fromTotal D).app (objectIndex 1) ≫ (Codiagonal.diagram D).map pointCurveMap ≫
      (joinRestrict D).app pointLevel = readPoint D := by
    refine (Category.id_comp _).trans ?_
    refine (congrArg (· ≫ _) ((Codiagonal.diagram D).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((joinRestrict D).naturality (inv pointToCell))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Codiagonal.joinRestrict_degeneracy 1 0 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
        (SimplexCategory.isTerminalZero.hom_ext _ _) (SimplexCategory.isTerminalZero.hom_ext _ _)
        (isBelow_point _ _))).trans ?_)
    exact Category.assoc _ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Canon.InjectiveReplacement.unit _).naturality pointCurveMap).symm).trans ?_)
  rw [Category.assoc, hd, (fromTotal D).naturality_assoc pointCurveMap]
  exact hj

/-- **Families of theories at the point.** Up to homotopy the value at the point of the strict
values of a family of theories is its evaluation at the point, read as a cell. -/
theorem isHomotopic_pointValue_strictHom {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hD : IsTarget D) {K : SSet.{0}}
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj D)) ⟶ model D}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal D) ≫ joinRestrict D)
    (φ : K ⟶ coherentNat curves (Functor.uncurry.obj (Codiagonal.obj D))) :
    Canon.IsHomotopic (pointValue (Functor.whiskerLeft joinIndex (strictHom (familyTheory φ)) ≫ e))
      (φ ≫ coherentNat.evalAt (objectIndex 1) (framesPoint 1) ≫ readPoint D) := by
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))
  let R := Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))
  let θ := strictHom (familyTheory (F := curves) φ)
  have hv : pointValue (Functor.whiskerLeft joinIndex θ ≫ e) =
      (lift (SSet.const (framesPoint 1)) (𝟙 K) ≫ θ.app (objectIndex 1)) ≫
        R.map pointCurveMap ≫ e.app pointLevel := by
    have hl : (lift (SSet.const pointCurve) (𝟙 K) : K ⟶ joinCurves.obj pointLevel ⊗ K) =
        lift (SSet.const (framesPoint 1)) (𝟙 K) ≫ (curves.map pointCurveMap ▷ K) := by
      rw [lift_whiskerRight, SSet.const_comp]
    refine (congrArg (· ≫ _) hl).trans ?_
    rw [Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (θ.naturality pointCurveMap)).trans (Category.assoc _ _ _)
  have hread : u.app (objectIndex 1) ≫ R.map pointCurveMap ≫ e.app pointLevel = readPoint D :=
    unit_map_pointCurveMap he
  rw [hv, ← hread]
  exact (((isHomotopic_strictHom_familyTheory (G := Functor.uncurry.obj (Codiagonal.obj D))
    (fun x ↦ Codiagonal.kanComplex_obj hD x) φ (objectIndex 1) (framesPoint 1)).postcomp (R.map pointCurveMap ≫ e.app pointLevel)).trans
      (Canon.IsHomotopic.of_eq ((Category.assoc _ _ _).trans
        (congrArg (φ ≫ ·) (Category.assoc _ _ _)))))

/-- The maps of the functor of the model are those of the model. -/
theorem uncurry_curry_model_map {x y : Index 2} (f : x ⟶ y) :
    (Functor.uncurry.obj (Functor.curry.obj (model C))).map f = (model C).map f :=
  ((Category.comp_id _).symm.trans
    ((Functor.currying.counitIso.app (model C)).hom.naturality f)).trans (Category.id_comp _)

/-- The comparison with the model is the unit on cells. -/
theorem uncurry_map_toModel_app (x : Index 2) :
    (Functor.uncurry.map (toModel C)).app x =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app x := by
  simp

variable {C} (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- The unit in the functor of the model. -/
abbrev modelUnit : (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌ :=
  (((toModel C).app (0 : ℕ)).app (op pointIndex)).app (op ⦋0⦌) p

/-- The unit in the first column of the model is that of the functor of the model. -/
theorem unitVertices_app :
    (unitVertices C p).app pointLevel =
      SSet.const (modelUnit p) ≫ (unitColumn (Functor.curry.obj (model C))).app pointLevel := by
  change SSet.const p ≫ (unitColumn C).app pointLevel ≫
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app
      ((onLevels colLevels).obj pointLevel) = _
  rw [← uncurry_map_toModel_app]
  refine (congrArg (SSet.const p ≫ ·)
    ((Functor.uncurry.map (toModel C)).naturality _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  rw [SSet.const_comp]
  rfl

instance : IsIso ((cellsMap C rowCollapse).app pointLevel) := by
  have : IsIso (rowCollapse.app (Codiagonal.plane ⦋0⦌)) :=
    (isIso_pi_iff _).2 fun i ↦ by
      fin_cases i
      · exact inferInstanceAs (IsIso (𝟙 _))
      · exact ⟨⟨𝟙 _, SimplexCategory.isTerminalZero.hom_ext _ _,
          SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩
  have : IsIso ((NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op rowCollapse)).app pointLevel) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 _)),
      inferInstanceAs (IsIso (rowCollapse.app (Codiagonal.plane ⦋0⦌)).op)⟩
  exact inferInstanceAs (IsIso ((Functor.uncurry.obj C).map
    ((NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op rowCollapse)).app pointLevel)))

/-- A cell with first column at the unit, as a point of the décalage of the functor of the
model, with constant paths. -/
def headedPoint {K : SSet.{0}}
    (a : K ⟶ (cellsAt (Functor.curry.obj (model C)) shiftLevels).obj pointLevel)
    (h : a ≫ (headRestrict (model C)).app pointLevel =
      toUnit K ≫ (unitVertices C p).app pointLevel) :
    K ⟶ (Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel :=
  hoPullback.lift (a := a)
    (f := (decalageLeg (Functor.curry.obj (model C))).app pointLevel)
    (g := (unitLeg (Functor.curry.obj (model C))).app pointLevel)
    (b := lift ((a ≫ (cellsMap (Functor.curry.obj (model C)) shiftTail).app pointLevel) ≫
      inv ((cellsMap (Functor.curry.obj (model C)) rowCollapse).app pointLevel))
        (SSet.const (modelUnit p)))
    (by
      change a ≫ lift _ _ = lift _ _ ≫ (_ ⊗ₘ _)
      rw [comp_lift, lift_map, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine congrArg (lift _) ?_
      refine (congrArg (a ≫ ·) (uncurry_curry_model_map C _)).trans (h.trans ?_)
      rw [unitVertices_app, ← Category.assoc, SSet.comp_const])

/-- Headed points are natural in the parameters. -/
theorem comp_headedPoint {K L : SSet.{0}} (l : L ⟶ K)
    (a : K ⟶ (cellsAt (Functor.curry.obj (model C)) shiftLevels).obj pointLevel)
    (h : a ≫ (headRestrict (model C)).app pointLevel =
      toUnit K ≫ (unitVertices C p).app pointLevel) :
    l ≫ headedPoint p a h = headedPoint p (l ≫ a)
      (by rw [Category.assoc, h, ← Category.assoc, toUnit_unique (l ≫ toUnit K) (toUnit L)]) := by
  refine (hoPullback.comp_lift _ l).trans (hoPullback.lift_congr _ rfl ?_)
  rw [comp_lift, SSet.comp_const]
  simp only [Category.assoc]

variable (C) in
/-- The décalage in that of the functor of the model, at the point. -/
abbrev underPoint : (Functor.uncurry.obj (decalage C)).obj pointLevel ⟶
    (Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel :=
  (Functor.uncurry.map (decalageMap (toModel C))).app pointLevel

variable (C) in
/-- It is a weak equivalence. -/
theorem isWeakEquivalence_underPoint (hC : IsTarget C)
    (hC' : IsTarget (Functor.curry.obj (model C))) :
    HigherCat.IsWeakEquivalence (underPoint C) := by
  have hw : ∀ x, HigherCat.IsWeakEquivalence ((Functor.uncurry.map (toModel C)).app x) := fun x ↦
    (congrArg HigherCat.IsWeakEquivalence (uncurry_map_toModel_app C x)).mpr
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ x))
  have : ∀ x, SSet.KanComplex ((Functor.uncurry.obj C).obj x) := hC.kan
  have : ∀ x, SSet.KanComplex ((Functor.uncurry.obj (Functor.curry.obj (model C))).obj x) := hC'.kan
  have : ∀ x y, SSet.KanComplex
      ((Functor.uncurry.obj C).obj x ⊗ (Functor.uncurry.obj C).obj y) :=
    fun _ _ ↦ kanComplex_tensor _ _
  have : ∀ x y, SSet.KanComplex ((Functor.uncurry.obj (Functor.curry.obj (model C))).obj x ⊗
      (Functor.uncurry.obj (Functor.curry.obj (model C))).obj y) :=
    fun _ _ ↦ kanComplex_tensor _ _
  have := Codiagonal.kanComplex_cellsAt hC shiftLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC rowLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC (𝟭 _) pointLevel
  have := Codiagonal.kanComplex_cellsAt hC colLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' shiftLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' rowLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' (𝟭 _) pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' colLevels pointLevel
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op pointIndex)) :=
    hC.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex)) :=
    hC'.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex ((cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel) :=
    kanComplex_tensor ((cellsAt C (𝟭 _)).obj pointLevel) ((cellsAt C colLevels).obj pointLevel)
  have : SSet.KanComplex ((cellsAt C rowLevels ⊗ (Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op pointIndex))).obj pointLevel) :=
    kanComplex_tensor ((cellsAt C rowLevels).obj pointLevel)
      ((C.obj (0 : ℕ)).obj (op pointIndex))
  have : SSet.KanComplex ((cellsAt (Functor.curry.obj (model C)) (𝟭 _) ⊗
      cellsAt (Functor.curry.obj (model C)) colLevels).obj pointLevel) :=
    kanComplex_tensor ((cellsAt (Functor.curry.obj (model C)) (𝟭 _)).obj pointLevel)
      ((cellsAt (Functor.curry.obj (model C)) colLevels).obj pointLevel)
  have : SSet.KanComplex ((cellsAt (Functor.curry.obj (model C)) rowLevels ⊗
      (Functor.const (Index 2)).obj (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj
        (op pointIndex))).obj pointLevel) :=
    kanComplex_tensor ((cellsAt (Functor.curry.obj (model C)) rowLevels).obj pointLevel)
      (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex))
  have : ∀ x, SSet.KanComplex
      ((Functor.uncurry.obj C).obj x ⊗ (C.obj (0 : ℕ)).obj (op pointIndex)) :=
    fun _ ↦ kanComplex_tensor _ _
  have : ∀ x, SSet.KanComplex ((Functor.uncurry.obj (Functor.curry.obj (model C))).obj x ⊗
      ((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex)) :=
    fun _ ↦ kanComplex_tensor _ _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hw _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hw _)
      (Extension.isWeakEquivalence_toModel _ _))
    (isWeakEquivalence_tensorHom_of_kanComplex (hw _) (hw _))
    (congrArg (fun t ↦ NatTrans.app t pointLevel) (Codiagonal.decalageLeg_cellsOf (toModel C)))
    (congrArg (fun t ↦ NatTrans.app t pointLevel) (Codiagonal.unitLeg_cellsOf (toModel C)))

/-- **The comparison.** A map into shifted cells which is up to a path the shifted cell with its
path to the unit is, as headed points, the map of décalages. -/
theorem isHomotopic_headedPoint_underPoint (hC' : IsTarget (Functor.curry.obj (model C)))
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsHeadedUpToPath p g)
    (h : ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))).app pointLevel ≫
        g.app pointLevel) ≫ (headRestrict (model C)).app pointLevel =
      toUnit _ ≫ (unitVertices C p).app pointLevel) :
    Canon.IsHomotopic (headedPoint p _ h) (underPoint C) := by
  let C' := Functor.curry.obj (model C)
  let γ := (unitColumn C').app pointLevel
  let f := (cellsMap C' shiftHead).app pointLevel
  let pZ : (Functor.uncurry.obj (decalage C')).obj pointLevel ⟶ hoPullback f γ :=
    hoPullback.map (f := (decalageLeg C').app pointLevel) (g := (unitLeg C').app pointLevel)
      (𝟙 _) (snd _ _) (snd _ _) ((lift_snd _ _).trans (Category.id_comp _).symm)
      (tensorHom_snd _ _)
  have := Codiagonal.kanComplex_cellsAt hC' shiftLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' rowLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' (𝟭 _) pointLevel
  have := Codiagonal.kanComplex_cellsAt hC' colLevels pointLevel
  have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C'.obj (0 : ℕ)).obj (op pointIndex))).obj pointLevel) :=
    hC'.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex ((Functor.uncurry.obj (decalage C')).obj pointLevel) :=
    (Codiagonal.isTarget_decalage hC').kan pointLevel
  have : SSet.KanComplex (hoPullback f γ) := kanComplex_hoPullback _ _
  have hp : HigherCat.IsWeakEquivalence pZ :=
    isWeakEquivalence_hoPullback_map_snd_leg ((cellsMap C' shiftTail).app pointLevel) f γ
      (isWeakEquivalence_of_isIso ((cellsMap C' rowCollapse).app pointLevel))
  refine ((Bridge.isWeakEquivalence_iff _).2 hp).isHomotopic_of_postcomp ?_
  let Φ : headFibre C pointLevel ⟶ hoPullback f γ :=
    hoPullback.map (𝟙 _) (((toModel C).app (0 : ℕ)).app (op pointIndex)) (𝟙 _)
      (by
        rw [Category.comp_id, Category.id_comp]
        exact (uncurry_curry_model_map C _).symm)
      (by
        rw [Category.comp_id]
        change (unitColumn C).app pointLevel ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app
            ((onLevels colLevels).obj pointLevel) = _
        rw [← uncurry_map_toModel_app]
        exact (Functor.uncurry.map (toModel C)).naturality _)
  have hh : ((Canon.InjectiveReplacement.unit _ ≫ g).app pointLevel) ≫
      (headRestrict (model C)).app pointLevel =
      SSet.const p ≫ (unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels)
        (Canon.InjectiveReplacement.unit _)).app pointLevel :=
    h.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _)))
  refine (Canon.IsHomotopic.of_eq ?_).trans (((hg pointLevel hh).postcomp Φ).trans
    (Canon.IsHomotopic.of_eq ?_))
  · refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_
      (hoPullback.lift_map _ _ _ _ _ _).symm)
    refine hoPullback.lift_congr _ rfl ?_
    rw [lift_snd, SSet.const_comp]
  · let F := toModel C
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.map_comp
      ((Codiagonal.cellsOf F shiftLevels).app pointLevel)
      ((Codiagonal.pairOf (Codiagonal.cellsOf F rowLevels) (Codiagonal.unitOf F)).app pointLevel)
      ((Codiagonal.pairOf (Codiagonal.cellsOf F (𝟭 _))
        (Codiagonal.cellsOf F colLevels)).app pointLevel)
      (congrArg (fun t ↦ NatTrans.app t pointLevel) (Codiagonal.decalageLeg_cellsOf F))
      (congrArg (fun t ↦ NatTrans.app t pointLevel) (Codiagonal.unitLeg_cellsOf F))
      _ _ _ _ _).symm)
    congr 1

end FusionFieldTheory.CircleValue
