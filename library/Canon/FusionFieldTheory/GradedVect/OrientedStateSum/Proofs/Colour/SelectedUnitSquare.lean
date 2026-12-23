/-
The square of the slab at a selected point carries a unit.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CubeRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SlabUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredAdjunction
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredEdge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSigma

/-!
# The unit at the square of a selected point

Over the parameters of the trivial arc, the slab at a selected point is compared with a slab of
lowered squares of the lifts: the two have the same square and the same column, the second ends
at the long edge of the lowered cap, and its idle edge and the vertical part of the second short
edge are adjoint, being the lines of pushed squares with the classes of the unit followed by the
first half and of the second half. So the criterion for slabs gives a unit at the square of the
slab over the cap of the theory of curves.

## Main results

* `FusionFieldTheory.CosliceTwo.isEndSquare_toBase_baseToModel`: the strict line of the levels
  over the model.
* `FusionFieldTheory.Colour.isUnitSquare_selected`: **the unit at the square.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned mapSpace decalage pairIndex pairHom
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index IsTarget)
open FusionFieldTheory.Codiagonal (constantRows rowsUnit pairIndex)

noncomputable section


namespace FusionFieldTheory.CosliceTwo

set_option backward.isDefEq.respectTransparency false in
/-- The strict line of an extension by a constant first direction is a weak equivalence. -/
theorem isWeakEquivalence_strictLine_constantRows {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hB : IsSymmetricMonoidal B) (r : ℕ) (m : SimplexCategory) :
    IsWeakEquivalence ((strictLine (constantRows B) r).app (op m)) := by
  let C := constantRows B
  let x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
    ((r : SegalGamma), op (Codiagonal.lineFunctor.obj m))
  let d : Index 2 := Index.mk r (pairIndex ⦋0⦌ m)
  let v := Codiagonal.verticalHom m
  have hv : IsWeakEquivalence ((C.obj (r : SegalGamma)).map v.op) :=
    @isWeakEquivalence_of_isIso _ _ _ (by
      have := Codiagonal.isIso_lastEntry_map v (inferInstanceAs (IsIso (𝟙 m)))
      exact Functor.map_isIso (B.obj (r : SegalGamma)) (Codiagonal.lastEntry.map v).op)
  have hs : IsWeakEquivalence ((Codiagonal.ofSquaresDiagram C).app x) := by
    refine IsWeakEquivalence.of_comp_left (f := ((Codiagonal.squaresRowsIso B).hom.app
      (r : SegalGamma)).app x.2) (isWeakEquivalence_of_isIso _) ?_
    exact Codiagonal.isWeakEquivalence_rowsUnit hB _ _
  have hu : IsWeakEquivalence
      ((C.obj (r : SegalGamma)).map ((NatTrans.op verSlice).app (op m))) :=
    @isWeakEquivalence_of_isIso _ _ _ (by
      have : IsIso (verSlice.app m) := (isIso_pi_iff _).2 fun i ↦ by
        fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
      exact Functor.map_isIso _ (verSlice.app m).op)
  have e : (strictLine C r).app (op m) =
      (C.obj (r : SegalGamma)).map ((NatTrans.op verSlice).app (op m)) ≫
        CategoryStruct.comp (Y := (Codiagonal.squaresDiagram C).obj x)
          ((C.obj (r : SegalGamma)).map v.op) ((Codiagonal.ofSquaresDiagram C).app x) := by
    refine congrArg ((C.obj (r : SegalGamma)).map _ ≫ ·) ?_
    change CobordismLow.Local.levelMap C d ≫ Canon.mapSpace.precomp
      ((CobordismLow.Local.part (Codiagonal.triangle r m)).ι ≫
        CobordismLow.Local.corepMap (CobordismLow.Local.vertexIndex r v)) (model C) = _
    rw [Canon.mapSpace.precomp_comp, ← Category.assoc, CobordismLow.Local.levelMap_naturality,
      CobordismLow.Local.uncurry_map_vertexIndex, Category.assoc]
    rfl
  rw [e]
  exact hu.comp (hv.comp hs)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The strict line of the base family is a weak equivalence. -/
theorem isWeakEquivalence_strictLine_baseFamily (hC : IsTarget C) (r : ℕ)
    (n : SimplexCategoryᵒᵖ) (m : SimplexCategory) :
    IsWeakEquivalence ((strictLine ((baseFamily C).obj n) r).app (op m)) := by
  let α := (columnsStage C).app n
  have hα : ∀ d : Index 2,
      IsWeakEquivalence ((Functor.uncurry.map (rowsFunctor.map α)).app d) := fun d ↦
    Codiagonal.isWeakEquivalence_baseUnit (isSymmetricMonoidal_rowsAt hC _) d.1 _
  have hcols := isSymmetricMonoidal_columnsAt hC n
  refine IsWeakEquivalence.of_comp_left (f := ((rowsFunctor.map α).app (r : SegalGamma)).app
    (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj m))) ?_ ?_
  · exact Codiagonal.isWeakEquivalence_baseUnit (isSymmetricMonoidal_rowsAt hC _) _ _
  · refine (congrArg IsWeakEquivalence (strictLine_naturality (rowsFunctor.map α) r m)).mpr ?_
    exact (isWeakEquivalence_strictLine_constantRows hcols r m).comp
      (isWeakEquivalence_diagramMap (rowsFunctor.map α) hα
        (fun d ↦ (Codiagonal.isTarget_constantRows hcols).kan d)
        (fun d ↦ kanComplex_baseColumns hC n d.1 _) _)

variable (Z : Canon.GammaSpace.{0} 3)

/-- The evaluation of the rows of the grids is invertible. -/
theorem isIso_gridEvalAt (q : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) : IsIso (gridEvalAt Z q m a) := by
  rw [← rowEval_colLevels]
  have : IsIso (evalToStep q.unop a.unop) := (isIso_pi_iff _).2 fun i ↦ by
    fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
  have hp : IsIso (placeMap m (evalToStep q.unop a.unop)) :=
    (isIso_prod_iff (f := placeMap m (evalToStep q.unop a.unop))).2
      ⟨inferInstanceAs (IsIso (𝟙 _)), inferInstanceAs (IsIso (evalToStep q.unop a.unop).op)⟩
  exact IsIso.comp_isIso' (isIso_rowEval Z (Codiagonal.colLevels.op.obj q) m a)
    (@Functor.map_isIso _ _ _ _ _ _ Z _ hp)

/-- The strict bases are the base family. -/
theorem isIso_baseLevelsMap : IsIso (baseLevelsMap Z) := by
  have : IsIso (gridEval Z) := by
    have : ∀ q, IsIso ((gridEval Z).app q) := fun q ↦ by
      have : ∀ m, IsIso (((gridEval Z).app q).app m) := fun m ↦ by
        have : ∀ a, IsIso ((((gridEval Z).app q).app m).app a) := fun a ↦ isIso_gridEvalAt Z q m a
        exact NatIso.isIso_of_isIso_app _
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (baseEval Z) := by
    exact Functor.map_isIso ((Functor.whiskeringRight _ _ _).obj
      (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor)) (gridEval Z)
  have : ∀ n, IsIso ((baseRelabel (firstTwo.obj Z)).app n) := fun n ↦ by
    have : ∀ r, IsIso (((baseRelabel (firstTwo.obj Z)).app n).app r) := fun r ↦ by
      have : ∀ q, IsIso ((((baseRelabel (firstTwo.obj Z)).app n).app r).app q) := fun q ↦
        inferInstanceAs (IsIso (𝟙 _))
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (baseRelabel (firstTwo.obj Z)) := NatIso.isIso_of_isIso_app _
  exact IsIso.comp_isIso' (Functor.map_isIso (flipFunctor _ _ _) (byLength.map (baseEval Z)))
    inferInstance

variable {Z} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (r : doubleBase (firstTwo.obj Z) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1)))

/-- The cells of the strict bases, read in the model through a map of the base. -/
abbrev baseToModel : lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⟶
    diagramCells (model (D ⋙ truncation 2 1)) :=
  lineMap (baseLevelsMap Z) _ 1 ≫ strictTotal (baseFamily (firstTwo.obj Z)) 1 ≫
    Bridge.cellsMap 1 (r.app ((1 : ℕ) : SegalGamma))

/-- A map of families which factors, read on the strict lines in the total spaces. -/
theorem strictTotal_familyMap {T U V : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (α : T ⟶ U) (β : U ⟶ V) {γ : T ⟶ V} (hγ : γ = α ≫ β)
    {G : familyObj T ⟶ familyObj V}
    (hG : G = Functor.curry.map
      (X := entries ⋙ Functor.uncurry.obj (T ⋙ diagramFunctor))
      (Y := entries ⋙ Functor.uncurry.obj (V ⋙ diagramFunctor))
      (Functor.whiskerLeft entries (Functor.uncurry.map (Functor.whiskerRight γ diagramFunctor))))
    {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : familyObj V ⟶ W) (m : ℕ) :
    lineMap α (m : SegalGamma) 1 ≫ lineMap β (m : SegalGamma) 1 ≫ strictTotal V m ≫
        Bridge.cellsMap 1 (F.app (m : SegalGamma)) =
      strictTotal T m ≫ Bridge.cellsMap 1 ((G ≫ F).app (m : SegalGamma)) := by
  subst hγ hG
  refine NatTrans.ext (funext fun n ↦ NatTrans.ext (funext fun k ↦ ?_))
  have h := strictLine_naturality ((α ≫ β).app n) m k.unop
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans h)).trans (Category.assoc _ _ _)))

/-- Over the base the strict line of the levels is read in the model through the projection. -/
theorem lineMap_toBase_baseToModel :
    lineMap (toBase Z) _ 1 ≫ baseToModel r =
      strictTotal (levels Z) 1 ≫
        Bridge.cellsMap 1 ((forget Z ≫ r).app ((1 : ℕ) : SegalGamma)) :=
  strictTotal_familyMap (toBase Z) (baseLevelsMap Z) (levelsBase_eq Z)
    (G := forget Z) (forget.eq_1 Z) r 1

variable {Φ : D ⟶ Bridge.ofGammaSpace Z}

/-- A retraction of the base to the model is a levelwise weak equivalence. -/
theorem isWeakEquivalence_baseRetraction_app
    (hT : IsTarget (firstTwo.obj Z))
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj Z) ≫ r =
      Extension.modelUnit (D ⋙ truncation 2 1)) (m : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((r.app (m : SegalGamma)).app k) := by
  have h := Extension.isWeakEquivalence_modelUnit (D ⋙ truncation 2 1) (m : SegalGamma) k
  rw [← hr] at h
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_doubleUnit hT m k) ?_
  exact IsWeakEquivalence.of_comp_left (hΦ (m : SegalGamma) _) h

set_option backward.isDefEq.respectTransparency false in
/-- The strict bases are weakly equivalent to the cells of the model. -/
theorem isWeakEquivalence_baseToModel_app
    (hT : IsTarget (firstTwo.obj Z))
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj Z) ≫ r =
      Extension.modelUnit (D ⋙ truncation 2 1)) (n k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((baseToModel r).app n).app k) := by
  have := isIso_baseLevelsMap Z
  have : IsIso (baseLevelsMap Z) := isIso_baseLevelsMap Z
  have hb : IsWeakEquivalence ((((baseLevelsMap Z).app n).app ((1 : ℕ) : SegalGamma)).app
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj k.unop))) :=
    isWeakEquivalence_of_isIso _
  exact hb.comp ((isWeakEquivalence_strictLine_baseFamily hT 1 n k.unop).comp
    (isWeakEquivalence_baseRetraction_app r hT hΦ hr 1 _))

/-- A square at the end of the boxes stays cartesian after a levelwise weak equivalence. -/
theorem isEndSquare_comp {Y Y' Y₁ : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y')
    (ψ : Y' ⟶ Y₁) {a : SimplexCategoryᵒᵖ}
    (hψ : ∀ k, IsWeakEquivalence ((ψ.app a).app k))
    (h : IsHomotopyPullback ((Y.obj a).δ (n := 0) 0) ((φ.app a).app (op ⦋1⦌))
      ((φ.app a).app (op ⦋0⦌)) ((Y'.obj a).δ (n := 0) 0)) :
    Colour.IsEndSquare (φ ≫ ψ) a :=
  (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (hψ (op ⦋1⦌)) (hψ (op ⦋0⦌))
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    (Category.id_comp _).symm ((ψ.app a).naturality (SimplexCategory.δ (0 : Fin 2)).op)
    h.w (((φ ≫ ψ).app a).naturality (SimplexCategory.δ (0 : Fin 2)).op)).1 h

/-- The strict line of the levels moves over the model along the end of the height. -/
theorem isEndSquare_toBase_baseToModel {r : doubleBase (firstTwo.obj Z) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1))}
    (hT : IsTarget (firstTwo.obj Z))
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K))
    (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj Z) ≫ r =
      Extension.modelUnit (D ⋙ truncation 2 1)) {a : SimplexCategoryᵒᵖ}
    (h : IsStrictLineSquare (toBase Z) ((1 : ℕ) : SegalGamma) 1 a) :
    Colour.IsEndSquare (lineMap (toBase Z) _ 1 ≫ baseToModel r) a :=
  isEndSquare_comp _ _ (isWeakEquivalence_baseToModel_app r hT hΦ hr a) h

end FusionFieldTheory.CosliceTwo

namespace FusionFieldTheory.Colour

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism Bundle
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (model toPoint)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismGeneral.Values (planeVertex planeCapBoundary)
open HigherCat.NUpleSimplicialSpace (truncation)
open TensorCat
open FusionFieldTheory.Codiagonal (lifts proj CubeCells readCell shiftTail)
open FusionFieldTheory.CircleValue (arcCurve)
open FusionFieldTheory.Extension (modelUnit modelHom cutsAt)
open SimplexCategory (σ δ const)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory


set_option backward.isDefEq.respectTransparency false

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g pt ω T pp L h₁ h₂ c)

/-- Points of a diagram are known by their images in its model. -/
theorem unit_app_injective {F : Local.Index 2 ⥤ SSet.{0}} (d : Local.Index 2) :
    Function.Injective (((Canon.InjectiveReplacement.unit F).app d).app (op ⦋0⦌)) :=
  Function.LeftInverse.injective (g := (Canon.InjectiveReplacement.counit F d).app (op ⦋0⦌))
    fun y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.InjectiveReplacement.unit_counit F d) (op ⦋0⦌)) y

/-- Values of a family along maps of parameters, when its image is constant. -/
theorem app_vertex_of_comp_eq_const {X' X Y W : SSet.{0}} (l : X' ⟶ X) {f : X ⟶ Y} {h : Y ⟶ W}
    {b : W _⦋0⦌} (e : f ≫ h = SSet.const b) (x : X' _⦋0⦌) :
    h.app (op ⦋0⦌) ((l ≫ f).app (op ⦋0⦌) x) = b :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (l.app (op ⦋0⦌) x)).trans
    (SSet.const_app_vertex b _)

/-- The strict map of the theory of a natural map into the cobar construction. -/
theorem strictHom_inv_ofHom {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (f : F ⟶ Canon.InjectiveReplacement.obj G) :
    strictHom ((Bridge.coherentNatIso F G).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom f)) = f :=
  Canon.mapSpace.ofHom_injective ((ofHom_strictHom _).trans
    (Iso.inv_hom_id_app_apply (Bridge.coherentNatIso F G) _ _))

/-- The top of a cap of a theory of curves over pushed curves lies over the pushed top. -/
theorem mapPoint_boundaryTop {L₁ C' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (Ψ : L₁ ⟶ C') (ψ : model B ⟶ Functor.uncurry.obj C')
    {w : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj L₁)) _⦋0⦌}
    {φ₀ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ model B}
    (hw : strictHom w ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ) =
      φ₀ ≫ ψ ≫ Canon.InjectiveReplacement.unit _)
    {v₀ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj B)) _⦋0⦌}
    (hv₀ : strictHom v₀ = φ₀)
    (s : directionSimplices _⦋0⦌) {g₀ : planeRegular.toDiagram ⟶ model B}
    (hcut₀ : planeInclusion ≫ g₀ =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom v₀)
    {g₁ : planeRegular.toDiagram ⟶ model L₁}
    (hcut₁ : planeInclusion ≫ g₁ =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom w)
    (z : levelPoint ((L₁.obj ((1 : ℕ) : SegalGamma)).cells 1) 2)
    (hz : boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model L₁)).app (op ⦋0⦌)
        (mapSpace.ofHom g₁)) =
      mapPoint (Bridge.cellsMap 1 ((Extension.toModel L₁).app ((1 : ℕ) : SegalGamma))) z)
    (z₀ : levelPoint (diagramCells (model B)) 2)
    (hz₀ : z₀ = boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model B)).app (op ⦋0⦌)
        (mapSpace.ofHom g₀))) :
    mapPoint (Bridge.cellsMap 1 (Ψ.app ((1 : ℕ) : SegalGamma))) z =
      mapPoint (diagramCellsMap ψ) z₀ := by
  subst hv₀
  rw [boundaryTop_eq_topArcs hcut₀] at hz₀
  rw [boundaryTop_eq_topArcs hcut₁] at hz
  let d := Local.Index.mk 1 (cellIndex 2 0)
  subst hz₀
  refine unit_app_injective (F := Functor.uncurry.obj C') d ?_
  refine (Canon.InjectiveReplacement.map_unit_apply (Functor.uncurry.map Ψ) d z).symm.trans ?_
  refine (congrArg (((Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)).app d).app
    (op ⦋0⦌)) hz.symm).trans ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hw d) (op ⦋0⦌))
    (topArcs s)
  exact h

/-- A constant square read in full, as the image of a square of a family. -/
theorem imageAt_totalCellAt_readCell
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : CosliceTwo.familyObj T ⟶ C') (α : C ⟶ C')
    (x : ((Functor.uncurry.obj C).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌)
    (y : (Δ[0] : SSet.{0}) ⟶ ((CosliceTwo.familyObj T).obj ((1 : ℕ) : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)))
    (h : y ≫ (Ψ.app ((1 : ℕ) : SegalGamma)).app (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)) =
      readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (SSet.const x) ≫
        (α.app ((1 : ℕ) : SegalGamma)).app (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)))
    (t : (Δ[0] : SSet.{0}) _⦋0⦌) :
    imageAt (Bridge.cellsMap 1 (Ψ.app ((1 : ℕ) : SegalGamma)))
        (totalCellAt (T := T) (r := 1) (n := 1) (b := 1) y t) =
      ((Functor.uncurry.map α).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) x := by
  let F := (CosliceTwo.familyObj T).obj ((1 : ℕ) : SegalGamma)
  let p := (pairCell 1 1).op
  have hid : F.map p = 𝟙 (F.obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))) := F.map_id _
  have he : pairCell 1 1 ≫ Codiagonal.toCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) =
      𝟙 (cellIndex 1 1) := by
    funext i
    fin_cases i
    · exact Category.id_comp (𝟙 ⦋1⦌)
    · exact Category.id_comp (𝟙 ⦋1⦌)
  have key : y ≫ F.map p ≫ (Ψ.app ((1 : ℕ) : SegalGamma)).app (op (cellIndex 1 1)) =
      SSet.const x ≫ (Functor.uncurry.map α).app (Local.Index.mk 1 (cellIndex 1 1)) := by
    rw [(Ψ.app ((1 : ℕ) : SegalGamma)).naturality p, reassoc_of% h, Codiagonal.readCell,
      Category.assoc, ← (α.app ((1 : ℕ) : SegalGamma)).naturality p, Local.uncurry_map_vertexIndex,
      ← Category.assoc (((C.obj (1 : ℕ))).map _), ← Functor.map_comp, ← op_comp, he, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [reassoc_of% hid] at key
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) t).trans
    (congrArg (((Functor.uncurry.map α).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌))
      (SSet.const_app_vertex x t))

-- The hypotheses and the clauses of the classes are long types.
set_option maxHeartbeats 800000 in
/-- **The square of the slab at a selected point carries a unit.** -/
theorem isUnitSquare_selected
    {Fc : Set (Dualizable.EdgeClasses A)}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
    (hd : HasDuals D)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
      (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell pt 0 0)) :
    ∀ (GZ : Canon.GammaSpace.{0} 3) (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace)
      (hZ' : Canon.IsInjectivelyFibrant GZ) (Φ : D ⟶ Bridge.ofGammaSpace GZ)
      (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
        Functor.curry.obj (model (D ⋙ truncation 2 1)))
      (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)),
      (∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K)) →
      Functor.whiskerRight Φ (truncation 2 1) ≫
        CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r =
          modelUnit (D ⋙ truncation 2 1) →
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
        Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)) →
      ∀ (T₀ : SSet.{0}) (l : T₀ ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
        (t₀ : T₀ _⦋0⦌), l.app (op ⦋0⦌) t₀ = S.lifting.base →
        (let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
          let Tm := Extension.targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
            (isSymmetricMonoidalComplete_modelPower T₀ hC) (Functor.curry.map
              (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (MonoidalClosed.pre l))) oneLabel
          Tm.map₂ (Φ.map₂ (Extension.idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) =
            Tm.map₂ (Φ.map₂ S.squareCell ≫ S.arcBase)) →
        ∀ c₀ : CubeCells (CosliceTwo.firstTwo.obj GZ) 1 T₀,
          let κ := (arcCurve (𝟙 CircleValue.curves)).app (op ⦋0⦌)
            (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))
          c₀.point = CircleValue.exactPoint ρ pp →
          c₀.column = readCell (q := Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (SSet.const
            ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (pinPoint (pointCell pt 0 0))))) →
          c₀.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj (1 : ℕ)).map
              (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
            readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
              (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) S.square))) →
          c₀.endEdge 0 = S.lifting.exactValue l ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
            (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) →
          c₀.endEdge 1 = S.lifting.exactValue l ρ κ →
          ∀ (point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))
            (g₂ : planeRegular.toDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))),
            Functor.whiskerRight emptyCurves.ι (tensorRight T₀) ≫
                strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ)) =
              Canon.mapSpace.proj _ T₀ ≫ toPoint emptyCurves.toDiagram ≫ point →
            emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ point →
            planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
              strictHom ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀) →
            regularFields ≫ g₂ =
              forgetColour ≫ strictHom ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀) →
            IsUnitSquare
              (isSegalSpace_cells_row (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
                (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')) (1 : ℕ))
              (isSegalSpace_cells_column (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
                (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')) (1 : ℕ))
              ((CosliceTwo.cubeSquare c₀ ≫
                modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌) t₀)
              (boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
                (model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))).app (op ⦋0⦌)
                  (mapSpace.ofHom g₂))) := by
  intro GZ hZ hZ' Φ r ρ hΦ hr hρ T₀ l t₀ hl₀ hT c₀ κ hp hcol hx h₀ h₁ point g₂ hW he hcut₂ hreg₂
  let l₁ : Δ[0] ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u) := SSet.const S.lifting.base
  let j : Δ[0] ⟶ T₀ := SSet.const t₀
  let u₂ := S.lifting.topValue l₁ ρ planeVertex
  have hjl : j ≫ l = l₁ := (SSet.const_comp _ _).trans (congrArg SSet.const hl₀)
  obtain ⟨c, hcc, hccol, -, hend, hsq⟩ := CosliceTwo.exists_cubeCells_comp c₀ j
  have hv : ∀ y, j ≫ S.lifting.exactValue l ρ y = S.lifting.exactValue l₁ ρ y := fun y ↦
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hjl)
  obtain ⟨x, p, hxu, hp₀, hp₂, e₀, e₁⟩ := S.lifting.exists_topValue_sides l₁ ρ hu planeVertex (c := c)
    ((hend 0).trans ((congrArg (j ≫ ·) h₀).trans (hv _)))
    ((hend 1).trans ((congrArg (j ≫ ·) h₁).trans (hv _)))
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hT₂ : CobordismLow.Local.IsTarget (CosliceTwo.firstTwo.obj GZ) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have hdZ : HasDuals (Bridge.ofGammaSpace GZ) := hasDuals_of_isWeakEquivalence (by norm_num) hD₃
    (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ) Φ hΦ hd
  let v₁ := u₂ ≫ (Codiagonal.total (Codiagonal.decalage (CosliceTwo.firstTwo.obj GZ)) 1).map (SimplexCategory.δ (0 : Fin 3)).op ≫
      Codiagonal.splitEdge 1 (Codiagonal.decalage (CosliceTwo.firstTwo.obj GZ)) ≫
        (Codiagonal.total (Codiagonal.decalage (CosliceTwo.firstTwo.obj GZ)) 1).map (SimplexCategory.δ (0 : Fin 3)).op
  have hlev := CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ'
  have hML := Local.isSymmetricMonoidalComplete_curry_model hlev
  have hcut₂' : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom ((l₁ ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) :=
    hcut₂.trans (congrArg
      (fun v ↦ Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom v)
      ((congrArg ((selectedCurves S.lifting ρ).app (op ⦋0⦌))
          (hl₀.trans (SSet.const_app_vertex S.lifting.base (SSet.yonedaEquiv (𝟙 Δ[0]))).symm))))
  have htop := S.lifting.boundaryTop_topValue l₁ ρ (CosliceTwo.levels GZ) (CosliceTwo.firstRow GZ)
    planeVertex (SSet.yonedaEquiv (𝟙 Δ[0])) (g₂ := g₂) hcut₂'
  have hS : IsUnitSquare (isSegalSpace_cells_row hM ((1 : ℕ) : SegalGamma))
      (isSegalSpace_cells_column hM ((1 : ℕ) : SegalGamma))
      (imageAt (pinnedι _) S.square) (mapPoint (pinnedι _) L) := by
    obtain ⟨φ, hφ, hcell⟩ := S.cell_unit
    exact ⟨L, _, S.square, S.cell, a, b, f₁, f₂, _, _, φ, S.adjU, rfl, rfl, S.cell_arrow,
      inferInstance, inferInstance, hφ, hcell⟩
  let ψ : model (D ⋙ truncation 2 1) ⟶
      Functor.uncurry.obj (Functor.curry.obj (model (D ⋙ truncation 2 1))) :=
    ρ ≫ Functor.uncurry.map (CosliceTwo.doubleUnit _ ≫ r)
  let φc := Bridge.cellsMap 1 ((CosliceTwo.forget GZ ≫ r).app ((1 : ℕ) : SegalGamma))
  have ec : c.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj ((1 : ℕ) : SegalGamma)).map
      (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
      readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
        (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) S.square))) := by
    rw [hcc, Category.assoc, hx]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))
  have hunit' : IsUnitSquare (isSegalSpace_cells_row hM ((1 : ℕ) : SegalGamma))
      (isSegalSpace_cells_column hM ((1 : ℕ) : SegalGamma))
      (imageAt φc (totalCellAt (T := CosliceTwo.levels GZ) (r := 1) (n := 1) (b := 1)
        (by with_reducible exact CosliceTwo.cubeSquare c) (SSet.yonedaEquiv (𝟙 Δ[0]))))
      (mapPoint φc (totalPointAt (T := CosliceTwo.levels GZ) (r := 1) (n := 2)
        (by with_reducible exact u₂ ≫ CosliceTwo.rowMap (CosliceTwo.levels GZ) 1 (CosliceTwo.firstRow GZ) ⦋2⦌)
        (SSet.yonedaEquiv (𝟙 Δ[0])))) := by
    refine (congrArg₂ (IsUnitSquare _ _) ?_ ?_).mpr (hS.map (diagramCellsMap ψ) _ _)
    · have e := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (r.app ((1 : ℕ) : SegalGamma)).app
        (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))) (CosliceTwo.cubeSquare_forget c)).trans
          ((Category.assoc _ _ _).trans (congrArg (· ≫ _) ec)))
      exact imageAt_totalCellAt_readCell (CosliceTwo.forget GZ ≫ r) (CosliceTwo.doubleUnit _ ≫ r) _
        _ e _
    · let w := (l₁ ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))
      have hi := levelsCurves_image ρ S.lifting.joinCells S.lifting.joinCells_head
        S.lifting.joinCells_tail r
      have hw : strictHom w ≫ Canon.InjectiveReplacement.map
            (Functor.uncurry.map (CosliceTwo.forget GZ ≫ r)) =
          strictHom u ≫ ψ ≫ Canon.InjectiveReplacement.unit _ := by
        refine (strictHom_postcomp _ w).symm.trans ?_
        refine (congrArg strictHom
          (app_vertex_of_comp_eq_const l₁ hi (SSet.yonedaEquiv (𝟙 Δ[0])))).trans ?_
        exact (strictHom_inv_ofHom _).trans (congrArg (strictHom u ≫ ·)
          (Category.assoc ρ _ _).symm)
      exact mapPoint_boundaryTop (CosliceTwo.forget GZ ≫ r) ψ hw rfl planeVertex hcut hcut₂' _ htop
        _ hL
  obtain ⟨e, Fa, F₁, R₁, w, cf, cg, m, heq, hFa, hVf, hVg, hcf, hcg⟩ :=
    S.exists_shortArcs_headPin hcut hL hLp
  obtain ⟨E', J, k₀, k, hs, ht, hs', ht', Θ, τ, c', hk₀c, hbox, hk₀, hk, hccube, hctri, hcpoint,
      hΘsq, hΘrow, hΘ1, hτ0, hτ1, hτ2⟩ :=
    S.exists_loweredClasses hι hcut hL ρ w cf cg (mapPoint_pinnedι_pinPoint _) hVf hVg
  have hcube' : c'.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj ((1 : ℕ) : SegalGamma)).map
      (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
      c.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op := by
    refine Eq.trans ?_ ec.symm
    rw [hccube]
    refine (Codiagonal.readCell_comp (δ (0 : Fin 3)) (𝟙 ⦋1⦌) (q' := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)
      (f' := 𝟙 ⦋1⦌) (g' := 𝟙 ⦋1⦌) (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)) ?_ (by rfl)
        _).trans (congrArg (readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) _ _)
          (LiftFamily.pushCell_map ρ _ _ ?_))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
    · exact (Extension.rowAt_id _).trans hΘsq
  have hcolumn' : c'.column = c.column := by
    let q₂ := Codiagonal.pairIndex ⦋0⦌ ⦋2⦌
    let v : Codiagonal.pairIndex ⦋0⦌ ⦋0⦌ ⟶ q₂ :=
      Codiagonal.pairHom (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋2⦌ 0)
    let G := (CosliceTwo.firstTwo.obj GZ).obj ((1 : ℕ) : SegalGamma)
    have hvert : G.map (Codiagonal.rowCollapse.app q₂).op ≫ G.map v.op = 𝟙 _ := by
      rw [← G.map_comp, ← op_comp, show v ≫ Codiagonal.rowCollapse.app q₂ = 𝟙 _ from
        funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _, op_id]
      exact G.map_id _
    refine Eq.trans ?_ (hccol.trans ((congrArg (j ≫ ·) hcol).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))))).symm
    have e := congrArg (· ≫ G.map v.op) c'.triangle_tail
    refine ((Category.comp_id _).symm.trans ((congrArg (c'.column ≫ ·) hvert.symm).trans
      (Category.assoc _ _ _).symm)).trans (e.symm.trans ?_)
    rw [hctri, Category.assoc, ← G.map_comp, ← op_comp]
    refine (Codiagonal.readCell_comp (δ (0 : Fin 2)) (const ⦋0⦌ ⦋2⦌ 0)
      (q' := Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (f' := 𝟙 ⦋0⦌) (g' := 𝟙 ⦋0⦌)
      (v ≫ shiftTail.app q₂) ?_ ?_ _).trans
        (congrArg (readCell (q := Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) _ _)
          (LiftFamily.pushCell_map ρ _ _ ?_))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
    · have hv₁ : const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ δ (1 : Fin 3) = const ⦋0⦌ ⦋2⦌ 0 := by decide
      have hc₁ : (δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) = const ⦋0⦌ ⦋1⦌ 1 := by decide
      rw [hc₁]
      refine (columnAt_rowAt (const ⦋0⦌ ⦋2⦌ 0) 1 τ).symm.trans ?_
      rw [← hv₁]
      refine (congrArg (columnAt 1) ((Extension.rowAt_rowAt _ _ τ).symm.trans
        (congrArg (rowAt _) hτ1))).trans ?_
      refine (columnAt_rowAt _ 1 _).trans ((congrArg (rowAt _) ((columnAt_imageAt _ 1 k₀).trans
        (congrArg (imageAt _) (hk₀c 1)))).trans ?_)
      refine (rowAt_imageAt _ _ _).trans (congrArg (imageAt _) ?_)
      exact (Extension.rowAt_degenerateColumn _ _).trans (Extension.degenerateColumn_zero _)
  have he₁' : c'.endEdge 1 = u₂ ≫ Codiagonal.lowerTriangle 1 _ ≫
      (Codiagonal.total (Codiagonal.decalage (CosliceTwo.firstTwo.obj GZ)) 1).map (δ (1 : Fin 3)).op := by
    refine S.lifting.endEdge_eq_lowerTriangle l₁ ρ c' (CircleValue.topTriangle planeVertex) ?_ ?_
      hcpoint
    · rw [hccube]
      refine (Codiagonal.readCell_comp (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ 1)
        (q' := Codiagonal.shiftLevels.obj (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌)) (f' := 𝟙 ⦋2⦌)
          (g' := 𝟙 ⦋0⦌) _ ?_ (by rfl) _).trans ((congrArg (readCell _ _) hΘ1).trans ?_)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
      refine (congrArg (fun y ↦ readCell (q := Codiagonal.shiftLevels.obj
        (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌)) (𝟙 ⦋2⦌) (𝟙 ⦋0⦌) (S.lifting.pushedBox l₁ ρ 1 0 y))
          (Extension.cutsAt_cutsAt _ _ _)).trans ?_
      exact S.lifting.readCell_pushedBox l₁ ρ 1 0 _ _ _ _ (by decide) (by decide) _
    · rw [hctri]
      refine (Codiagonal.readCell_comp (𝟙 ⦋1⦌) (CubeCells.endSideFace 1)
        (q' := Codiagonal.shiftLevels.obj (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (f' := 𝟙 ⦋1⦌)
          (g' := 𝟙 ⦋1⦌) _ ?_ (by rfl) _).trans ((congrArg (readCell _ _) hτ0).trans ?_)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by revert k; decide))
      refine (congrArg (fun y ↦ readCell (q := Codiagonal.shiftLevels.obj
        (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (S.lifting.pushedBox l₁ ρ 0 1 y))
          (Extension.cutsAt_id _).symm).trans ?_
      exact S.lifting.readCell_pushedBox l₁ ρ 0 1 _ _ _ _ (by decide) (by decide) _
  have hX : IsCompleteNFoldSegal ((Bridge.ofGammaSpace GZ).obj oneLabel) :=
    (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).2 oneLabel
  have hend₂ : endOf f₂.edge = pinPoint (pointCell pt 0 0) :=
    (congrArg _ h₂).trans ((IsPinned.levelMap_edge_vertex L (by decide : (1 : Fin 3) ≤ 2)).2.trans
      (hLp 1))
  obtain ⟨hor₀, ver₀⟩ := LiftFamily.endEdge_zero_sides ρ hccube hctri hτ1 hΘrow hs
  obtain ⟨hor, ver⟩ := S.lifting.split_sides l₁ ρ (CircleValue.topTriangle planeVertex)
  have hA₀ := nonempty_adjunction_of_pushed ρ hZ hZ' hX
    (hr := isSegalSpace_cells_row hlev ((1 : ℕ) : SegalGamma))
    (hc := isSegalSpace_cells_column hlev ((1 : ℕ) : SegalGamma)) k₀ k
    (w₀ := ![_, pointCell pt 0 0]) (w := ![_, pointCell pt 0 0])
    (fun v ↦ (hk₀c v).trans (congrArg _ (by fin_cases v <;> rfl)))
    (fun v ↦ (hbox.column v).trans (congrArg _ (by fin_cases v; exacts [rfl, hend₂])))
    rfl (hs'.trans ht.symm) (ht'.trans hs.symm)
    ((HoPoint.arrow_map _ _).trans ((congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom k₀ hs ht)).trans
      (HoArrow.map_ofEdge _ _)))
    ((HoPoint.arrow_map _ _).trans ((congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom k hs' ht')).trans
      (HoArrow.map_ofEdge _ _)))
    (S.areAdjointCells_lowered hι hX hρ m hcf hcg hFa J k₀ k hs ht hs' ht' hk₀ hk)
    (hcpoint.trans (SSet.comp_const _ _).symm) (LiftFamily.triangle_endSide_zero ρ hctri hτ1) ?_
    rfl (Codiagonal.comp_decalageCell _ _ _ _ _ l₁) hor₀ ver₀ hor ver
  rotate_left
  · refine Eq.symm ?_
    refine (congrArg (readCell (q := Codiagonal.shiftLevels.obj
      (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) ?_).trans
        (S.lifting.readCell_pushedBox l₁ ρ 0 1 (σ (1 : Fin 2) ≫ δ (0 : Fin 3)) _ _ _
          (by decide) (by decide) _)
    refine Eq.trans ?_ ((S.lifting.boxValue_member ρ S.lifting.base 0 1 _).trans
      (congrArg (S.lifting.pushedBox l₁ ρ 0 1) (Extension.cutsAt_cutsAt _ _ _)))
    refine congrArg (fun z ↦ SSet.const ((ρ.app _).app (op ⦋0⦌) z))
      (hbox.image.trans (congrArg _ ?_))
    rw [Extension.cutsAt_collapse, Extension.cutsAt_collapse]
    rfl
  have hslab := Colour.isUnitSquare_slab hZ hZ' hdZ (CosliceTwo.baseToModel r)
    (CosliceTwo.isSegalSpace_levelsLine_column hZ hZ' 1) (CosliceTwo.isSegalSpace_levelsLine_row hZ hZ' 1)
    (CosliceTwo.isSegalSpace_baseLine_column hZ hZ' 1) (CosliceTwo.isSegalSpace_baseLine_row hZ hZ' 1)
    (isSegalSpace_cells_row hM ((1 : ℕ) : SegalGamma)) (isSegalSpace_cells_column hM ((1 : ℕ) : SegalGamma))
    (isSegalSpace_cells_row hlev ((1 : ℕ) : SegalGamma)) (isSegalSpace_cells_column hlev ((1 : ℕ) : SegalGamma))
    (CosliceTwo.isEndSquare_toBase_baseToModel hT₂ hΦ hr (CosliceTwo.isHomotopyPullback_strictLine_δ_zero hZ hZ'))
    (CosliceTwo.isEndSquare_toBase_baseToModel hT₂ hΦ hr (CosliceTwo.isHomotopyPullback_strictLine_δ_zero_zero hZ hZ'))
    (fun i ↦ rlp_map_column (Local.isInjectivelyFibrant_model
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)) hM _
        (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b))
    (isCompleteSegalSpace_cells_row hM ((1 : ℕ) : SegalGamma))
    (c := c) (c' := c') (u := u₂) (p := p) x hxu hp₀ hp₂ e₀ e₁ he₁' hcube' hcolumn' (v₁ := v₁) rfl
    (SSet.yonedaEquiv (𝟙 Δ[0]))
    (Bridge.cellsMap 1 ((CosliceTwo.forget GZ ≫ r).app ((1 : ℕ) : SegalGamma)))
    (CosliceTwo.lineMap_toBase_baseToModel r) hunit'
    (CobordismGeneral.Values.isAdjointable_model_of_hasAdjoints (Extension.toModel _)
      Extension.isWeakEquivalence_toModel hM
      (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd).2 _) hA₀
    (isSegalSpace_cells_row hML ((1 : ℕ) : SegalGamma)) (isSegalSpace_cells_column hML ((1 : ℕ) : SegalGamma))
  refine (congrArg₂ (IsUnitSquare _ _) ?_ htop).mpr hslab
  exact ((congrArg (fun v ↦ (v ≫ modelSquare _).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) hsq).trans
    (congrArg ((CosliceTwo.cubeSquare c₀ ≫ modelSquare _).app (op ⦋0⦌))
      (SSet.const_app_vertex t₀ _))).symm

end FusionFieldTheory.Colour
