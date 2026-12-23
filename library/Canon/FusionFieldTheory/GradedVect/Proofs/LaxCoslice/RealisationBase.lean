import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# The projection of the category under the unit

An object under the unit, an edge out of the unit point, projects to the base at the object at
which the edge ends.

## Main results

* `FusionFieldTheory.Codiagonal.ofSquares_map`: restriction of squares to triangles is natural.
* `FusionFieldTheory.Codiagonal.π₀_proj_realiseUnder`: the projection of an object under the unit.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index IsTarget model evalModel part corep)

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (levelsMap zeroFunctor)
open CobordismLow.DualLink (bijective_objZero)
open HigherCat.NUpleSimplicialSpace

/-- The maps of squares of a map of functors to bisimplicial spaces. -/
abbrev squaresMap {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    squares C ⟶ squares D :=
  Functor.curry.map (Functor.whiskerLeft planeFunctor (Functor.uncurry.map α))

/-- Restriction of squares to triangles is natural in the functor. -/
theorem ofSquares_map {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    ofSquares C ≫ map α = squaresMap α ≫ ofSquares D := by
  refine (Functor.curry.map_comp _ _).symm.trans (Eq.trans ?_ (Functor.curry.map_comp _ _))
  refine congrArg Functor.curry.map (NatTrans.ext (funext fun x => ?_))
  have h : CobordismLow.Local.levelMap C (planeFunctor.obj x) ≫
      Canon.mapSpace.postcomp (corep (planeFunctor.obj x)) (modelMap α) =
      (Functor.uncurry.map α).app (planeFunctor.obj x) ≫
        CobordismLow.Local.levelMap D (planeFunctor.obj x) := by
    refine (cancel_mono (evalModel D _).hom).1 ?_
    simp only [CobordismLow.Local.levelMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (congrArg (_ ≫ _ ≫ ·) (Canon.mapSpace.postcomp_evalCorep _ (modelMap α))).trans ?_
    refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (evalModel C _) _)).trans ?_
    exact (congrArg (fun t => t.app (planeFunctor.obj x))
      (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α)))
  have e : Canon.mapSpace.precomp (part (triangle x.1 (x.2.unop 0))).ι (model C) ≫
      Canon.mapSpace.postcomp (shapeObj x) (modelMap α) =
      Canon.mapSpace.postcomp (corep (planeFunctor.obj x)) (modelMap α) ≫
        Canon.mapSpace.precomp (part (triangle x.1 (x.2.unop 0))).ι (model D) := by
    ext l φ
    rfl
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))

/-- The ends of a path lie in one component. -/
theorem π₀_mk_ev {K : SSet.{0}} (d : (pathSpace K) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev K 0).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((pathSpace.ev K 1).app (op ⦋0⦌) d) := by
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev K i =
      SSet.const ((pathSpace.ev K i).app (op ⦋0⦌) d) := fun i =>
    (SSet.yonedaEquiv_symm_comp d _).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

/-- The map from the points of level `0` fixes the points. -/
theorem pointsMap_vertex {Z : SimplicialObject SSet.{0}} (z : (Z _⦋0⦌) _⦋0⦌) :
    ((pointsMap Z).app (op ⦋0⦌)).app (op ⦋0⦌) z = z := by
  change (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
    ((Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) = z
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A point of the objects of a pinned space lies in the component of its mark. -/
theorem π₀_mk_pinnedι {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (ω : levelPoint (pinned Y) 0) :
    SSet.π₀.mk (mapPoint (pinnedι Y) ω) = SSet.π₀.mk (markOf (pinnedMark Y) ω) := by
  have h₀ := congrArg (fun t => t.app (op ⦋0⦌) ω) (hoPullback.condition₀
    (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)) (((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)))
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌) ω) (hoPullback.condition₁
    (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)) (((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)))
  have h := congrArg (SSet.mapπ₀ (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1)))
    ((congrArg SSet.π₀.mk h₀).trans ((π₀_mk_ev _).trans (congrArg SSet.π₀.mk h₁).symm))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine (congrArg SSet.π₀.mk ?_).trans (h.trans (congrArg SSet.π₀.mk ?_))
  · exact (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) (mapPoint (pinnedι Y) ω))
      ((congrArg (fun θ => Y.map θ) ((congrArg Quiver.Hom.op SimplexCategory.const_eq_id).trans
        op_id)).trans (Y.map_id _))).symm
  · exact pointsMap_vertex (markOf (pinnedMark Y) ω)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- An object of the cells at a label, in the first row. -/
def rowObject (r : SegalGamma) (m : levelPoint ((C.obj r).cells 1) 0) : ((rowCells C).obj r).Obj :=
  ((C.obj r).map (entriesHom (k := horIndex.obj ⦋0⦌) (k' := cellPlace ⦋0⦌ ⦋0⦌) (𝟙 _) (𝟙 _)).op).app
    (op ⦋0⦌) m

variable {C}

/-- The objects see components. -/
theorem π₀_mk_objZero_injective {X : NUpleSimplicialSpace.{0} 1} {x y : X.Obj}
    (h : SSet.π₀.mk (X.objZero x) = SSet.π₀.mk (X.objZero y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  let t := toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : ∀ z : X.Obj, (X.map g.op).app (op ⦋0⦌) (X.objZero z) = z := fun z => by
    have e : X.map t.op ≫ X.map g.op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ t) (𝟙 _), op_id, X.map_id]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) z) e
  have h' := congrArg (SSet.mapπ₀ (X.map g.op)) h
  exact (congrArg SSet.π₀.mk (hg x)).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    (h'.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (hg y)))

/-- An object, on the line of one entry. -/
theorem lineZero_toZero {X : NUpleSimplicialSpace.{0} 1} (x : X.Obj) :
    X.objZero x = ((lineZero X).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((X.map (toZero (lineFunctor.obj ⦋0⦌)).op).app (op ⦋0⦌) x) := by
  let u : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ lineFunctor.obj ⦋0⦌ :=
    Fin.cases (motive := fun i => (consFunctor 0).obj (⦋0⦌, zeroIndex 0) i ⟶
      lineFunctor.obj ⦋0⦌ i) (𝟙 _) fun i => i.elim0
  have h : X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op =
      X.map (toZero (lineFunctor.obj ⦋0⦌)).op ≫ X.map u.op := by
    rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (u ≫ toZero (lineFunctor.obj ⦋0⦌))]
  exact congrArg (fun t => t.app (op ⦋0⦌) x) h

/-- The degenerate cell of a point of the décalage. -/
def lowerEnd {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    (σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S) (s : S) (x : levelPoint (space σ s) 0) :
    levelPoint W 0 :=
  (((lowerPart σ s).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The degenerate cell of an edge out of the mark is its end. -/
theorem lowerPart_point {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {s : S} (h : IsMarked σ) (f : levelPoint W 1)
    (hf : markAt σ f 0 = s) :
    lowerEnd σ s (edgePoint h f hf).point = endOf f :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))

variable (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (r : SegalGamma)

/-- The projection of the point of an edge out of the unit, as a square of the base. -/
theorem squaresMap_point (p : levelPoint (space (pinnedMark ((C.obj r).cells 1))
    (unitPoint C e r)) 0) :
    (((squaresMap (decalageProj C)).app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌)
      (((diagonalSquares (decalage C) r).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((toCone (unitPoint C e r) ≫ coneCells e r).app (op ⦋0⦌)).app (op ⦋0⦌)).app
          (op ⦋0⦌) p)) =
      ((C.obj r).map (entriesHom (k := rowLevels.obj (plane ⦋0⦌)) (k' := cellPlace ⦋0⦌ ⦋0⦌)
        (𝟙 _) (𝟙 _)).op).app (op ⦋0⦌) (mapPoint (pinnedι ((C.obj r).cells 1))
          (lowerEnd (pinnedMark ((C.obj r).cells 1)) (unitPoint C e r) p)) := by
  let k : plane ⦋0⦌ ⟶ cellPlace ⦋0⦌ ⦋0⦌ := entriesHom (𝟙 _) (𝟙 _)
  let c := ((((toCone (unitPoint C e r)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p)
  have hsnd : (((decalage C).obj r).map k.op ≫ (hoPullback.snd
      ((decalageLeg C).app (r, op (plane ⦋0⦌))) ((unitLeg C).app (r, op (plane ⦋0⦌))) ≫
        fst _ _)) =
      (hoPullback.snd _ _ ≫ fst _ _) ≫ (cellsAt C rowLevels).map
        (X := (r, op (cellPlace ⦋0⦌ ⦋0⦌))) (Y := (r, op (plane ⦋0⦌))) (𝟙 r, k.op) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
      (hoPullback.map_snd _ _ _ ((decalageLeg C).naturality _).symm
        ((unitLeg C).naturality _).symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
        (tensorHom_fst _ _)).trans (Category.assoc _ _ _).symm)))
  have hcell : coneCellsApp e r ⦋0⦌ ⦋0⦌ ≫ hoPullback.snd _ _ ≫ fst _ _ =
      hoPullback.snd _ _ ≫ fst _ _ ≫ rowCell C r ⦋0⦌ ⦋0⦌ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
      (hoPullback.map_snd _ _ _ (coneSource_cells r ⦋0⦌ ⦋0⦌)
        (coneTarget_cells e r ⦋0⦌ ⦋0⦌))).trans
      ((Category.assoc _ _ _).trans (congrArg (hoPullback.snd _ _ ≫ ·) (tensorHom_fst _ _))))
  have hfst : (toCone (unitPoint C e r) ≫ hoPullbackRows.snd _ _) ≫ fst _ _ =
      lowerPart (pinnedMark ((C.obj r).cells 1)) (unitPoint C e r) ≫
        lowerRowsOf (pinnedι ((C.obj r).cells 1)) := by
    rw [toCone, rowsMk_snd, coneSnd, lift_fst]
  have hcone := congrArg (fun t => ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p) hfst
  refine (congrArg (fun t => t.app (op ⦋0⦌) ((coneCellsApp e r ⦋0⦌ ⦋0⦌).app (op ⦋0⦌) c))
    hsnd).trans ?_
  refine (congrArg (fun t => ((cellsAt C rowLevels).map (X := (r, op (cellPlace ⦋0⦌ ⦋0⦌)))
    (Y := (r, op (plane ⦋0⦌))) (𝟙 r, k.op)).app (op ⦋0⦌) (t.app (op ⦋0⦌) c)) hcell).trans ?_
  rw [cellsAt_map_levels]
  refine (congrArg (fun t => ((C.obj r).map (rowLevels.map k).op).app (op ⦋0⦌)
    ((rowCell C r ⦋0⦌ ⦋0⦌).app (op ⦋0⦌) t)) hcone).trans ?_
  have hm : rowCell C r ⦋0⦌ ⦋0⦌ ≫ (C.obj r).map (rowLevels.map k).op =
      (C.obj r).map (entriesHom (k := rowLevels.obj (plane ⦋0⦌)) (k' := cellPlace ⦋0⦌ ⦋0⦌)
        (𝟙 _) (𝟙 _)).op := by
    refine ((C.obj r).map_comp _ _).symm.trans (congrArg (C.obj r).map (Quiver.Hom.unop_inj
      (entries_ext ?_ ?_)))
    all_goals exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact congrArg (fun t => t.app (op ⦋0⦌) (mapPoint (pinnedι ((C.obj r).cells 1))
    ((((lowerPart (pinnedMark ((C.obj r).cells 1)) (unitPoint C e r)).app (op ⦋0⦌)).app
      (op ⦋0⦌)).app (op ⦋0⦌) p))) hm

variable {e r} (hC : IsSymmetricMonoidalComplete C)

/-- A map out of the diagonal, on the points of the column at `0`. -/
theorem verticalMap_comp_vertex {T : SimplicialObject (SimplicialObject SSet.{0})}
    {L : SimplicialObject SSet.{0}} (φ : diagonalSpace T ⟶ L) (x : levelPoint T 0) :
    ((verticalMap T ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌) x = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  have h : (verticalMap T).app (op ⦋0⦌) = 𝟙 _ := by
    change (T.map (collapse ⦋0⦌).op).app (op ⦋0⦌) = 𝟙 _
    rw [show collapse ⦋0⦌ = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun t => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (t.app (op ⦋0⦌) x)) h

/-- A map of diagonals followed by two maps, at a point. -/
theorem diagonalSpaceMap_comp_vertex {T T' : SimplicialObject (SimplicialObject SSet.{0})}
    {L L' : SimplicialObject SSet.{0}} (f : T ⟶ T') (α : diagonalSpace T' ⟶ L) (β : L ⟶ L')
    (x : levelPoint T 0) :
    ((diagonalSpaceMap f ≫ α ≫ β).app (op ⦋0⦌)).app (op ⦋0⦌) x =
      (β.app (op ⦋0⦌)).app (op ⦋0⦌) ((α.app (op ⦋0⦌)).app (op ⦋0⦌)
        (((f.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)) :=
  rfl

/-- The degenerate cell of an edge out of a mark lies in the component of the mark of its end. -/
theorem π₀_mk_lowerPart {Y : SimplicialObject (SimplicialObject SSet.{0})} {s : levelPoint Y 0}
    (h : IsMarked (pinnedMark Y)) (f : levelPoint (pinned Y) 1)
    (hf : markAt (pinnedMark Y) f 0 = s) :
    SSet.π₀.mk (mapPoint (pinnedι Y) (lowerEnd (pinnedMark Y) s (edgePoint h f hf).point)) =
      SSet.π₀.mk (markOf (pinnedMark Y) (endOf f)) := by
  rw [lowerPart_point h f hf]
  exact π₀_mk_pinnedι (endOf f)

/-- **The projection of an object under the unit is the object at which its edge ends.** -/
theorem π₀_proj_realiseUnder (X : BicatCoslice (⟨unitPoint C e r⟩ : LabelBicat hC r)) :
    SSet.π₀.mk (objMap ((proj C).app r) ((realiseUnder e hC r).obj X).as) =
      SSet.π₀.mk (objMap ((baseUnit (rowCells C)).app r) (rowObject C r X.obj.mark)) := by
  let B := rowCells C
  let p := (edgePoint (isMarked_label hC r) X.hom.edge
    (markAt_start (isMarked_label hC r) (o := ⟨unitPoint C e r⟩) rfl X.hom)).point
  let z := ((diagonalTotal C e r).app (op ⦋0⦌)).app (op ⦋0⦌) p
  have hx : ((obj (decalage C)).obj r).objZero ((realiseUnder e hC r).obj X).as =
      ((lineZero _).app (op ⦋0⦌)).app (op ⦋0⦌) z :=
    (congrArg HoPoint.point (obj_symm (zeroFunctor (isCompleteNFoldSegal_under hC r))
      (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r)) _)).trans
      (congrArg (((lineZero ((obj (decalage C)).obj r)).app (op ⦋0⦌)).app (op ⦋0⦌))
        (verticalMap_comp_vertex (diagonalTotal C e r) p))
  refine π₀_mk_objZero_injective ?_
  refine (congrArg SSet.π₀.mk ((objZero_objMap ((proj C).app r) _).trans
    (congrArg (((levelsMap ((proj C).app r)).app (op ⦋0⦌)).app (op ⦋0⦌)) hx))).trans
    (Eq.trans ?_ (congrArg SSet.π₀.mk ((objZero_objMap ((baseUnit B).app r) _).trans
      (congrArg (((levelsMap ((baseUnit B).app r)).app (op ⦋0⦌)).app (op ⦋0⦌))
        (lineZero_toZero _)))).symm)
  have hl : ∀ {X' Y' : NUpleSimplicialSpace.{0} 1} (f : X' ⟶ Y')
      (v : (X'.obj (op (lineFunctor.obj ⦋0⦌))) _⦋0⦌),
      ((levelsMap f).app (op ⦋0⦌)).app (op ⦋0⦌) (((lineZero X').app (op ⦋0⦌)).app (op ⦋0⦌) v) =
        ((lineZero Y').app (op ⦋0⦌)).app (op ⦋0⦌)
          ((f.app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌) v) := fun {X' Y'} f v =>
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) v) (lineZero_map f)).symm
  refine (congrArg SSet.π₀.mk (hl _ _)).trans (Eq.trans ?_ (congrArg SSet.π₀.mk (hl _ _)).symm)
  refine (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) ?_).trans (SSet.mapπ₀_mk _ _))
  have hz : (((proj C).app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌) z =
      (((ofSquares (constantColumns B)).app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌)
        ((((squaresMap (decalageProj C)).app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌)
          (((diagonalSquares (decalage C) r).app (op ⦋0⦌)).app (op ⦋0⦌)
            ((((toCone (unitPoint C e r) ≫ coneCells e r).app (op ⦋0⦌)).app (op ⦋0⦌)).app
              (op ⦋0⦌) p))) := by
    have h := congrArg (fun t : squares (decalage C) ⟶ obj (constantColumns B) =>
      ((t.app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌)
        (((diagonalSquares (decalage C) r).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((toCone (unitPoint C e r) ≫ coneCells e r).app (op ⦋0⦌)).app (op ⦋0⦌)).app
            (op ⦋0⦌) p))) (ofSquares_map (decalageProj C))
    refine Eq.trans (congrArg ((((proj C).app r).app (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌)) ?_) h
    exact diagonalSpaceMap_comp_vertex _ _ _ p
  refine (congrArg SSet.π₀.mk hz).trans (Eq.trans ?_
    (congrArg SSet.π₀.mk (rfl : (((ofSquares (constantColumns B)).app r).app
      (op (lineFunctor.obj ⦋0⦌))).app (op ⦋0⦌) _ = _)))
  refine (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) ?_).trans (SSet.mapπ₀_mk _ _))
  refine (congrArg SSet.π₀.mk (squaresMap_point e r p)).trans ?_
  let M := (C.obj r).map (entriesHom (k := rowLevels.obj (plane ⦋0⦌))
    (k' := cellPlace ⦋0⦌ ⦋0⦌) (𝟙 _) (𝟙 _)).op
  have hq := (π₀_mk_lowerPart (isMarked_label hC r) X.hom.edge
    (markAt_start (isMarked_label hC r) (o := ⟨unitPoint C e r⟩) rfl X.hom)).trans
      (congrArg SSet.π₀.mk X.hom.end_eq)
  refine (SSet.mapπ₀_mk M _).symm.trans ((congrArg (SSet.mapπ₀ M) hq).trans
    ((SSet.mapπ₀_mk M _).trans ?_))
  let N : (C.obj r).obj (op (cellPlace ⦋0⦌ ⦋0⦌)) ⟶ (C.obj r).obj (op (horIndex.obj ⦋0⦌)) :=
    (C.obj r).map (entriesHom (k := horIndex.obj ⦋0⦌) (k' := cellPlace ⦋0⦌ ⦋0⦌) (𝟙 _) (𝟙 _)).op
  have hm : M = N ≫ (B.obj r).map (toZero (lineFunctor.obj ⦋0⦌)).op ≫
      ((squaresIso B).hom.app r).app (op (lineFunctor.obj ⦋0⦌)) := by
    refine Eq.trans ?_ (congrArg (N ≫ ·) ((C.obj r).map_comp _ _))
    refine Eq.trans ?_ ((C.obj r).map_comp _ _)
    refine congrArg (C.obj r).map (Quiver.Hom.unop_inj (entries_ext ?_ ?_))
    all_goals exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact congrArg SSet.π₀.mk (congrArg (fun t : (C.obj r).obj (op (cellPlace ⦋0⦌ ⦋0⦌)) ⟶
    ((squares (constantColumns B)).obj r).obj (op (lineFunctor.obj ⦋0⦌)) =>
      t.app (op ⦋0⦌) X.obj.mark) hm)

end FusionFieldTheory.Codiagonal
