/-
Pinned edges at the framed point of the values of all lifts, and their loops from actions.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleMonodromy
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedValue
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.ComponentLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedDualizable

/-!
# Pinned values at the framed point

The edges at the point of the values of all lifts are pinned values at the framed point with
constant pins. At a lift of a dualizable object the edge differs from the image of each 1-morphism
over that object by invertible 1-morphisms at the ends, and every action by invertible cells on it
comes from loops of lifts.

## Main definitions

* `FusionFieldTheory.CircleValue.pinnedArr`: an edge over an object as a 1-morphism.

## Main results

* `FusionFieldTheory.CircleValue.pinnedValue_edgePins_pinnedι`: the values at the framed point.
* `FusionFieldTheory.CircleValue.exists_pins_pinnedValue`: constant pins.
* `FusionFieldTheory.CircleValue.exists_pinnedLoops`: **the loops at a dualizable lift.**
* `FusionFieldTheory.CircleValue.exists_realisedPoint`: a square at a realised object.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  CobordismLow
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open CobordismLow.Local (Index model vertexIndex)
open CobordismLow.Slices (forgetLast)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (toModel targetMap targetHom edge_targetHom)
open FusionFieldTheory.Boundary (IsPathCell)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels shiftPlace decalage proj rowCells baseUnit
  edgesOver edgePins sourceMark targetMark lifts ofPoint pointLevel pointIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

section Pinned

variable {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C) {φ : joinCurves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)

/-- Shifted from the index of the point, the cell in no direction is the edge. -/
theorem shiftLevels_pointToCell :
    (onLevels shiftLevels).map pointToCell ≫ shiftedCell 1 0 0 =
      vertexIndex 1 shiftPlace.inv := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · ext x : 3
    fin_cases x <;> rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The value of a family at a curve over one label, through the cell at the point. -/
theorem familyAt_pointAt (q : (curves.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌) :
    familyAt W 1 (pointAt q) =
      lift (SSet.const ((curves.map pointCurveMap).app (op ⦋0⦌) q)) (𝟙 K) ≫ W.app pointLevel ≫
        (model C).map (vertexIndex 1 shiftPlace.inv) := by
  let m := joinCurves.map (inv pointToCell)
  have hc : (curves.map pointCurveMap).app (op ⦋0⦌) q = m.app (op ⦋0⦌) (pointAt q) := by
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) q) (curves.map_comp _ _)
  have hl : (lift (SSet.const ((curves.map pointCurveMap).app (op ⦋0⦌) q)) (𝟙 K) :
      K ⟶ joinCurves.obj pointLevel ⊗ K) =
      lift (SSet.const (pointAt q)) (𝟙 K) ≫ (m ▷ K) := by
    rw [lift_whiskerRight, SSet.const_comp, hc]
  refine Eq.symm ((congrArg (· ≫ _) hl).trans ?_)
  rw [Category.assoc]
  refine congrArg (lift _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (W.naturality (inv pointToCell))).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ?_))))
  rw [← shiftLevels_pointToCell, Functor.comp_map, ← Functor.map_comp, ← Category.assoc,
    ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The value at the point, moved to the edges, is the value at the framed point. -/
theorem pointValue_shiftPlace :
    pointValue W ≫ ((Functor.curry.obj (model C)).obj (1 : ℕ)).map shiftPlace.inv.op =
      familyAt W 1 (pointAt (framesPoint 1)) := by
  rw [familyAt_pointAt, ← uncurry_curry_model_map,
    Local.uncurry_map_vertexIndex (C := Functor.curry.obj (model C))]
  exact Category.assoc _ _ _

/-- The edges at the point are pinned values at the framed point. -/
theorem pinnedValue_edgePins_pinnedι :
    (pinnedValue W hh ht ≫
        edgePins (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p)) ≫
      ((pinnedι (labelCells (model C) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
        familyAt W 1 (pointAt (framesPoint 1)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Codiagonal.edgePins_pinnedι _ _ _)).trans
    ((hoPullback.lift_fst_assoc _ _).trans (pointValue_shiftPlace W)))

/-- A map to a homotopy fibre product with constant paths and constant components is constant. -/
theorem lift_eq_const {L X Y Z : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : L ⟶ X} {b : L ⟶ Y}
    {w : a ≫ f = b ≫ g} (s : L _⦋0⦌) {ψ : L ⟶ hoPullback f g} (hψ : ψ = hoPullback.lift w)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (ha : a = SSet.const x) (hb : b = SSet.const y) :
    ψ = SSet.const (ψ.app (op ⦋0⦌) s) := by
  subst hψ
  refine Eq.trans ?_ (SSet.const_comp s (hoPullback.lift w))
  exact ((hoPullback.comp_lift w _).trans (hoPullback.lift_congr _
    (by rw [ha, SSet.comp_const]) (by rw [hb, SSet.comp_const]))).symm

include W in
/-- The pins of the edges at the point are constant. -/
theorem exists_pins_pinnedValue (s : K _⦋0⦌) :
    ∃ y : Fin 2 → levelPoint (pinned (labelCells (model C) 1)) 0, ∀ v : Fin 2,
      (pinnedValue W hh ht ≫
          edgePins (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p)) ≫
        vertexApp (pinned (labelCells (model C) 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v) := by
  obtain ⟨x, hx⟩ := exists_ends_familyAt W hh ht 1 (pointAt (framesPoint 1))
  have key : ∀ v : Fin 2,
      (pinnedValue W hh ht ≫
          edgePins (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p)) ≫
        vertexApp (pinned (labelCells (model C) 1)) (op ⦋1⦌) (op ⦋0⦌) v =
      SSet.const (((pinnedValue W hh ht ≫
          edgePins (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p)) ≫
        vertexApp (pinned (labelCells (model C) 1)) (op ⦋1⦌) (op ⦋0⦌) v).app (op ⦋0⦌) s) :=
    fun v ↦ lift_eq_const s
      ((congrArg (· ≫ _) (hoPullback.lift_map _ _ _ _ _ _)).trans
        (hoPullback.lift_map _ _ _ _
          (congrArg (fun t ↦ t.app (op ⦋0⦌)) ((vertexLeg (labelCells (model C) 1)).naturality
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm
          (congrArg (fun t ↦ t.app (op ⦋0⦌)) ((markLeg (labelCells (model C) 1)).naturality
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm))
      ((congrArg (· ≫ _) (pointValue_shiftPlace W)).trans (hx v))
      ((congrArg (· ≫ _) (SSet.comp_const _ _)).trans (SSet.const_comp _ _))
  exact ⟨_, key⟩

/-- The marks of the pinned edges over an object are the unit and the object. -/
theorem marksOf_edgePins {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {z : ((Codiagonal.cellsAt D Codiagonal.rowLevels).obj pointLevel) _⦋0⦌}
    {e : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} (t : (edgesOver D z e) _⦋0⦌) :
    marksOf ((edgePins D z e).app (op ⦋0⦌) t) = ![sourceMark D e, targetMark D z] :=
  (congrArg (fun k ↦ k.app (op ⦋0⦌) t) ((hoPullback.map_snd _ _ _
    (Codiagonal.decalageLeg_pointEnds D) (Codiagonal.lift_unitLeg_pointEnds D z e)).trans
      (SSet.comp_const _ _))).trans (HigherCat.const_app_vertex _ _)

/-- The pinned edge over an object as a 1-morphism between the two marks. -/
def pinnedArr {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hD : IsSymmetricMonoidalComplete D)
    {z : ((Codiagonal.cellsAt D Codiagonal.rowLevels).obj pointLevel) _⦋0⦌}
    {e : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} (t : (edgesOver D z e) _⦋0⦌) :
    (⟨sourceMark D e⟩ : LabelBicat hD ((1 : ℕ) : SegalGamma)) ⟶ ⟨targetMark D z⟩ where
  edge := (edgePins D z e).app (op ⦋0⦌) t
  start_eq := (marksOf_levelMap _ _ 0).trans (congrFun (marksOf_edgePins t) _)
  end_eq := (marksOf_levelMap _ _ 0).trans (congrFun (marksOf_edgePins t) _)

end Pinned

/-- The point of the décalage of an edge at the point has that edge below it. -/
theorem underEdge_fst
    (z : ((Codiagonal.cellsAt (Functor.curry.obj (model C)) Codiagonal.rowLevels).obj
      pointLevel) _⦋0⦌)
    (m : (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) :
    underEdge z m ≫ hoPullback.fst
      ((Codiagonal.decalageLeg (Functor.curry.obj (model C))).app pointLevel)
      ((Codiagonal.unitLeg (Functor.curry.obj (model C))).app pointLevel) =
        hoPullback.fst _ _ :=
  ((congrArg (· ≫ _) (toLegFibre_ι _ _ _ _)).trans (hoPullback.map_fst _ _ _ _ _)).trans
    (Category.comp_id _)

/-- The point of the décalage below the map to the model is the image of the edge. -/
theorem π₀_underPoint_fst (y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌) :
    SSet.π₀.mk ((underPoint C ≫ hoPullback.fst
        ((Codiagonal.decalageLeg (Functor.curry.obj (model C))).app pointLevel)
        ((Codiagonal.unitLeg (Functor.curry.obj (model C))).app pointLevel) ≫
        ((Functor.curry.obj (model C)).obj (1 : ℕ)).map shiftPlace.inv.op).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((((toModel C).app (1 : ℕ)).app
          (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
        ((hoPullback.fst ((Codiagonal.decalageLeg C).app pointLevel)
          ((Codiagonal.unitLeg C).app pointLevel) ≫
            (C.obj (1 : ℕ)).map shiftPlace.inv.op).app (op ⦋0⦌) y)) := by
  refine congrArg SSet.π₀.mk (congrArg (fun k ↦ k.app (op ⦋0⦌) y)
    (?_ : _ = (hoPullback.fst _ _ ≫ (C.obj (1 : ℕ)).map shiftPlace.inv.op) ≫
      ((toModel C).app (1 : ℕ)).app (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))))
  have hu : underPoint C ≫ hoPullback.fst
      ((Codiagonal.decalageLeg (Functor.curry.obj (model C))).app pointLevel)
      ((Codiagonal.unitLeg (Functor.curry.obj (model C))).app pointLevel) =
        hoPullback.fst _ _ ≫ ((toModel C).app (1 : ℕ)).app
          (op (shiftLevels.obj (Codiagonal.plane ⦋0⦌))) :=
    hoPullback.map_fst ((Codiagonal.cellsOf (toModel C) shiftLevels).app pointLevel) _ _
      (congrArg (fun t ↦ NatTrans.app t pointLevel)
        (Codiagonal.decalageLeg_cellsOf (toModel C)))
      (congrArg (fun t ↦ NatTrans.app t pointLevel) (Codiagonal.unitLeg_cellsOf (toModel C)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans ?_)
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((toModel C).app (1 : ℕ)).naturality shiftPlace.inv.op).symm).trans
      (Category.assoc _ _ _).symm))

/-- **The loops at a dualizable lift.** For some family of values of all lifts with exact ends,
joined keeping the first column to their strict values, the edge at a lift of a dualizable object,
as a 1-morphism between the unit and the row of the point, differs from the image of every
1-morphism over that object by invertible ends, the edges of all lifts are a component
equivalence, also when the curves are moved by an automorphism, and every action by invertible
cells on that edge comes from loops of lifts. -/
theorem exists_pinnedLoops (hC : IsSymmetricMonoidalComplete C)
    (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)
    (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)
    {x : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj}
    (hx : IsDualizable (Codiagonal.isSymmetricMonoidalComplete_under hC).1 x)
    (hp : SSet.π₀.mk ((((proj C).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
        ((coherentNat.postcomp curves (Functor.uncurry.map (baseUnit (rowCells C)))).app
          (op ⦋0⦌) (rowsTheory u))))
    {a b : LabelBicat hC ((1 : ℕ) : SegalGamma)} (fl : a ⟶ b)
    {y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌}
    (hy : SSet.π₀.mk ((ofPoint (decalage C)).app (op ⦋0⦌) y) = SSet.π₀.mk x)
    (hyf : SSet.π₀.mk ((hoPullback.fst ((Codiagonal.decalageLeg C).app pointLevel)
        ((Codiagonal.unitLeg C).app pointLevel) ≫
          (C.obj (1 : ℕ)).map shiftPlace.inv.op).app (op ⦋0⦌) y) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj (1 : ℕ)).cells 1)) fl.edge)) :
    let w := (coherentNat.postcomp curves (Functor.uncurry.map
      (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)
    let hM := Local.isSymmetricMonoidalComplete_curry_model hC
    ∃ (e : Codiagonal.joinIndex ⋙ Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C))
      (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C)
      (W : joinCurves ⋙ tensorRight (lifts (proj C) w) ⟶ onLevels shiftLevels ⋙ model C)
      (H : (joinCurves ⋙ tensorRight (lifts (proj C) w)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ model C)
      (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
      (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves _ ≫
        rowTrack (strictHom u))
      (s : (lifts (proj C) w) _⦋0⦌)
      (f : (⟨sourceMark (Functor.curry.obj (model C)) (modelUnit p)⟩ :
          LabelBicat hM ((1 : ℕ) : SegalGamma)) ⟶
        ⟨targetMark (Functor.curry.obj (model C)) (rowPoint (rowTrack (strictHom u)))⟩),
      (Functor.whiskerLeft Codiagonal.joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft Codiagonal.joinIndex (fromTotal (decalage C)) ≫
            Codiagonal.joinRestrict (decalage C) ∧
        g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft Codiagonal.joinIndex
          (strictHom (familyTheory (F := curves) (hoFiber.ι _ _ : lifts (proj C) w ⟶ _))) ≫
            e ≫ g).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        IsShiftedUpToPath g) ∧
      SSet.π₀.mk ((hoFiber.ι _ _ ≫ coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app
          (op ⦋0⦌) s) = SSet.π₀.mk x ∧
      f.edge = (pinnedValue W hh ht ≫ edgePins _ _ _).app (op ⦋0⦌) s ∧
      IsComponentEquivalence (pinnedValue W hh ht) ∧
      (∀ r : curves ≅ curves, IsComponentEquivalence (pinnedValue (movedCurves r.hom _ ≫ W)
        (movedCurves_head hh r.hom) (movedCurves_tail ht r.hom))) ∧
      (∃ (D₀ : (targetMap hC hM (toModel C) ((1 : ℕ) : SegalGamma)).obj a ⟶ _)
          (D₁ : (targetMap hC hM (toModel C) ((1 : ℕ) : SegalGamma)).obj b ⟶ _),
        IsInvertible D₀ ∧ IsInvertible D₁ ∧
          Nonempty ((targetHom (toModel C) rfl rfl).obj fl ≫ D₁ ≅ D₀ ≫ f)) ∧
      ∀ {G : Type} [Mul G] (ρ : G → (f ⟶ f)) [∀ γ, IsIso (ρ γ)],
        (∀ γ δ, ρ γ ≫ ρ δ = ρ (γ * δ)) →
        ∃ l : G → (Δ[1] ⟶ lifts (proj C) w),
          (∀ γ i, intervalVertex i ≫ l γ = SSet.const s) ∧
          (∀ γ, IsPathCell (hC := hM) (ρ γ) (l γ ≫ pinnedValue W hh ht ≫ edgePins _ _ _)) ∧
          ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
            (pathArrow (l (γ * δ))) := by
  intro w hM
  have hL := Codiagonal.isSymmetricMonoidalComplete_under hC
  have hB := Codiagonal.isSymmetricMonoidalComplete_base
    (Codiagonal.isSymmetricMonoidalComplete_rowCells hC)
  obtain ⟨e, g, W, H, hh, ht, hH, hτ, hτr, hread⟩ := exists_pinnedValue hC u p
  obtain ⟨v, hv, hvw⟩ := exists_theoryLift hL hB (proj C) w hx hp
  have : SSet.KanComplex (coherentNat curves (Functor.uncurry.obj
      (Codiagonal.obj (Codiagonal.constantColumns (rowCells C))))) :=
    Bridge.kanComplex_coherentNat curves fun d ↦ (hB.2 d.1).2.1 d.2.unop
  obtain ⟨s, hs, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
    (coherentNat.postcomp curves (Functor.uncurry.map (proj C)))
    (SSet.const w : Δ[0] ⟶ _) v (SSet.stdSimplex.obj₀Equiv.symm 0)
    (hvw.trans (congrArg SSet.π₀.mk (HigherCat.const_app_vertex _ _).symm))
  have hsx : SSet.π₀.mk ((hoFiber.ι _ _ ≫ coherentNat.evalAt (objectIndex 1)
      (framesPoint 1)).app (op ⦋0⦌) s) = SSet.π₀.mk x :=
    (congrArg SSet.π₀.mk (congrArg ((coherentNat.evalAt _ _).app (op ⦋0⦌)) hs)).trans hv
  have : SSet.KanComplex (lifts (proj C) w) := Codiagonal.kanComplex_lifts hL hB
  let f := pinnedArr hM ((pinnedValue W hh ht).app (op ⦋0⦌) s)
  have hπ : SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C) 1))
      ((targetHom (hC := hC) (hC' := hM) (toModel C) rfl rfl).obj fl).edge) =
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C) 1)) f.edge) := by
    rw [edge_targetHom]
    refine ((congrArg SSet.π₀.mk (congrArg (fun k ↦
      ((k.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) fl.edge)
        (pinnedMap_comp_pinnedι (HigherCat.Bridge.cellsMap 1 ((toModel C).app (1 : ℕ)))))).trans
      ((Bridge.π₀_mk_app_eq _ hyf).symm.trans (π₀_underPoint_fst y).symm)).trans ?_
    refine (Bridge.π₀_mk_app_eq (hoPullback.fst _ _ ≫
      ((Functor.curry.obj (model C)).obj (1 : ℕ)).map shiftPlace.inv.op)
      (hread s y (hy.trans hsx.symm))).symm.trans (congrArg SSet.π₀.mk ?_)
    refine congrArg (fun k ↦ k.app (op ⦋0⦌) s) (?_ :
      (pinnedValue W hh ht ≫ underEdge _ _) ≫ hoPullback.fst _ _ ≫
          ((Functor.curry.obj (model C)).obj (1 : ℕ)).map shiftPlace.inv.op =
        pinnedValue W hh ht ≫ edgePins _ _ _ ≫
          ((pinnedι (labelCells (model C) 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (underEdge_fst _ _)).trans (Codiagonal.edgePins_pinnedι _ _ _).symm)))
  exact ⟨e, g, W, H, hh, ht, s, f, hH, hsx, rfl, hτ, hτr, Boundary.exists_ends_of_π₀_underlying
    (hrows := isSegalSpace_cells_row hM _) (hcols := isSegalSpace_cells_column hM _) _ f hπ,
    fun ρ _ hρ ↦ Codiagonal.exists_loops_of_componentEquivalence (f := f) hτ rfl ρ hρ⟩

/-- **The square at a realised object.** An object under the unit is realised by a square at the
point whose edge is the given 1-morphism. -/
theorem exists_realisedPoint (hC : IsSymmetricMonoidalComplete C)
    (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)
    (X : BicatCoslice (Codiagonal.unitLabel e hC oneLabel)) :
    ∃ y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌,
      SSet.π₀.mk ((ofPoint (decalage C)).app (op ⦋0⦌) y) =
          SSet.π₀.mk ((Codiagonal.realiseUnder e hC oneLabel).obj X).as ∧
        SSet.π₀.mk ((hoPullback.fst ((Codiagonal.decalageLeg C).app pointLevel)
            ((Codiagonal.unitLeg C).app pointLevel) ≫
              (C.obj (1 : ℕ)).map shiftPlace.inv.op).app (op ⦋0⦌) y) =
          SSet.π₀.mk (mapPoint (pinnedι ((C.obj (1 : ℕ)).cells 1)) X.hom.edge) := by
  let h := isMarked_label hC oneLabel
  let ho : markAt (pinnedMark ((C.obj oneLabel).cells 1)) X.hom.edge 0 =
      Codiagonal.unitPoint C e oneLabel :=
    MarkedDecalage.markAt_start h (o := ⟨Codiagonal.unitPoint C e oneLabel⟩) rfl X.hom
  let q := (MarkedDecalage.edgePoint h X.hom.edge ho).point
  let c := (((PinnedDecalage.toCone (Codiagonal.unitPoint C e oneLabel)).app (op ⦋0⦌)).app
    (op ⦋0⦌)).app (op ⦋0⦌) q
  let k : Codiagonal.plane ⦋0⦌ ⟶ Codiagonal.cellPlace ⦋0⦌ ⦋0⦌ :=
    Codiagonal.entriesHom (𝟙 _) (𝟙 _)
  let y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌ :=
    ((((decalage C).obj oneLabel).map k.op).app (op ⦋0⦌))
      ((Codiagonal.coneCellsApp e oneLabel ⦋0⦌ ⦋0⦌).app (op ⦋0⦌) c)
  have hm : ∀ (G : NUpleSimplicialSpace.{0} 1) (t : zeroIndex 1 ⟶ zeroIndex 1)
      (w : (G.obj (op (zeroIndex 1))) _⦋0⦌), (G.map t.op).app (op ⦋0⦌) w = w := fun G t w ↦ by
    rw [hom_zeroIndex_ext t (𝟙 _), op_id, G.map_id]
    rfl
  have hz : (ofPoint (decalage C)).app (op ⦋0⦌) y =
      ((Codiagonal.diagonalTotal C e oneLabel).app (op ⦋0⦌)).app (op ⦋0⦌) q :=
    (Codiagonal.diagonalSpaceMap_comp_vertex
      (PinnedDecalage.toCone (Codiagonal.unitPoint C e oneLabel) ≫
        Codiagonal.coneCells e oneLabel) (Codiagonal.diagonalSquares (decalage C) oneLabel)
      (Functor.whiskerLeft Codiagonal.lineFunctor.op
        ((Codiagonal.ofSquares (decalage C)).app oneLabel)) q).symm
  refine ⟨y, Codiagonal.π₀_mk_objZero_injective (congrArg SSet.π₀.mk ?_), congrArg SSet.π₀.mk ?_⟩
  · refine Eq.trans ?_ ((congrArg HoPoint.point (Codiagonal.obj_symm
      (Dualizable.zeroFunctor (Codiagonal.isCompleteNFoldSegal_under hC oneLabel))
      (Codiagonal.bijective_zeroFunctor_obj
        (Codiagonal.isCompleteNFoldSegal_under hC oneLabel)) _)).trans
      (congrArg (((Codiagonal.lineZero ((Codiagonal.obj (decalage C)).obj oneLabel)).app
        (op ⦋0⦌)).app (op ⦋0⦌))
          (Codiagonal.verticalMap_comp_vertex (Codiagonal.diagonalTotal C e oneLabel) q))).symm
    refine (Codiagonal.lineZero_toZero _).trans (congrArg
      (((Codiagonal.lineZero ((Codiagonal.obj (decalage C)).obj oneLabel)).app (op ⦋0⦌)).app
        (op ⦋0⦌)) ((hm _ _ _).trans hz))
  · have hy : ((decalage C).obj oneLabel).map k.op ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (Codiagonal.cellsAt C shiftLevels).map
          (X := (oneLabel, op (Codiagonal.cellPlace ⦋0⦌ ⦋0⦌))) (Y := pointLevel) (𝟙 _, k.op) :=
      hoPullback.map_fst _ _ _ ((Codiagonal.decalageLeg C).naturality _).symm
        ((Codiagonal.unitLeg C).naturality _).symm
    have hcone : Codiagonal.coneCellsApp e oneLabel ⦋0⦌ ⦋0⦌ ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ Codiagonal.shiftCell C oneLabel ⦋0⦌ ⦋0⦌ :=
      hoPullback.map_fst _ _ _ (Codiagonal.coneSource_cells oneLabel ⦋0⦌ ⦋0⦌)
        (Codiagonal.coneTarget_cells e oneLabel ⦋0⦌ ⦋0⦌)
    have hid : Codiagonal.shiftCell C oneLabel ⦋0⦌ ⦋0⦌ ≫ (Codiagonal.cellsAt C shiftLevels).map
        (X := (oneLabel, op (Codiagonal.cellPlace ⦋0⦌ ⦋0⦌))) (Y := pointLevel) (𝟙 _, k.op) ≫
          (C.obj oneLabel).map shiftPlace.inv.op = 𝟙 _ := by
      refine (congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (Codiagonal.cellsAt_map_levels C shiftLevels oneLabel k))).trans ?_
      refine (congrArg (_ ≫ ·) ((C.obj oneLabel).map_comp _ _).symm).trans
        (((C.obj oneLabel).map_comp _ _).symm.trans ((congrArg (C.obj oneLabel).map
          (Quiver.Hom.unop_inj (Codiagonal.entries_ext ?_ ?_))).trans
            ((C.obj oneLabel).map_id _)))
      · ext x : 3
        fin_cases x <;> rfl
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
    have hfst : PinnedDecalage.toCone (Codiagonal.unitPoint C e oneLabel) ≫
        hoPullbackRows.fst _ _ = MarkedDecalage.forget _ _ ≫
          Functor.whiskerLeft _ (pinnedι ((C.obj oneLabel).cells 1)) := by
      rw [PinnedDecalage.toCone, rowsMk_fst]
    refine (congrArg (fun t ↦ ((C.obj oneLabel).map shiftPlace.inv.op).app (op ⦋0⦌)
      (t.app (op ⦋0⦌) ((Codiagonal.coneCellsApp e oneLabel ⦋0⦌ ⦋0⦌).app (op ⦋0⦌) c))) hy).trans ?_
    refine (congrArg (fun t ↦ ((C.obj oneLabel).map shiftPlace.inv.op).app (op ⦋0⦌)
      (((Codiagonal.cellsAt C shiftLevels).map
        (X := (oneLabel, op (Codiagonal.cellPlace ⦋0⦌ ⦋0⦌))) (Y := pointLevel) (𝟙 _, k.op)).app
          (op ⦋0⦌) (t.app (op ⦋0⦌) c))) hcone).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hid (op ⦋0⦌))
      ((hoPullback.fst _ _).app (op ⦋0⦌) c)).trans ?_
    refine (congrArg (fun t ↦ ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q) hfst).trans ?_
    have hq : (((MarkedDecalage.forget (pinnedMark ((C.obj oneLabel).cells 1))
        (Codiagonal.unitPoint C e oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q =
          X.hom.edge :=
      MarkedDecalage.forget_point (σ := pinnedMark ((C.obj oneLabel).cells 1))
        (s := Codiagonal.unitPoint C e oneLabel) (a := 0) X.hom.edge ho
    have key : ∀ {T T' T'' : SimplicialObject (SimplicialObject SSet.{0})} (f : T ⟶ T')
        (g : T' ⟶ T'') (v : levelPoint T 0), mapPoint (f ≫ g) v = mapPoint g (mapPoint f v) :=
      fun _ _ _ ↦ rfl
    refine (key _ _ q).trans ?_
    exact congrArg (mapPoint (Functor.whiskerLeft _
      (pinnedι ((C.obj oneLabel).cells 1)))) hq

end FusionFieldTheory.CircleValue
