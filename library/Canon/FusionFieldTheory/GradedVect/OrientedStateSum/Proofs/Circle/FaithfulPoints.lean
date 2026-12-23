/-
The cells of the loops of a selected point on the cells of curves at points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ConjugateReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.DownwardPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.JoinedPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.PointLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.PointLoops

/-!
# Faithful points

The cells of curves of the family of lifts of a selected point have at the point the edge of the
member up to an invertible cell, so between invertible 1-morphisms the first boundary of the cap.
Moved by an automorphism of the curves, the loops of the family still have different cells on the
edge there, and the loop of the neutral element the identity; so do the cells of the loops on the
boundaries at the two points of the middle of a cut circle.

## Main results

* `FusionFieldTheory.LiftFamily.injective_joinPins`: **the loops act faithfully.**
* `FusionFieldTheory.LiftFamily.injective_middlePointCells`: **faithful middle points.**
* `FusionFieldTheory.SelectedPointData.exists_iso_cap_joinPins`: **the edge at the point.**
* `FusionFieldTheory.SelectedPointData.exists_iso_cap_middlePoint`: **the regular middle point.**
* `FusionFieldTheory.SelectedPointData.exists_iso_cap_secondPoint`: **the regular second point.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory CobordismLow
  HigherBord Canon.Bordism
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Codiagonal (lifts proj edgesOver edgePins pointIndex joinIndex onLevels
  shiftLevels)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  {W W' : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C}
  {φ φ' : joinCurves ⟶ model C}

/-- Equal families have equal pinned edges. -/
theorem pinnedValue_edgePins_congr
    (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)
    (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht' : W' ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ')
    (e : W = W') (e' : φ = φ') :
    pinnedValue W hh ht ≫ edgePins _ _ _ = pinnedValue W' hh' ht' ≫ edgePins _ _ _ := by
  subst e e'
  rfl

/-- The values of moved curves at a point are those at the moved point. -/
theorem familyAt_movedCurves (r : curves ⟶ curves)
    (q : (curves.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌) :
    familyAt (movedCurves r K ≫ W) 1 (pointAt q) =
      familyAt W 1 (pointAt ((r.app _).app (op ⦋0⦌) q)) := by
  refine (congrArg (lift (SSet.const (pointAt q)) (𝟙 K) ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ shiftedValue W 1 0 0)
      ((lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 K)) ((SSet.const_comp _ _).trans
        (congrArg SSet.const ?_))))))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality _) (op ⦋0⦌)) q

/-- Edges over one object at two points lie between the same marks. -/
theorem exists_sameEnds {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hD : IsSymmetricMonoidalComplete D}
    {z : ((Codiagonal.cellsAt D Codiagonal.rowLevels).obj Codiagonal.pointLevel) _⦋0⦌}
    {e : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
    {x y : LabelBicat hD ((1 : ℕ) : SegalGamma)} {f : x ⟶ y} {t : (edgesOver D z e) _⦋0⦌}
    (hf : f.edge = (edgePins D z e).app (op ⦋0⦌) t) :
    x.mark = Codiagonal.sourceMark D e ∧ y.mark = Codiagonal.targetMark D z :=
  ⟨f.start_eq.symm.trans ((congrArg (fun E => markOf (pinnedMark _) (startOf E)) hf).trans
      ((marksOf_levelMap _ _ 0).trans (congrFun (marksOf_edgePins t) _))),
    f.end_eq.symm.trans ((congrArg (fun E => markOf (pinnedMark _) (endOf E)) hf).trans
      ((marksOf_levelMap _ _ 0).trans (congrFun (marksOf_edgePins t) _)))⟩

/-- Homotopic maps to edges over an object have isomorphic edges at every parameter. -/
theorem exists_iso_of_isHomotopic {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hD : IsSymmetricMonoidalComplete D}
    {z : ((Codiagonal.cellsAt D Codiagonal.rowLevels).obj Codiagonal.pointLevel) _⦋0⦌}
    {e : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
    {x y : LabelBicat hD ((1 : ℕ) : SegalGamma)} {f : x ⟶ y} {R R' : K ⟶ edgesOver D z e}
    {s : K _⦋0⦌} (hf : f.edge = (R ≫ edgePins D z e).app (op ⦋0⦌) s)
    (h : Canon.IsHomotopic R R') :
    ∃ f' : x ⟶ y, f'.edge = (R' ≫ edgePins D z e).app (op ⦋0⦌) s ∧ Nonempty (f ≅ f') := by
  have : SSet.KanComplex (((pinned ((D.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hD _).isPinned.segal 1 |>.1 0
  obtain ⟨hx, hy⟩ := exists_sameEnds (t := R.app (op ⦋0⦌) s) hf
  obtain ⟨mx⟩ := x
  obtain ⟨my⟩ := y
  subst hx hy
  refine ⟨pinnedArr hD (R'.app (op ⦋0⦌) s), rfl, ?_⟩
  obtain ⟨T, h₀, h₁⟩ := (h.postcomp (edgePins D z e)).exists_homotopy
  obtain ⟨η, hη, -⟩ := Boundary.exists_isPathCell (hC := hD) (f := f)
    (f' := pinnedArr hD (R'.app (op ⦋0⦌) s)) (lift (SSet.const s) (𝟙 Δ[1]) ≫ T)
    ((HigherCat.pathEnd_eq_of_comp_eq (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ T) ?_).trans ((Category.assoc (SSet.const s) SSet.ι₀ T).trans
        ((congrArg (_ ≫ ·) h₀).trans (SSet.const_comp _ _)))
      exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans hf.symm)
    (HigherCat.pathEnd_eq_of_comp_eq (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ T) ?_).trans ((Category.assoc (SSet.const s) SSet.ι₁ T).trans
        ((congrArg (_ ≫ ·) h₁).trans (SSet.const_comp _ _)))
      exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl))
  exact ⟨asIso η⟩

section

open CobordismLow.Slices (middlePoint)
open CobordismGeneral.Assembly (framesPoint)

/-- The reversed segment is, as a curve, the reversed framed point. -/
theorem openCurves_openReverseBy_openPoint :
    (openCurves.app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)
        (((DimensionOne.openReverseBy (-1)).app _).app (op ⦋0⦌) DimensionOne.openPoint) =
      (curveReversal.hom.app _).app (op ⦋0⦌) (framesPoint 1) := by
  refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ funext fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change ∑ l : Fin 1, ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 l • _ =
    -_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_apply,
    neg_one_smul]
  rfl

/-- The automorphism of the curves which carries the point to a point of the middle. -/
def middleSign : Fin 2 → (curves ≅ curves) :=
  ![Iso.refl _, curveReversal]

/-- The points of the middle are in the components of the moved framed point. -/
theorem π₀_mk_middlePoint_eq (β : Fin 2) :
    SSet.π₀.mk (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint β)) =
      SSet.π₀.mk (((middleSign β).hom.app _).app (op ⦋0⦌) (framesPoint 1)) := by
  fin_cases β
  · exact π₀_mk_forgetColour_middlePoint_fst
  · exact π₀_mk_forgetColour_middlePoint_snd

end

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.CircleValue (curves exists_sameEnds pinnedArr familyAt pointAt movedCurves
  movedCurves_head movedCurves_tail middleSign π₀_mk_middlePoint_eq headCell)
open CobordismLow.Slices (middlePoint)
open FusionFieldTheory.Codiagonal (lineIndex)
open FusionFieldTheory.Extension (IsBoundary IsBoundaryIso)
open CobordismGeneral.Assembly (framesPoint)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {x y : LabelBicat hM ((1 : ℕ) : SegalGamma)} {f : x ⟶ y}

section

variable [Mul G] (LF : LiftFamily u p G)

/-- At the member the edge of the values and that of the cells of curves are isomorphic. -/
theorem exists_iso_joinPins (r : curves ⟶ curves)
    (hf : f.edge = (LF.valuesPins r ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base) :
    ∃ f' : x ⟶ y, f'.edge = (LF.joinPins r ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base ∧
      Nonempty (f ≅ f') :=
  CircleValue.exists_iso_of_isHomotopic hf (LF.isHomotopic_pinnedValue_joinCells r)

/-- At the member the edge of the cells of curves and that of the values are isomorphic. -/
theorem exists_iso_valuesPins (r : curves ⟶ curves)
    (hf : f.edge = (LF.joinPins r ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base) :
    ∃ f' : x ⟶ y, f'.edge = (LF.valuesPins r ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base ∧
      Nonempty (f ≅ f') :=
  CircleValue.exists_iso_of_isHomotopic hf (LF.isHomotopic_pinnedValue_joinCells r).symm

/-- In a target the edge of the values moved by a map of the curves is their image at the moved
framed point. -/
theorem image_edge_valuesPins {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))} (F : C ⟶ C')
    (r : curves ⟶ curves)
    (hf : f.edge = (LF.valuesPins r ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base) :
    mapPoint (pinnedι (labelCells (model C') 1))
        ((Extension.targetMap hM hN (Extension.modelMap F) ((1 : ℕ) : SegalGamma)).map f).edge =
      (familyAt (LF.values ≫ Functor.whiskerLeft (onLevels shiftLevels)
          (Canon.InjectiveReplacement.map (Functor.uncurry.map F))) 1
        (pointAt ((r.app _).app (op ⦋0⦌) (framesPoint 1)))).app (op ⦋0⦌) LF.base := by
  rw [CircleValue.familyAt_comp_whiskerLeft]
  refine Eq.trans ?_ (congrArg ((((Bridge.cellsMap 1 ((Extension.modelMap F).app (1 : ℕ))).app
    (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) (congrArg (fun t => t.app (op ⦋0⦌) LF.base)
      ((CircleValue.pinnedValue_edgePins_pinnedι _ (movedCurves_head LF.values_head r)
        (movedCurves_tail LF.values_tail r)).trans (CircleValue.familyAt_movedCurves r _))))
  refine Eq.trans ?_ (congrArg _ (congrArg (mapPoint (pinnedι _)) hf))
  exact congrArg (fun t => (((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) f.edge)
    (pinnedMap_comp_pinnedι (Bridge.cellsMap 1 ((Extension.modelMap F).app (1 : ℕ))))

end

variable [Group G] (LF : LiftFamily u p G)

/-- **The loops act faithfully** on the edge of the cells of curves at the member moved by an
automorphism of the curves, and the neutral element acts as the identity. -/
theorem injective_joinPins (hC : IsSymmetricMonoidalComplete C) (r : curves ≅ curves)
    (hf : f.edge = (LF.joinPins r.hom ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base) {η : G → (f ⟶ f)}
    (hη : ∀ g, Boundary.IsPathCell (η g)
      (circleProj ≫ LF.loop g ≫ LF.joinPins r.hom ≫ edgePins _ _ _)) :
    Function.Injective η ∧ η 1 = 𝟙 f := by
  have : SSet.KanComplex (lifts (proj C) (rowsBase u)) :=
    Codiagonal.kanComplex_lifts (Codiagonal.isSymmetricMonoidalComplete_under hC)
      (Codiagonal.isSymmetricMonoidalComplete_base
        (Codiagonal.isSymmetricMonoidalComplete_rowCells hC))
  obtain ⟨η', hiso, hmul, hinj, hcell⟩ := Codiagonal.exists_action_of_loops
    (hC := hM) (LF.isComponentEquivalence_pinnedValue_joinCells r.hom hM
      (LF.isComponentEquivalence_pinnedValue_moved r)) (s := LF.base) (f := f)
    hf.symm (fun g => circleProj ≫ LF.loop g)
    (fun g i => by
      rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
        (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
        SSet.const_comp, LF.loop_base])
    LF.loop_mul LF.loop_injective
  obtain rfl : η = η' := funext fun g => (hη g).eq (by simpa only [Category.assoc] using hcell g)
  have := hiso 1
  exact ⟨hinj, (cancel_mono (η 1)).1 (by rw [hmul, mul_one, Category.id_comp])⟩

/-- **Faithful at a point.** On the edge of the member in a lift of the cells of curves at a
point, with constant pins, the loops act faithfully when the point is in the component of the
framed point moved by an automorphism, and the edge is the one there up to invertible ends. -/
theorem injective_pointCells (hC : IsSymmetricMonoidalComplete C) (r : curves ≅ curves)
    {q : (curves.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hq : SSet.π₀.mk q = SSet.π₀.mk ((r.hom.app _).app (op ⦋0⦌) (framesPoint 1)))
    {τ : lifts (proj C) (rowsBase u) ⟶ (pinned (labelCells (model C) 1) _⦋1⦌) _⦋0⦌}
    {v : Fin 2 → levelPoint (pinned (labelCells (model C) 1)) 0}
    (hτ : τ ≫ ((pinnedι (labelCells (model C) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt LF.joinCells 1 (pointAt q))
    (hv : ∀ i : Fin 2,
      τ ≫ vertexApp (pinned (labelCells (model C) 1)) (op ⦋1⦌) (op ⦋0⦌) i = SSet.const (v i))
    (hf : f.edge = τ.app (op ⦋0⦌) LF.base) {α : G → (f ⟶ f)}
    (hα : ∀ g, Boundary.IsPathCell (α g) ((circleProj ≫ LF.loop g) ≫ τ)) :
    (Function.Injective α ∧ α 1 = 𝟙 f) ∧
      ∃ (x' y' : LabelBicat hM ((1 : ℕ) : SegalGamma)) (f' : x' ⟶ y') (D₀ : x ⟶ x') (D₁ : y ⟶ y'),
        f'.edge = (LF.joinPins r.hom ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base ∧
          IsInvertible D₀ ∧ IsInvertible D₁ ∧ Nonempty (f ≫ D₁ ≅ D₀ ≫ f') := by
  let τ' := LF.joinPins r.hom ≫ edgePins _ _ _
  let f' := pinnedArr hM ((LF.joinPins r.hom).app (op ⦋0⦌) LF.base)
  have hτ' : τ' ≫ ((pinnedι (labelCells (model C) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt LF.joinCells 1 (pointAt ((r.hom.app _).app (op ⦋0⦌) (framesPoint 1))) :=
    (CircleValue.pinnedValue_edgePins_pinnedι _ _ _).trans
      (CircleValue.familyAt_movedCurves _ _)
  obtain ⟨v', hv'⟩ := CircleValue.exists_pins_pinnedValue
    (movedCurves r.hom _ ≫ LF.joinCells) (movedCurves_head LF.joinCells_head r.hom)
    (movedCurves_tail LF.joinCells_tail r.hom) LF.base
  obtain ⟨D₀, D₁, κ, hD₀, hD₁, hκ⟩ := CircleValue.exists_conj_of_pointLifts LF.joinCells
    LF.joinCells_head LF.joinCells_tail hM LF.base hq hτ hv hτ' hv' (f := f) (f' := f') hf rfl
  have hl : ∀ g i, intervalVertex i ≫ circleProj ≫ LF.loop g = SSet.const LF.base := fun g i ↦ by
    rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
      (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
      SSet.const_comp, LF.loop_base]
  choose β hβ hβcell using fun g ↦ Boundary.exists_isPathCell (hC := hM) (f := f') (f' := f')
    ((circleProj ≫ LF.loop g) ≫ τ')
    (HigherCat.pathEnd_eq_of_comp_eq (by rw [← Category.assoc, hl, SSet.const_comp]; rfl))
    (HigherCat.pathEnd_eq_of_comp_eq (by rw [← Category.assoc, hl, SSet.const_comp]; rfl))
  obtain ⟨hinj, hone⟩ := LF.injective_joinPins hC r (f := f') rfl (η := β) fun g ↦ by
    simpa only [τ', Category.assoc] using hβcell g
  have key := fun g ↦ hκ _ (hl g) _ _ (hα g) (hβcell g)
  refine ⟨⟨injective_of_conj hD₀ key hinj, ?_⟩, _, _, f', D₀, D₁, rfl, hD₀, hD₁, ⟨κ⟩⟩
  refine Boundary.whiskerRight_injective hD₁ ((cancel_mono κ.hom).1 ((key 1).trans ?_))
  rw [hone]
  simp

/-- **Faithful middle points.** The cells of the loops on a boundary at a point of the middle are
different for different elements, the identity for the neutral one, and the boundary is the edge
at the moved framed point up to invertible ends. -/
theorem injective_middlePointCells (hC : IsSymmetricMonoidalComplete C)
    {u₁ z : levelPoint (pinned (labelCells (model C) 1)) 0}
    (hu₁ : imageAt (pinnedι _) u₁ = Extension.headValue
      ((CircleValue.unitVertices C p).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model C).map (headCell 1 0 0)) 0)
    (β : Fin 2)
    (hz : imageAt (pinnedι _) z = (Extension.curveCells (strictHom u) 1 0 0).app (op ⦋0⦌)
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint β)))
    (hFb : IsBoundary (F := curves ⋙ tensorRight (lifts (proj C) (rowsBase u))) LF.joinCells u₁
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint β), LF.base) z f.edge)
    {w : G → (f ≅ f)}
    (hw : ∀ g, IsBoundaryIso (F := curves ⋙ tensorRight (lifts (proj C) (rowsBase u)))
      LF.joinCells u₁
      ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
          (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint β)),
        SSet.yonedaEquiv (circleProj ≫ LF.loop g))
      (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 z) (w g)) :
    (Function.Injective w ∧ w 1 = Iso.refl f) ∧
      ∃ (x' y' : LabelBicat hM ((1 : ℕ) : SegalGamma)) (f' : x' ⟶ y') (D₀ : x ⟶ x') (D₁ : y ⟶ y'),
        f'.edge = (LF.joinPins (middleSign β).hom ≫ edgePins _ _ _).app (op ⦋0⦌) LF.base ∧
          IsInvertible D₀ ∧ IsInvertible D₁ ∧ Nonempty (f ≫ D₁ ≅ D₀ ≫ f') := by
  obtain ⟨τ, hτ, hv, hb, hcell⟩ := CircleValue.exists_pointLift LF.joinCells LF.joinCells_head
    LF.joinCells_tail hM _ hu₁ hz
  obtain ⟨⟨hinj, hone⟩, hf'⟩ := LF.injective_pointCells hC (middleSign β)
    (π₀_mk_middlePoint_eq β) hτ hv ((hb _ _).1 hFb) (α := fun g ↦ (w g).hom)
    fun g ↦ (hcell _ (w g)).1 (hw g)
  exact ⟨⟨fun g g' e ↦ hinj (congrArg Iso.hom e), Iso.ext hone⟩, hf'⟩

end FusionFieldTheory.LiftFamily

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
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

/-- **The edge at the point.** The edge of the cells of curves at the member is, between
invertible 1-morphisms, the first boundary of the cap. -/
theorem SelectedPointData.exists_iso_cap_joinPins
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    {x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f : x ⟶ y}
    (hf : f.edge = (S.lifting.joinPins (𝟙 _) ≫ edgePins _ _ _).app (op ⦋0⦌) S.lifting.base) :
    ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
      (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω)),
      IsInvertible U ∧ IsInvertible V ∧
        Nonempty (U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.u) := by
  obtain ⟨x₀, y₀, f₀, U, V, κ, -, hf₀, hU, hV, -⟩ := S.exists_pointLoops hF harr
  have e := CircleValue.pinnedValue_edgePins_congr
    (CircleValue.movedCurves_head S.lifting.values_head (𝟙 _))
    (CircleValue.movedCurves_tail S.lifting.values_tail (𝟙 _))
    S.lifting.values_head S.lifting.values_tail
    (NatTrans.ext (funext fun _ ↦ by simp [CircleValue.movedCurves])) rfl
  obtain ⟨f', hf', ⟨θ⟩⟩ := S.lifting.exists_iso_joinPins (𝟙 _) (f := f₀) (by rw [hf₀, ← e])
  obtain ⟨hx, hy⟩ := CircleValue.exists_sameEnds
    (t := (S.lifting.joinPins (𝟙 _)).app (op ⦋0⦌) S.lifting.base) hf
  obtain ⟨hx', hy'⟩ := CircleValue.exists_sameEnds
    (t := (S.lifting.joinPins (𝟙 _)).app (op ⦋0⦌) S.lifting.base) hf'
  obtain rfl : x = x₀ := by cases x; cases x₀; cases hx.trans hx'.symm; rfl
  obtain rfl : y = y₀ := by cases y; cases y₀; cases hy.trans hy'.symm; rfl
  obtain rfl : f = f' := MarkedArr.ext' (hf.trans hf'.symm)
  exact ⟨U, V, hU, hV, ⟨Bicategory.whiskerLeftIso U
    (Bicategory.whiskerRightIso (((partLabels hN hC ι).mapFunctor _ _).mapIso θ.symm) V) ≪≫ κ⟩⟩

open CobordismLow.Slices (middlePoint) in
/-- **Regular middle point.** A boundary at the moving point of the middle is, between invertible
1-morphisms, the first boundary of the cap, and the cells of the loops there are different for
different elements and the identity for the neutral one. -/
theorem SelectedPointData.exists_iso_cap_middlePoint
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    {u₁ z : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 0}
    (hu₁ : imageAt (pinnedι _) u₁ = Extension.headValue
      ((CircleValue.unitVertices _ pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    (hz : imageAt (pinnedι _) z = (Extension.curveCells (strictHom u) 1 0 0).app (op ⦋0⦌)
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)))
    {x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f : x ⟶ y}
    (hFb : Extension.IsBoundary
      (F := CircleValue.curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0), S.lifting.base)
      z f.edge)
    {w : G → (f ≅ f)}
    (hw : ∀ γ, Extension.IsBoundaryIso
      (F := CircleValue.curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      ((CircleValue.curves.obj (Codiagonal.lineIndex 1 ⦋0⦌)).σ 0
          (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)),
        SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ))
      (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0 z) (w γ)) :
    (Function.Injective w ∧ w 1 = Iso.refl f) ∧
      ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
        (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω)),
        IsInvertible U ∧ IsInvertible V ∧
          Nonempty (U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.u) := by
  obtain ⟨hwi, x', y', f', D₀, D₁, hf', hD₀, hD₁, ⟨κ⟩⟩ :=
    S.lifting.injective_middlePointCells hC hu₁ 0 hz hFb hw
  obtain ⟨U, V, hU, hV, ⟨i⟩⟩ := S.exists_iso_cap_joinPins hF harr (f := f') hf'
  obtain ⟨U', V', m, hU', hV', -⟩ :=
    exists_reading_of_conj (κ := κ) (partLabels hN hC ι) hD₀ hD₁ hU hV i
  exact ⟨hwi, U', V', hU', hV', ⟨m⟩⟩

/-- **The edge at the reversed point.** If the cap's second boundary is read at every downward
segment, the edge of the cells of curves moved by the reversal is, between invertible 1-morphisms,
that boundary. -/
theorem SelectedPointData.exists_iso_cap_reversed
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (h : ∀ (n : DimensionOne.Lists.Name)
      (d : (DimensionOne.openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
      (DimensionOne.toListBord.app _).app (op ⦋0⦌) d =
        DimensionOne.Lists.familyVertex (DimensionOne.Lists.singlePoint false n) →
      ∀ {x y : LabelBicat hN oneLabel} (f : x ⟶ y),
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model (A ⋙ truncation 2 1)) 1)) f.edge) =
        SSet.π₀.mk ((CircleValue.familyAt (S.lifting.values ≫ Functor.whiskerLeft
            (onLevels shiftLevels) (Canon.InjectiveReplacement.map
              (Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1))))) 1
          (CircleValue.pointAt ((CircleValue.openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌)
            S.lifting.base) →
      ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ x)
        (V : y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
        IsInvertible U ∧ IsInvertible V ∧ Nonempty (U ≫ f ≫ V ≅ S.cap.v))
    {x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f : x ⟶ y}
    (hf : f.edge = (S.lifting.joinPins CircleValue.curveReversal.hom ≫ edgePins _ _ _).app
      (op ⦋0⦌) S.lifting.base) :
    ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
      (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
      IsInvertible U ∧ IsInvertible V ∧
        Nonempty (U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.v) := by
  obtain ⟨f', hf', ⟨θ⟩⟩ := S.lifting.exists_iso_valuesPins CircleValue.curveReversal.hom hf
  obtain ⟨U, V, hU, hV, ⟨i⟩⟩ := h DimensionOne.Lists.posName _
    CircleValue.toListBord_openReverseBy_openPoint ((partLabels hN hC ι).map f') (by
      rw [CircleValue.openCurves_openReverseBy_openPoint]
      exact congrArg SSet.π₀.mk (S.lifting.image_edge_valuesPins
        (Functor.whiskerRight ι (truncation 2 1)) CircleValue.curveReversal.hom hf'))
  exact ⟨U, V, hU, hV, ⟨Bicategory.whiskerLeftIso U
    (Bicategory.whiskerRightIso (((partLabels hN hC ι).mapFunctor _ _).mapIso θ) V) ≪≫ i⟩⟩

open CobordismLow.Slices (middlePoint) in
/-- **Regular second point.** If the cap's second boundary is read at every downward segment, a
boundary at the still point of the middle is, between invertible
1-morphisms, that boundary, and the cells of the loops there are different for
different elements and the identity for the neutral one. -/
theorem SelectedPointData.exists_iso_cap_secondPoint
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (h : ∀ (n : DimensionOne.Lists.Name)
      (d : (DimensionOne.openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
      (DimensionOne.toListBord.app _).app (op ⦋0⦌) d =
        DimensionOne.Lists.familyVertex (DimensionOne.Lists.singlePoint false n) →
      ∀ {x y : LabelBicat hN oneLabel} (f : x ⟶ y),
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model (A ⋙ truncation 2 1)) 1)) f.edge) =
        SSet.π₀.mk ((CircleValue.familyAt (S.lifting.values ≫ Functor.whiskerLeft
            (onLevels shiftLevels) (Canon.InjectiveReplacement.map
              (Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1))))) 1
          (CircleValue.pointAt ((CircleValue.openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌)
            S.lifting.base) →
      ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ x)
        (V : y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
        IsInvertible U ∧ IsInvertible V ∧ Nonempty (U ≫ f ≫ V ≅ S.cap.v))
    {u₁ z : levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 0}
    (hu₁ : imageAt (pinnedι _) u₁ = Extension.headValue
      ((CircleValue.unitVertices _ pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    (hz : imageAt (pinnedι _) z = (Extension.curveCells (strictHom u) 1 0 0).app (op ⦋0⦌)
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)))
    {x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {f : x ⟶ y}
    (hFb : Extension.IsBoundary
      (F := CircleValue.curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1), S.lifting.base)
      z f.edge)
    {w : G → (f ≅ f)}
    (hw : ∀ γ, Extension.IsBoundaryIso
      (F := CircleValue.curves ⋙ tensorRight (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)))
      S.lifting.joinCells u₁
      ((CircleValue.curves.obj (Codiagonal.lineIndex 1 ⦋0⦌)).σ 0
          (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)),
        SSet.yonedaEquiv (circleProj ≫ S.lifting.loop γ))
      (((pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋0⦌) _⦋0⦌).σ 0 z) (w γ)) :
    (Function.Injective w ∧ w 1 = Iso.refl f) ∧
      ∃ (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
        (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω).mop),
        IsInvertible U ∧ IsInvertible V ∧
          Nonempty (U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.v) := by
  obtain ⟨hwi, x', y', f', D₀, D₁, hf', hD₀, hD₁, ⟨κ⟩⟩ :=
    S.lifting.injective_middlePointCells hC hu₁ 1 hz hFb hw
  obtain ⟨U, V, hU, hV, ⟨i⟩⟩ := S.exists_iso_cap_reversed h (f := f') hf'
  obtain ⟨U', V', m, hU', hV', -⟩ :=
    exists_reading_of_conj (κ := κ) (partLabels hN hC ι) hD₀ hD₁ hU hV i
  exact ⟨hwi, U', V', hU', hV', ⟨m⟩⟩

end FusionFieldTheory
