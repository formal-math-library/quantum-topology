/-
The values at the point of shifted cells with exact ends, as edges over the row of the point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointValues
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.UniversalLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.HeadedTrans
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PinnedFibre
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FibreOverLeg
import Canon.FusionFieldTheory.Proofs.Powers.RestrictedFamily

/-!
# Edges at the point

A family of shifted cells whose first column is the unit and whose outer faces are those of one
family of rows has at the point edges over the row of the point, with constant paths. For some
family on the lifts of a theory of rows these edges are up to homotopy the maps of homotopy
fibres of the values at the point, so they are those lifts up to homotopy: the map to the edges
is a weak homotopy equivalence onto a union of components, and it reaches every edge whose
point of the décalage comes from a theory.

## Main definitions

* `FusionFieldTheory.CircleValue.rowPoint`: the row of the point.
* `FusionFieldTheory.CircleValue.pinnedValue`: the edges at the point.
* `FusionFieldTheory.CircleValue.movedCurves`: curves moved by a map, parameters kept.

## Main results

* `FusionFieldTheory.CircleValue.exists_pinnedValue`: **the edges of all lifts.** They remain
  a component equivalence when the curves are moved by an automorphism.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels cellsAt cellsMap shiftTail rowLevels
  rowCollapse decalage decalageLeg unitLeg proj rowCells constantColumns baseUnit edgesOver
  lifts ofPoint pointLevel pointIndex joinIndex joinRestrict)

noncomputable section

namespace FusionFieldTheory

/-- An isomorphism followed by a component equivalence is one. -/
theorem IsComponentEquivalence.iso_comp {X Y Z : SSet.{0}} (e : X ⟶ Y) [IsIso e] {f : Y ⟶ Z}
    (hf : IsComponentEquivalence f) : IsComponentEquivalence (e ≫ f) := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hf
  exact ⟨K, e ≫ φ, i, (isWeakEquivalence_of_isIso e).comp hφ, hi, Category.assoc _ _ _⟩

namespace CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- A value at the point as a row of the functor of the model. -/
abbrev asRow : (model C).obj pointLevel ⟶
    (cellsAt (Functor.curry.obj (model C)) rowLevels).obj pointLevel :=
  inv ((cellsMap (Functor.curry.obj (model C)) rowCollapse).app pointLevel)

/-- The row of the point in a family of rows. -/
abbrev rowPoint (φ : joinCurves ⟶ model C) :
    ((cellsAt (Functor.curry.obj (model C)) rowLevels).obj pointLevel) _⦋0⦌ :=
  (asRow C).app (op ⦋0⦌) ((φ.app pointLevel).app (op ⦋0⦌) pointCurve)

variable {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)

/-- The first column of a value at the point. -/
theorem pointValue_head (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) :
    pointValue W ≫ (headRestrict (model C)).app pointLevel =
      toUnit K ≫ (unitVertices C p).app pointLevel := by
  refine (pointValue_comp W _).symm.trans ((congrArg pointValue hh).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))

/-- The outer face of a value at the point. -/
theorem pointValue_tail {V : joinCurves ⋙ tensorRight K ⟶ model C}
    (ht : W ≫ tailRestrict (model C) = V) :
    pointValue W ≫ (cellsMap (Functor.curry.obj (model C)) shiftTail).app pointLevel =
      pointValue V :=
  (congrArg (pointValue W ≫ ·) (uncurry_curry_model_map C _)).trans
    ((pointValue_comp W _).symm.trans (congrArg pointValue ht))

variable {φ : joinCurves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ)

include ht in
/-- The outer face of a value at the point is the row of the point. -/
theorem pointValue_row :
    (pointValue W ≫ (cellsMap (Functor.curry.obj (model C)) shiftTail).app pointLevel) ≫ asRow C =
      SSet.const (rowPoint φ) := by
  rw [pointValue_tail W ht, pointValue_proj]
  exact SSet.const_comp _ _

/-- The headed point of the values at the point of a family with first column the unit. -/
def headedValue : K ⟶
    (Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel :=
  headedPoint p (pointValue W) (pointValue_head W hh)

/-- The values at the point as edges over the row of the point, with constant paths. -/
def pinnedValue : K ⟶ edgesOver (Functor.curry.obj (model C)) (rowPoint φ) (modelUnit p) :=
  hoPullback.lift (a := pointValue W) (b := SSet.stdSimplex.isTerminalObj₀.from K)
    (f := (decalageLeg (Functor.curry.obj (model C))).app pointLevel)
    (g := (lift (SSet.const (rowPoint φ)) (SSet.const (modelUnit p)) ≫
      (unitLeg (Functor.curry.obj (model C))).app pointLevel : Δ[0] ⟶ _))
    (by
      change pointValue W ≫ lift _ _ = _ ≫ lift _ _ ≫ (_ ⊗ₘ _)
      rw [comp_lift, lift_map, comp_lift]
      refine congrArg₂ lift ?_ ?_
      · rw [pointValue_tail W ht, pointValue_proj, ← Category.assoc, SSet.comp_const]
        exact Eq.trans (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
          (congrArg (· ≫ (cellsMap (Functor.curry.obj (model C)) rowCollapse).app pointLevel)
            (SSet.const_comp (X := K) ((φ.app pointLevel).app (op ⦋0⦌) pointCurve) (asRow C)))
      · refine (congrArg (pointValue W ≫ ·) (uncurry_curry_model_map C _)).trans
          ((pointValue_head W hh).trans ?_)
        rw [unitVertices_app, ← Category.assoc, ← Category.assoc, SSet.comp_const,
          SSet.comp_const])

/-- In the fibre over the row of the point the edges are the headed points with constant
paths. -/
theorem pinnedValue_toLegFibre :
    pinnedValue W hh ht ≫ toLegFibre ((decalageLeg (Functor.curry.obj (model C))).app pointLevel)
        ((unitLeg (Functor.curry.obj (model C))).app pointLevel) (rowPoint φ) (modelUnit p) =
      hoPullback.lift (a := headedValue W hh)
        (b := SSet.stdSimplex.isTerminalObj₀.from K)
        (g := (SSet.const (rowPoint φ) : Δ[0] ⟶ _))
        (by
          unfold headedValue
          refine ((hoPullback.lift_snd_assoc _ _).trans ((lift_fst _ _).trans ?_))
          exact (pointValue_row W ht).trans (SSet.comp_const _ _).symm) := by
  refine (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ (Category.comp_id _) ?_)
  rw [comp_lift, SSet.comp_const, SSet.comp_const]
  exact congrArg (lift · _) (pointValue_row W ht).symm

/-- Ends of homotopies of families are ends of homotopies of their values. -/
theorem comp_pointValue_assocEquiv {Z : Local.Diagram 2} {L : SSet.{0}}
    (H : (joinCurves ⋙ tensorRight K) ⋙ tensorRight L ⟶ Z) (a : L _⦋0⦌)
    {V : joinCurves ⋙ tensorRight K ⟶ Z}
    (hV : ∀ d, lift (𝟙 _) (SSet.const a) ≫ H.app d = V.app d) :
    lift (𝟙 K) (SSet.const a) ≫ pointValue (Canon.mapSpace.assocEquiv joinCurves Z K L H) =
      pointValue V := by
  change _ = lift _ _ ≫ V.app pointLevel
  rw [← hV pointLevel]
  change lift _ _ ≫ lift _ _ ≫ (α_ _ _ _).inv ≫ H.app pointLevel = _
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_) <;>
      simp [SSet.comp_const]

/-- An edge over a row as a point of the décalage. -/
abbrev underEdge (z : ((cellsAt (Functor.curry.obj (model C)) rowLevels).obj pointLevel) _⦋0⦌)
    (m : (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) :
    edgesOver (Functor.curry.obj (model C)) z m ⟶
      (Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel :=
  toLegFibre ((decalageLeg (Functor.curry.obj (model C))).app pointLevel)
    ((unitLeg (Functor.curry.obj (model C))).app pointLevel) z m ≫ hoFiber.ι _ _

/-- Headed families of values agree at ends. -/
theorem comp_headedPoint_eq {L L' : SSet.{0}}
    (V : joinCurves ⋙ tensorRight L ⟶ onLevels shiftLevels ⋙ model C)
    (hV : V ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (V' : joinCurves ⋙ tensorRight L' ⟶ onLevels shiftLevels ⋙ model C)
    (hV' : V' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) (l : L' ⟶ L)
    (hl : l ≫ pointValue V = pointValue V') :
    l ≫ headedValue V hV = headedValue V' hV' := by
  refine (comp_headedPoint p l _ _).trans ?_
  congr 1

/-- The outer face of a headed value. -/
theorem headedPoint_pointValue_row {V : joinCurves ⋙ tensorRight K ⟶ model C}
    (ht' : W ≫ tailRestrict (model C) = V) :
    headedValue W hh ≫ hoPullback.snd _ _ ≫ fst _ _ =
      pointValue V ≫ asRow C := by
  unfold headedValue headedPoint
  exact (hoPullback.lift_snd_assoc _ _).trans ((lift_fst _ _).trans
    (congrArg (· ≫ asRow C) (pointValue_tail W ht')))

/-- A family on parameters and an interval, as a family on their product. -/
theorem assocEquiv_head
    {H : (joinCurves ⋙ tensorRight K) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    (hH : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) :
    Canon.mapSpace.assocEquiv joinCurves (onLevels shiftLevels ⋙ model C) K Δ[1] H ≫
      headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
  refine NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (congrArg (fun t ↦ NatTrans.app t d) hH)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _))

/-- A map homotopic to a weak homotopy equivalence is one. -/
theorem isWeakEquivalence_of_isHomotopic_map {X Y : SSet.{0}} {a b : X ⟶ Y}
    [SSet.KanComplex Y] (ha : HigherCat.IsWeakEquivalence a) (h : Canon.IsHomotopic a b) :
    HigherCat.IsWeakEquivalence b := by
  obtain ⟨T, h₀, h₁⟩ := h.exists_homotopy
  exact ha.of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy
    { h := T
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx })

/-- Values with constant paths which are joined along the paths of the points to those of
component equivalences give a component equivalence of homotopy fibres. -/
theorem isComponentEquivalence_lift_of_track {X Y X' Y' : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {y : Y _⦋0⦌}
    {f' : X' ⟶ Y'} {α : X ⟶ X'} {γ : Y ⟶ Y'} (hα : IsComponentEquivalence α)
    (hγ : IsComponentEquivalence γ) (e : f ≫ γ = α ≫ f') (H : hoFiber f y ⊗ Δ[1] ⟶ X')
    (hH : H ≫ f' = fibreTrack f y ≫ γ) (h₀ : SSet.ι₀ ≫ H = hoFiber.ι f y ≫ α) {z : Y' _⦋0⦌}
    (hz : γ.app (op ⦋0⦌) y = z) {A : hoFiber f y ⟶ X'} (h₁ : SSet.ι₁ ≫ H = A)
    (h : A ≫ f' = SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const z : Δ[0] ⟶ Y')) :
    IsComponentEquivalence (hoPullback.lift h : hoFiber f y ⟶ hoFiber f' z) := by
  subst hz h₁
  have hh : (SSet.ι₁ ≫ H) ≫ f' = SSet.const (γ.app (op ⦋0⦌) y) :=
    h.trans (SSet.comp_const _ _)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoFiber f' (γ.app (op ⦋0⦌) y)) := kanComplex_hoPullback _ _
  exact (hα.hoFiberMap hγ e y).of_isHomotopic
    (isHomotopic_hoFiberMap_of_track f y α γ e H hH h₀ hh)

section Read

variable (hC : IsTarget C) {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C}
  (hg : g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)

/-- The value at the point of the total simplicial space as a headed point. -/
def readHeaded : (Functor.uncurry.obj (Codiagonal.obj (decalage C))).obj (objectIndex 1) ⟶
    (Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel :=
  readPoint (decalage C) ≫ headedPoint p (g.app pointLevel)
    ((congrArg (fun t ↦ NatTrans.app t pointLevel) hg).trans
      (congrArg (· ≫ _) (toUnit_unique _ _)))

include hC in
/-- On squares at the point this is the map of décalages up to homotopy, so it is a weak homotopy
equivalence. -/
theorem isHomotopic_ofPoint_readHeaded (hC' : IsTarget (Functor.curry.obj (model C)))
    (hgp : IsHeadedUpToPath p g) :
    Canon.IsHomotopic (ofPoint (decalage C) ≫ readHeaded hg) (underPoint C) ∧
      HigherCat.IsWeakEquivalence (readHeaded hg) := by
  have : SSet.KanComplex
      ((Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel) :=
    (Codiagonal.isTarget_decalage hC').kan pointLevel
  have hr : Canon.IsHomotopic (ofPoint (decalage C) ≫ readHeaded hg) (underPoint C) := by
    refine (Canon.IsHomotopic.of_eq ?_).trans (isHomotopic_headedPoint_underPoint p hC' hgp
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg
        (fun t ↦ NatTrans.app t pointLevel) hg).trans (congrArg (· ≫ _)
          (toUnit_unique _ (toUnit _))))).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (toUnit_unique _ _))))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ofPoint_readPoint _)).trans ?_)
    exact comp_headedPoint p _ _ _
  exact ⟨hr, IsWeakEquivalence.of_comp_left (Codiagonal.isWeakEquivalence_ofPoint _)
    (isWeakEquivalence_of_isHomotopic_map (isWeakEquivalence_underPoint C hC hC') hr.symm)⟩

include hC in
/-- **All theories at the point.** The headed values of all theories in the undercategory are up
to homotopy their values at the point. -/
theorem isHomotopic_headedPoint_readHeaded
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {W₁ : joinCurves ⋙ tensorRight (underTheories C) ⟶ onLevels shiftLevels ⋙ model C}
    (hW₁ : W₁ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    {H₁ : (joinCurves ⋙ tensorRight (underTheories C)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    (h₀ : ∀ d, SSet.ι₀ ≫ H₁.app d = (Functor.whiskerLeft joinIndex
      (strictHom (familyTheory (F := curves) (𝟙 (underTheories C)))) ≫ e ≫ g).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H₁.app d = W₁.app d)
    (hH₁ : H₁ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) :
    Canon.IsHomotopic (headedValue W₁ hW₁)
      (coherentNat.evalAt (objectIndex 1) (framesPoint 1) ≫ readHeaded hg) := by
  let V := Functor.whiskerLeft joinIndex
    (strictHom (familyTheory (F := curves) (𝟙 (underTheories C)))) ≫ e
  have hV : (V ≫ g) ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
    rw [Category.assoc, hg, ← Category.assoc, pointFrom_unique (V ≫ pointFrom _)]
  have hV₀ : ∀ d, SSet.ι₀ ≫ H₁.app d = (V ≫ g).app d := fun d ↦
    (h₀ d).trans (congrArg (fun t ↦ NatTrans.app t d) (Category.assoc _ _ _).symm)
  refine ((Canon.IsHomotopic.of_homotopy (headedValue _
      (assocEquiv_head hH₁))
      (comp_headedPoint_eq _ (assocEquiv_head hH₁) (V ≫ g) hV _
        (comp_pointValue_assocEquiv H₁ _ hV₀))
      (comp_headedPoint_eq _ (assocEquiv_head hH₁) W₁ hW₁ _
        (comp_pointValue_assocEquiv H₁ _ h₁))).symm.trans (Canon.IsHomotopic.of_eq ?_)).trans
      (((isHomotopic_pointValue_strictHom (Codiagonal.isTarget_decalage hC) he
        (𝟙 (underTheories C))).postcomp (headedPoint p (g.app pointLevel)
          ((congrArg (fun t ↦ NatTrans.app t pointLevel) hg).trans
            (congrArg (· ≫ _) (toUnit_unique _ _))))).trans (Canon.IsHomotopic.of_eq ?_))
  · unfold headedValue
    refine Eq.trans ?_ (comp_headedPoint p _ _ _).symm
    congr 1
  · rw [Category.id_comp, Category.assoc]
    rfl

end Read

/-- **All theories in the base at the point.** The rows at the point of the theories in the base
are their values there, a weak homotopy equivalence onto a union of components. -/
theorem isComponentEquivalence_pointValue_baseRead (hC : IsSymmetricMonoidalComplete C)
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj C)) ⟶ model C}
    (he' : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
      Functor.whiskerLeft joinIndex (fromTotal C) ≫ joinRestrict C)
    {R : joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C}
    (hR : SSet.π₀.mk (Canon.mapSpace.ofHom R) = SSet.π₀.mk (Canon.mapSpace.ofHom (baseRead e'))) :
    IsComponentEquivalence (pointValue R ≫ asRow C) := by
  have hT : IsTarget C := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hB := Codiagonal.isSymmetricMonoidalComplete_base
    (Codiagonal.isSymmetricMonoidalComplete_rowCells hC)
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hT.kan x
  have : SSet.KanComplex ((model C).obj pointLevel) := hM.kanComplex_obj pointLevel
  have : SSet.KanComplex ((cellsAt (Functor.curry.obj (model C)) rowLevels).obj pointLevel) :=
    Codiagonal.kanComplex_cellsAt (Local.isTarget_of_isSymmetricMonoidalComplete
      (Local.isSymmetricMonoidalComplete_curry_model hC)) _ _
  have : SSet.KanComplex ((Functor.uncurry.obj (Codiagonal.obj
      (constantColumns (rowCells C)))).obj (objectIndex 1)) :=
    (hB.2 _).2.1 (objectIndex 1).2.unop
  refine IsComponentEquivalence.comp_isWeakEquivalence ?_ (isWeakEquivalence_of_isIso _)
  let c := (Functor.uncurry.map (Codiagonal.map (collapseCells C))).app (objectIndex 1)
  have hc : HigherCat.IsWeakEquivalence (c ≫ readPoint C) := by
    refine IsWeakEquivalence.of_comp_left (Codiagonal.isWeakEquivalence_ofPoint _) ?_
    have hu : ofPoint (constantColumns (rowCells C)) ≫ c ≫ readPoint C =
        (Functor.uncurry.map (collapseCells C)).app pointLevel ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app pointLevel :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ readPoint C)
        (Codiagonal.ofPoint_map (collapseCells C)).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ofPoint_readPoint C))))
    have hi : (Functor.uncurry.map (collapseCells C)).app pointLevel =
        (cellsMap C rowCollapse).app pointLevel := by
      refine Eq.trans ?_ (Codiagonal.cellsMap_app_point C rowCollapse).symm
      rfl
    rw [hu, hi]
    exact (isWeakEquivalence_of_isIso ((cellsMap C rowCollapse).app pointLevel)).comp
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))
  have hb : IsComponentEquivalence (coherentNat.evalAt (F := curves)
      (G := Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C)))) (objectIndex 1)
      (framesPoint 1)) := Codiagonal.exists_componentInclusion_evalAt hB
  refine (hb.comp_isWeakEquivalence hc).of_isHomotopic ?_
  refine (Canon.IsHomotopic.of_eq ?_).trans ((isHomotopic_pointValue_strictHom hT he'
    (𝟙 (baseTheories C) ≫ coherentNat.postcomp curves
      (Functor.uncurry.map (Codiagonal.map (collapseCells C))))).symm.trans
    ((Canon.IsHomotopic.of_eq ?_).trans
      (((Canon.mapSpace.isHomotopic_app_of_π₀_eq hM hR pointLevel).symm).precomp _)))
  · rw [Category.id_comp, reassoc_of% (coherentNat.postcomp_evalAt
      (Functor.uncurry.map (Codiagonal.map (collapseCells C))) (objectIndex 1) (framesPoint 1))]
  · rw [strictHom_familyTheory_postcomp]
    rfl

/-- **Values along the track.** Component equivalences of the values at the point and tracks of
values with exact ends give component equivalences to the edges at the point, over the values up
to homotopy. -/
theorem isComponentEquivalence_pinnedValue_of_track (hC : IsSymmetricMonoidalComplete C)
    {w : baseTheories C _⦋0⦌}
    {R : joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C}
    (hRw : ∀ L : SSet.{0}, curvesMap (SSet.const w : L ⟶ baseTheories C) ≫ R =
      Canon.mapSpace.proj joinCurves L ≫ φ)
    (hρ : IsComponentEquivalence (pointValue R ≫ asRow C))
    (W₁ : joinCurves ⋙ tensorRight (underTheories C) ⟶ onLevels shiftLevels ⋙ model C)
    (hW₁ : W₁ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hW₁t : W₁ ≫ tailRestrict (model C) = curvesMap (projTheories C) ≫ R)
    (hα : IsComponentEquivalence (headedValue W₁ hW₁))
    {W : joinCurves ⋙ tensorRight (lifts (proj C) w) ⟶ onLevels shiftLevels ⋙ model C}
    {H : (joinCurves ⋙ tensorRight (lifts (proj C) w)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hWt : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves _ ≫ φ)
    (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d = (curvesMap (hoFiber.ι (projTheories C) w) ≫ W₁).app d)
    (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = W.app d)
    (hH : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hHt : H ≫ tailRestrict (model C) = (Canon.mapSpace.assocEquiv joinCurves (model C)
      (lifts (proj C) w) Δ[1]).symm (curvesMap (fibreTrack (projTheories C) w) ≫ R)) :
    IsComponentEquivalence (pinnedValue W hW hWt) ∧
      Canon.IsHomotopic (pinnedValue W hW hWt ≫ underEdge _ _)
        (hoFiber.ι _ _ ≫ (headedValue W₁ hW₁)) := by
  have hC' := Local.isSymmetricMonoidalComplete_curry_model hC
  have hT' := Local.isTarget_of_isSymmetricMonoidalComplete hC'
  let C' := Functor.curry.obj (model C)
  let Dp := (Functor.uncurry.obj (decalage C')).obj pointLevel
  let Rp := (cellsAt C' rowLevels).obj pointLevel
  let z := rowPoint φ
  let m : ((C'.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌ := modelUnit p
  let f' : Dp ⟶ Rp := hoPullback.snd _ _ ≫ fst _ _
  let ρ : baseTheories C ⟶ Rp := pointValue R ≫ asRow C
  let α : underTheories C ⟶ Dp := (headedValue W₁ hW₁)
  have := Bridge.kanComplex_coherentNat curves
    (G := Functor.uncurry.obj (Codiagonal.obj (decalage C)))
    fun d ↦ ((Codiagonal.isSymmetricMonoidalComplete_under hC).2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat curves
    (G := Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))
    fun d ↦ ((Codiagonal.isSymmetricMonoidalComplete_base
      (Codiagonal.isSymmetricMonoidalComplete_rowCells hC)).2 d.1).2.1 d.2.unop
  have : SSet.KanComplex Dp := (Codiagonal.isTarget_decalage hT').kan pointLevel
  have : SSet.KanComplex Rp := Codiagonal.kanComplex_cellsAt hT' _ _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := Codiagonal.kanComplex_cellsAt hT' shiftLevels pointLevel
  have := Codiagonal.kanComplex_cellsAt hT' (𝟭 _) pointLevel
  have := Codiagonal.kanComplex_cellsAt hT' Codiagonal.colLevels pointLevel
  have : SSet.KanComplex ((C'.obj (0 : ℕ)).obj (op pointIndex)) :=
    hT'.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex ((cellsAt C' (𝟭 _) ⊗ cellsAt C' Codiagonal.colLevels).obj pointLevel) :=
    kanComplex_tensor ((cellsAt C' (𝟭 _)).obj pointLevel)
      ((cellsAt C' Codiagonal.colLevels).obj pointLevel)
  have he₁ : projTheories C ≫ ρ = α ≫ f' :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_pointValue _ _))).trans
      (headedPoint_pointValue_row W₁ hW₁ hW₁t).symm
  let H₂ := Canon.mapSpace.assocEquiv joinCurves (onLevels shiftLevels ⋙ model C)
    (lifts (proj C) w) Δ[1] H
  let H' : lifts (proj C) w ⊗ Δ[1] ⟶ Dp :=
    headedValue H₂ (assocEquiv_head hH)
  have hH₂t : H₂ ≫ tailRestrict (model C) = curvesMap (fibreTrack (projTheories C) w) ≫ R :=
    NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (congrArg (fun t ↦ NatTrans.app t d) hHt)).trans
        (Iso.inv_hom_id_assoc _ _)))
  have hH' : H' ≫ f' = fibreTrack (projTheories C) w ≫ ρ :=
    (headedPoint_pointValue_row H₂ (assocEquiv_head hH) hH₂t).trans
      ((congrArg (· ≫ _) (comp_pointValue _ _).symm).trans (Category.assoc _ _ _))
  have hι : (curvesMap (hoFiber.ι (projTheories C) w) ≫ W₁) ≫ headRestrict (model C) =
      pointFrom _ ≫ unitVertices C p := by
    rw [Category.assoc, hW₁, ← Category.assoc, pointFrom_unique (_ ≫ pointFrom _)]
  have h₀ : SSet.ι₀ ≫ H' = hoFiber.ι (projTheories C) w ≫ α :=
    (comp_headedPoint_eq H₂ (assocEquiv_head hH) _ hι _
      (comp_pointValue_assocEquiv H _ hH₀)).trans
        (comp_headedPoint_eq W₁ hW₁ _ hι _ (comp_pointValue _ _)).symm
  have h₁ : SSet.ι₁ ≫ H' = (headedValue W hW) :=
    comp_headedPoint_eq H₂ (assocEquiv_head hH) W hW _ (comp_pointValue_assocEquiv H _ hH₁)
  have hρw : ρ.app (op ⦋0⦌) w = z := by
    have h := congrArg pointValue (hRw Δ[0])
    rw [pointValue_proj, ← comp_pointValue, SSet.const_comp] at h
    exact congrArg ((asRow C).app (op ⦋0⦌)) ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)))
  have hce := isComponentEquivalence_lift_of_track hα hρ he₁ H' hH' h₀ hρw h₁
    ((headedPoint_pointValue_row W hW hWt).trans ((congrArg (· ≫ asRow C) (pointValue_proj _)).trans
      ((SSet.const_comp _ _).trans (SSet.comp_const _ _).symm)))
  have : SSet.KanComplex (edgesOver C' z m) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoFiber f' z) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C'.obj (0 : ℕ)).obj (op pointIndex))).obj pointLevel) := hT'.kan ((0 : ℕ), op pointIndex)
  have hw := isWeakEquivalence_toLegFibre ((decalageLeg C').app pointLevel)
    ((unitLeg C').app pointLevel) z m (Codiagonal.isWeakEquivalence_unitCells hT')
  have hτ := pinnedValue_toLegFibre W hW hWt
  refine ⟨IsComponentEquivalence.of_comp_right (Z := hoFiber f' z) hw
    ((congrArg IsComponentEquivalence hτ).mpr hce), ?_⟩
  refine (Canon.IsHomotopic.of_eq ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ hoFiber.ι f' z) hτ).trans ((hoPullback.lift_fst _).trans h₁.symm)))).trans ?_
  exact (Canon.IsHomotopic.of_homotopy H' h₀ rfl).symm

/-- A map of curves, on curves over the rectangles with parameters. -/
abbrev movedCurves (r : curves ⟶ curves) (L : SSet.{0}) :
    joinCurves ⋙ tensorRight L ⟶ joinCurves ⋙ tensorRight L :=
  Functor.whiskerRight (Functor.whiskerLeft joinIndex r) (tensorRight L)

/-- Moved values keep their first column. -/
theorem movedCurves_head {L : SSet.{0}}
    {V : joinCurves ⋙ tensorRight L ⟶ onLevels shiftLevels ⋙ model C}
    (hV : V ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p) (r : curves ⟶ curves) :
    (movedCurves r L ≫ V) ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
  rw [Category.assoc, hV, ← Category.assoc, pointFrom_unique (_ ≫ pointFrom _)]

/-- The rows of moved values are the moved rows. -/
theorem movedCurves_tail {L : SSet.{0}}
    {V : joinCurves ⋙ tensorRight L ⟶ onLevels shiftLevels ⋙ model C}
    (hV : V ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves L ≫ φ)
    (r : curves ⟶ curves) :
    (movedCurves r L ≫ V) ≫ tailRestrict (model C) =
      Canon.mapSpace.proj joinCurves L ≫ Functor.whiskerLeft joinIndex r ≫ φ := by
  rw [Category.assoc, hV, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ φ) (NatTrans.ext (funext fun d ↦ whiskerRight_fst _ _))

/-- Moving curves commutes with moving parameters. -/
theorem movedCurves_curvesMap (r : curves ⟶ curves) {L L' : SSet.{0}} (l : L ⟶ L') :
    movedCurves r L ≫ curvesMap l = curvesMap l ≫ movedCurves r L' :=
  NatTrans.ext (funext fun _ ↦ (whisker_exchange _ _).symm)

/-- All theories, moved back and forth, are all theories. -/
theorem curvesMap_movedCurves_strictHom (r : curves ≅ curves)
    (G : Index 1 ⥤ SSet.{0}) :
    curvesMap (coherentNat.precomp r.inv G) ≫ movedCurves r.hom _ ≫
        Functor.whiskerLeft joinIndex (strictHom (familyTheory (F := curves) (𝟙 _))) =
      Functor.whiskerLeft joinIndex (strictHom (familyTheory (F := curves)
        (𝟙 (coherentNat curves G)))) := by
  have h : Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map
      (coherentNat.precomp r.inv G)) ≫ Functor.whiskerRight r.hom (tensorRight _) ≫
        strictHom (familyTheory (F := curves) (𝟙 _)) =
      strictHom (familyTheory (F := curves) (𝟙 (coherentNat curves G))) := by
    rw [← strictHom_familyTheory_precomp, Category.id_comp, ← strictHom_familyTheory_comp,
      ← coherentNat.precomp_comp, r.hom_inv_id, coherentNat.precomp_id]
  exact NatTrans.ext (funext fun d ↦ congrArg (fun t ↦ NatTrans.app t (joinIndex.obj d)) h)

variable (hC : IsSymmetricMonoidalComplete C)
  (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)

include hC in
/-- **The edges of all lifts.** Some family of shifted cells on the lifts of the rows of `u` has
first column the unit and outer faces the rows of `u`, is joined, keeping the first column, to
the strict values of the lifts, and has at the point edges which are the lifts up to homotopy,
with points of the décalage in the components of the values of the lifts. Moved by an
automorphism of the curves it still has edges which are a component equivalence. -/
theorem exists_pinnedValue (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) :
    let w := (coherentNat.postcomp curves (Functor.uncurry.map
      (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)
    ∃ (e : joinIndex ⋙ Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C))
      (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C)
      (W : joinCurves ⋙ tensorRight (lifts (proj C) w) ⟶ onLevels shiftLevels ⋙ model C)
      (H : (joinCurves ⋙ tensorRight (lifts (proj C) w)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ model C)
      (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
      (ht : W ≫ tailRestrict (model C) =
        Canon.mapSpace.proj joinCurves _ ≫ rowTrack (strictHom u)),
      (Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C) ∧
        g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft joinIndex
          (strictHom (familyTheory (F := curves) (hoFiber.ι _ _ : lifts (proj C) w ⟶ _))) ≫
            e ≫ g).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        IsShiftedUpToPath g) ∧
      IsComponentEquivalence (pinnedValue W hh ht) ∧
      (∀ r : curves ≅ curves, IsComponentEquivalence (pinnedValue (movedCurves r.hom _ ≫ W)
        (movedCurves_head hh r.hom) (movedCurves_tail ht r.hom))) ∧
        ∀ (s : (lifts (proj C) w) _⦋0⦌)
          (y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌),
          SSet.π₀.mk ((ofPoint (decalage C)).app (op ⦋0⦌) y) =
            SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
              ((hoFiber.ι _ _).app (op ⦋0⦌) s)) →
          SSet.π₀.mk ((pinnedValue W hh ht ≫ underEdge _ _).app (op ⦋0⦌) s) =
            SSet.π₀.mk ((underPoint C).app (op ⦋0⦌) y) := by
  intro w
  have hT : IsTarget C := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hT' := Local.isTarget_of_isSymmetricMonoidalComplete
    (Local.isSymmetricMonoidalComplete_curry_model hC)
  obtain ⟨e, he⟩ := exists_extendRestrict (Codiagonal.isTarget_decalage hT)
  obtain ⟨e', he'⟩ := exists_extendRestrict hT
  obtain ⟨g, hg, hgt, hgs, hgp⟩ := exists_headedCells hT p
  obtain ⟨R, hR, hRw⟩ := exists_rowsTrack hT u he'
  obtain ⟨W₁, H₁, hW₁, hW₁t, hH₁₀, hH₁₁, hH₁⟩ := exists_universalLift hT p he he' hg hgt hR
  obtain ⟨W, H, hW, hWt, hH₀, hH₁', hH, hHt⟩ := exists_trackLift hT u p hRw W₁ hW₁ hW₁t
  have hL := Codiagonal.isSymmetricMonoidalComplete_under hC
  have : SSet.KanComplex
      ((Functor.uncurry.obj (Codiagonal.obj (decalage C))).obj (objectIndex 1)) :=
    (hL.2 _).2.1 (objectIndex 1).2.unop
  have : SSet.KanComplex
      ((Functor.uncurry.obj (decalage (Functor.curry.obj (model C)))).obj pointLevel) :=
    (Codiagonal.isTarget_decalage hT').kan pointLevel
  obtain ⟨hr, hrw⟩ := isHomotopic_ofPoint_readHeaded hT hg hT' (hgp.isHeadedUpToPath hT)
  have hv : IsComponentEquivalence (coherentNat.evalAt (F := curves)
      (G := Functor.uncurry.obj (Codiagonal.obj (decalage C))) (objectIndex 1)
      (framesPoint 1)) := Codiagonal.exists_componentInclusion_evalAt hL
  have hα := isHomotopic_headedPoint_readHeaded hT hg he hW₁ hH₁₀ hH₁₁ hH₁
  obtain ⟨hce, hover⟩ := isComponentEquivalence_pinnedValue_of_track hC hRw
    (isComponentEquivalence_pointValue_baseRead hC he' hR) W₁ hW₁ hW₁t
    ((hv.comp_isWeakEquivalence hrw).of_isHomotopic hα.symm) hW hWt hH₀ hH₁' hH hHt
  -- one homotopy from the strict values
  let ι : lifts (proj C) w ⟶ underTheories C := hoFiber.ι _ _
  let H₁' := Functor.whiskerRight (curvesMap ι) (tensorRight (Δ[1] : SSet.{0})) ≫ H₁
  have hι : ∀ (A B : SSet.{0}) (f : A ⟶ B) (i : Fin 2),
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ f ▷ (Δ[1] : SSet.{0}) =
        f ≫ lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := fun A B f i ↦ by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨H', hH'₀, hH'₁, hH'⟩ := Codiagonal.exists_headed_trans
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hT.kan x) (unitVertices C p) H₁' H
    (fun d ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg (fun t ↦ NatTrans.app t d) hH₁)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toUnit_unique _ _)))))
    (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hH)
    (fun d ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι _ _ _ 1)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hH₁₁ d)).trans (hH₀ d).symm))))
  have hι₀ : ∀ d, SSet.ι₀ ≫ H'.app d = (Functor.whiskerLeft joinIndex
      (strictHom (familyTheory (F := curves) ι)) ≫ e ≫ g).app d := fun d ↦ by
    refine (hH'₀ d).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι _ _ _ 0)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hH₁₀ d)).trans ?_))))
    have h := congrArg (fun t ↦ NatTrans.app t (joinIndex.obj d))
      (strictHom_familyTheory_comp (F := curves) ι (𝟙 (underTheories C)))
    rw [Category.comp_id] at h
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (e ≫ g).app d) h.symm)
  refine ⟨e, g, W, H', hW, hWt, ⟨he, hg, hι₀, fun d ↦ (hH'₁ d).trans (hH₁' d),
    NatTrans.ext (funext hH'), hgs⟩, hce, fun r ↦ ?_, fun s y hy ↦ ?_⟩
  · -- moved back on the theories, the moved families are again those of all theories
    let qB := coherentNat.precomp r.inv
      (Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))
    let qU := coherentNat.precomp r.inv (Functor.uncurry.obj (Codiagonal.obj (decalage C)))
    have hq : ∀ G : Index 1 ⥤ SSet.{0}, IsIso (coherentNat.precomp r.inv G) := fun G ↦
      ⟨coherentNat.precomp r.hom G,
        by rw [← coherentNat.precomp_comp, r.hom_inv_id, coherentNat.precomp_id],
        by rw [← coherentNat.precomp_comp, r.inv_hom_id, coherentNat.precomp_id]⟩
    have := hq (Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))
    have := hq (Functor.uncurry.obj (Codiagonal.obj (decalage C)))
    have hR' : SSet.π₀.mk (Canon.mapSpace.ofHom (curvesMap qB ≫ movedCurves r.hom _ ≫ R)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom (baseRead e')) := by
      refine (Canon.mapSpace.π₀_mk_ofHom_comp_left _
        (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hR)).trans (congrArg
          (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
      rw [baseRead, Functor.whiskerLeft_comp, Category.assoc]
      exact (reassoc_of% (curvesMap_movedCurves_strictHom r (Functor.uncurry.obj
        (Codiagonal.obj (constantColumns (rowCells C)))))) _
    have hρ : IsComponentEquivalence (pointValue (movedCurves r.hom _ ≫ R) ≫ asRow C) := by
      have h := (isComponentEquivalence_pointValue_baseRead hC he' hR').iso_comp (inv qB)
      rwa [← comp_pointValue, Category.assoc, IsIso.inv_hom_id_assoc] at h
    let m := curvesMap qU ≫ movedCurves r.hom _
    have hm : (m ≫ W₁) ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
      rw [Category.assoc, hW₁, ← Category.assoc, pointFrom_unique (m ≫ pointFrom _)]
    have hα' : IsComponentEquivalence (headedValue (movedCurves r.hom _ ≫ W₁)
        (movedCurves_head hW₁ r.hom)) := by
      have h₁ := isHomotopic_headedPoint_readHeaded hT hg he hm
        (H₁ := Functor.whiskerRight m (tensorRight (Δ[1] : SSet.{0})) ≫ H₁)
        (fun d ↦ (SSet.ι₀_comp_assoc (m.app d) _).trans ((congrArg (m.app d ≫ ·) (hH₁₀ d)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (congrArg (fun t ↦ NatTrans.app t d) (Category.assoc _ _ _ |>.trans
              (curvesMap_movedCurves_strictHom r _)))))))
        (fun d ↦ (SSet.ι₁_comp_assoc (m.app d) _).trans (congrArg (m.app d ≫ ·) (hH₁₁ d)))
        (by rw [Category.assoc, hH₁, ← Category.assoc, pointFrom_unique (_ ≫ pointFrom _)])
      have h := (((hv.comp_isWeakEquivalence hrw).of_isHomotopic h₁.symm)).iso_comp (inv qU)
      rwa [← comp_headedPoint_eq (movedCurves r.hom _ ≫ W₁) (movedCurves_head hW₁ r.hom) _ hm qU
        ((comp_pointValue _ _).trans (congrArg pointValue (Category.assoc _ _ _).symm)),
        IsIso.inv_hom_id_assoc] at h
    let n := movedCurves r.hom (lifts (proj C) w)
    refine (isComponentEquivalence_pinnedValue_of_track hC (fun L ↦ ?_) hρ
      (movedCurves r.hom _ ≫ W₁) (movedCurves_head hW₁ r.hom) ?_ hα'
      (H := Functor.whiskerRight n (tensorRight (Δ[1] : SSet.{0})) ≫ H) _ _
      (fun d ↦ (SSet.ι₀_comp_assoc (n.app d) _).trans ((congrArg (n.app d ≫ ·) (hH₀ d)).trans ?_))
      (fun d ↦ (SSet.ι₁_comp_assoc (n.app d) _).trans (congrArg (n.app d ≫ ·) (hH₁' d)))
      (by rw [Category.assoc, hH, ← Category.assoc, pointFrom_unique (_ ≫ pointFrom _)]) ?_).1
    · rw [← Category.assoc, ← movedCurves_curvesMap, Category.assoc, hRw, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ _) (NatTrans.ext (funext fun d ↦ whiskerRight_fst _ _))
    · rw [Category.assoc, hW₁t, ← Category.assoc, movedCurves_curvesMap, Category.assoc]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W₁.app d) (congrArg
        (fun t ↦ NatTrans.app t d) (movedCurves_curvesMap r.hom _))).trans (Category.assoc _ _ _))
    · rw [Category.assoc, hHt]
      refine NatTrans.ext (funext fun d ↦ ?_)
      change (_ ▷ _) ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ _ ≫ R.app d =
        (α_ _ _ _).hom ≫ _ ◁ _ ≫ _ ▷ _ ≫ R.app d
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  exact (hover.π₀_mk_eq s).trans ((hα.π₀_mk_eq _).trans
    ((HigherCat.Bridge.π₀_mk_app_eq (readHeaded hg) hy.symm).trans (hr.π₀_mk_eq y)))

end CircleValue

end FusionFieldTheory
