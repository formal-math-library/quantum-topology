/-
The value of a selected fixed point at the standard disc is the label of the disc.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Disc
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointClass

/-!
# The value at the birth disc

The moved theory of a selected fixed point has the selected corner at its minimum, so the oriented
theory of the fixed point has at the standard disc, in the target, the component of the square of
the label of the disc.

## Main results

* `FusionFieldTheory.SelectedFixedPoint.π₀_mk_strictHom_moved_minimum`: the value at the minimum.
* `FusionFieldTheory.SelectedPointData.exists_birth_square`: **the value at the standard disc.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat HigherCat.NUpleSimplicialSpace
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeVertex)
open TensorCat.TCPresentation (doubleArrowMap)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open FusionFieldTheory.Extension (Signs minimumMember squareMember)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

/-- The index of a square of the plane with one label is that of a 2-morphism. -/
theorem discIndex_place :
    (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌) =
      (appendZeroFunctor 2 1).obj CobordismLow.Local.unitIndex :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- An equality of indices with one label acts as one of the indices of its degree. -/
theorem uncurry_map_eqToHom {n : ℕ} (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) {m : SegalGamma}
    {K K' : (Fin n → SimplexCategory)ᵒᵖ} (h : ((m, K) : SegalGamma × _) = (m, K')) :
    (Functor.uncurry.obj F).map (eqToHom h) = (F.obj m).map (eqToHom (congrArg Prod.snd h)) := by
  obtain rfl : K = K' := congrArg Prod.snd h
  simp

/-- Equalities of indices of a truncation act as equalities of indices through maps. -/
theorem map_eqToHom_truncated {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y)
    {K K' : Fin 2 → SimplexCategory} (h : op K = op K') {J : Fin 3 → SimplexCategory}
    (hJ : J = (appendZeroFunctor 2 1).obj K) (hJ' : J = (appendZeroFunctor 2 1).obj K')
    (x : (((truncation 2 1).obj X).obj (op K)) _⦋0⦌) :
    (Y.map (eqToHom hJ').op).app (op ⦋0⦌) ((((truncation 2 1).map f).app (op K')).app (op ⦋0⦌)
      ((((truncation 2 1).obj X).map (eqToHom h)).app (op ⦋0⦌) x)) =
      (Y.map (eqToHom hJ).op).app (op ⦋0⦌)
        ((((truncation 2 1).map f).app (op K)).app (op ⦋0⦌) x) := by
  obtain rfl : K = K' := op_injective h
  simp

/-- The strict value at the image of a simplex is in the component of the unit of the image of the
value there. -/
theorem π₀_mk_strictHom_map {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (φ : coherentNat F G _⦋0⦌) {d d' : J} (e : d ⟶ d')
    (q : (F.obj d) _⦋0⦌) :
    SSet.π₀.mk (((strictHom φ).app d').app (op ⦋0⦌) ((F.map e).app (op ⦋0⦌) q)) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit G).app d').app (op ⦋0⦌)
        ((G.map e).app (op ⦋0⦌) ((coherentNat.evalAt d q).app (op ⦋0⦌) φ))) := by
  have h₁ := congrArg (fun t : F.obj d ⟶ (Canon.InjectiveReplacement.obj G).obj d' ↦
    t.app (op ⦋0⦌) q) ((strictHom φ).naturality e)
  have h₂ := congrArg (fun t : G.obj d ⟶ (Canon.InjectiveReplacement.obj G).obj d' ↦
    t.app (op ⦋0⦌) ((coherentNat.evalAt d q).app (op ⦋0⦌) φ))
    ((Canon.InjectiveReplacement.unit G).naturality e)
  simp only [NatTrans.comp_app_apply] at h₁ h₂
  rw [h₁, h₂, ← SSet.mapπ₀_mk, π₀_mk_strictHom_app hG φ d q, SSet.mapπ₀_mk]

/-- **The oriented disc is in the component of the minimum of the first births.** -/
theorem π₀_mk_squareMember_orientedDisc :
    SSet.π₀.mk (squareMember.app (op ⦋0⦌) orientedDisc) = SSet.π₀.mk minimumMember := by
  refine Eq.trans ?_ Extension.π₀_mk_lowerMember
  exact Eq.symm ((SSet.mapπ₀_mk squareMember _).symm.trans ((congrArg (SSet.mapπ₀ squareMember)
    (Extension.π₀_mk_signMap_shearedLower_minimum discExtremum)).trans
      (SSet.mapπ₀_mk squareMember _)))

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (vect k) E}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (hempty : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)

omit [IsAlgClosed k] in
include hcut hempty in
/-- **The moved theory has the selected corner at its minimum.** -/
theorem SelectedPointData.π₀_mk_strictHom_moved_minimum
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {x : (A.obj (1 : ℕ)).Obj} (S' : SelectedFixedPoint ι u π S.plane S.plane_restrict x) :
    SSet.π₀.mk (((strictHom S'.moved).app _).app (op ⦋0⦌) minimumMember) =
      SSet.π₀.mk (cornerBox S.corner) := by
  obtain ⟨hW, hWcap⟩ := Extension.π₀_mk_strictVertex_selectedCap_eq S'.moved hD₃ hcut hempty
    S.plane_regular S.plane_restrict S'.moved_cuts S'.moved_empty S'.half_eq S'.half_class
    S.plane_cap
  obtain ⟨k', hk', -, harr⟩ := Extension.exists_selectedMinimum S'.moved hD₃ hWcap S.square_image
  have e := Extension.imageAt_eq_value_minimumMember hk'
  have h := congrArg (fun t => (HoArrow.map ((pinnedι
    (diagramCells (model (D ⋙ truncation 2 1)))).app (op ⦋1⦌)) t).edgeClass) harr
  simp only [HoArrow.map_ofEdge, HoArrow.edgeClass_ofEdge] at h
  exact (congrArg SSet.π₀.mk e).symm.trans (h.trans (congrArg SSet.π₀.mk S.square_image))

include hcut hempty in
/-- **The value at the standard disc.** The oriented theory of a selected fixed point has at the
standard disc, in the target, the component of the square of the label `s` of the disc, to which
every transpose of the selected label is right adjoint. -/
theorem SelectedPointData.exists_birth_square
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    ∃ (Q : FinBimodCat k (vect k) (vect k)) (cQ : FinBimodCat.Composite c T.evaluation Q)
      (s : regular (vect k) ⟶ Q),
      (∀ {x : (A.obj (1 : ℕ)).Obj} (S' : SelectedFixedPoint ι u π S.plane S.plane_restrict x),
        SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
              ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
                orientedDisc).app (op ⦋0⦌) S'.oriented))) =
        SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one (regular (vect k))) (P.one Q))
          (P.two s))) ∧
      S.cap.reading.two s = (S.cap.reading.unit (vect k)).hom ≫ S.selection.cap.unit ≫
        (S.cap.reading.comp cQ).hom ∧
      ∀ (T' : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [T'.functor.Linear k],
        (∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
          (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (T'.functor.obj Y) ≫
            (S.cap.reading.unit (vect k)).hom) →
        Nonempty (Bicategory.Adjunction s (T'.functor.obj S.selection.label)) := by
  obtain ⟨Q, cQ, s, hbox, hs, hadj⟩ := S.exists_disc_square
  refine ⟨Q, cQ, s, fun {x} S' => ?_, hs, hadj⟩
  let C := D ⋙ truncation 2 1
  let ν : C ⟶ A ⋙ truncation 2 1 := Functor.whiskerRight ι (truncation 2 1)
  let c₂ : CobordismLow.Local.Index 2 := CobordismLow.Local.Index.mk 1 (cellIndex 1 1)
  let e : discIndex ⟶ c₂ := eqToHom Extension.cubeCell_eq_cell
  let v : ((Functor.uncurry.obj C).obj discIndex) _⦋0⦌ :=
    (coherentNat.evalAt discIndex orientedDisc).app (op ⦋0⦌) S'.oriented
  let unit := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  -- the moved and the oriented theory share their values
  have hclass : SSet.π₀.mk (mapSpace.ofHom (strictHom S'.moved)) =
      SSet.π₀.mk (mapSpace.ofHom (strictHom S'.oriented)) := by
    rw [ofHom_strictHom, ofHom_strictHom, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, S'.moved_class]
  have hcorner : SSet.π₀.mk (cornerBox S.corner) =
      SSet.π₀.mk ((unit.app c₂).app (op ⦋0⦌) (((Functor.uncurry.obj C).map e).app (op ⦋0⦌) v)) := by
    refine (S.π₀_mk_strictHom_moved_minimum hcut hempty S').symm.trans ?_
    refine (TwoDim.π₀_app_eq_of_π₀_ofHom_eq hclass c₂ minimumMember).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((strictHom S'.oriented).app c₂))
      π₀_mk_squareMember_orientedDisc.symm).trans (SSet.mapπ₀_mk _ _))).trans ?_
    exact π₀_mk_strictHom_map hK S'.oriented e orientedDisc
  -- in the target
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (cellIndex 1 1)
  let w : ((C.obj (1 : ℕ)).obj K) _⦋0⦌ := ((Functor.uncurry.obj C).map e).app (op ⦋0⦌) v
  have hmodel : SSet.π₀.mk ((((Extension.modelMap ν).app oneLabel).app K).app (op ⦋0⦌)
        ((((Extension.toModel C).app oneLabel).app K).app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((((Extension.toModel (A ⋙ truncation 2 1)).app oneLabel).app K).app (op ⦋0⦌)
        (((ν.app oneLabel).app K).app (op ⦋0⦌) w)) := by
    refine congrArg SSet.π₀.mk ?_
    exact congrArg (fun t => ((t.app oneLabel).app K).app (op ⦋0⦌) w)
      (Extension.toModel_modelMap ν)
  have hcorner' : SSet.π₀.mk (cornerBox S.corner) =
      SSet.π₀.mk ((((Extension.toModel C).app oneLabel).app K).app (op ⦋0⦌) w) := hcorner
  have hA : SSet.π₀.mk (((ν.app oneLabel).app K).app (op ⦋0⦌) w) =
      SSet.mapπ₀ (((Dualizable.truncationCells (A.obj (1 : ℕ))).hom.app (op ⦋1⦌)).app (op ⦋1⦌))
        (SSet.π₀.mk (((A.obj (1 : ℕ)).map (cellPlaceInv (n := 1) ⦋1⦌ ⦋1⦌).op).app (op ⦋0⦌)
          (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one (regular (vect k))) (P.one Q))
            (P.two s)))) := by
    refine (Extension.isWeakEquivalence_toModel (C := A ⋙ truncation 2 1) oneLabel
      K).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (hmodel.symm.trans ?_)
    refine Eq.trans ?_ hbox
    exact (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (((Extension.modelMap ν).app oneLabel).app K)) hcorner'.symm).trans
        (SSet.mapπ₀_mk _ _))
  let X := A.obj (1 : ℕ)
  let back : (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌) ⟶
      (appendZeroFunctor 2 1).obj (cellIndex 1 1) :=
    eqToHom (funext fun i => by fin_cases i <;> rfl)
  replace hA := congrArg (SSet.mapπ₀ (X.map back.op)) hA
  replace hA := (SSet.mapπ₀_mk (X.map back.op) _).symm.trans (hA.trans
    ((congrArg (SSet.mapπ₀ (X.map back.op)) (SSet.mapπ₀_mk _ _)).trans
      (SSet.mapπ₀_mk (X.map back.op) _)))
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (hA.trans (congrArg SSet.π₀.mk ?_))
  · exact (map_eqToHom_truncated (ι.app (1 : ℕ)) (congrArg Prod.snd Extension.cubeCell_eq_cell)
      discIndex_place (funext fun i ↦ by fin_cases i <;> rfl) v).symm.trans (congrArg
        (fun t : (Functor.uncurry.obj C).obj discIndex ⟶ (Functor.uncurry.obj C).obj c₂ ↦
          (X.map back.op).app (op ⦋0⦌) (((ν.app (1 : ℕ)).app K).app (op ⦋0⦌)
            (t.app (op ⦋0⦌) v)))
        (uncurry_map_eqToHom C Extension.cubeCell_eq_cell).symm)
  · refine (map_map_app X _ _ _).trans ((map_map_app X _ _ _).trans ?_)
    refine (congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) _)
      (funext fun i => ?_)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (X.map_id _) (op ⦋0⦌)) _)
    fin_cases i <;>
      (simp only [back, Pi.comp_apply, Extension.eqToHom_index_apply]; rfl)

end FusionFieldTheory
