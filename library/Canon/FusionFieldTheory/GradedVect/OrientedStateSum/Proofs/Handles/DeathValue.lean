/-
The value of a selected fixed point at the reversed disc is the label right adjoint to the disc.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.DeathSquare
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OuterVertices

/-!
# The value at the death disc

The lower and the upper side of the moved theory of a selected fixed point are adjoint edges, over
its values at the standard and at the reflected disc.  The first is the square of the label `s`
of the disc, so by uniqueness of adjoints the second is the square of a label right adjoint to
`s`.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_disc_squares`: **the values at both discs.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat HigherCat.NUpleSimplicialSpace
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeVertex edgeRows edgeColumns
  isSymmetricMonoidalComplete_edge_model)
open TensorCat.TCPresentation (doubleArrowMap)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open FusionFieldTheory.Extension (Signs squareMember targetMap lowerEdge upperEdge boundarySlices)
open Canon (mapSpace)
open FusionFieldTheory.Handles (labelSquare squareEdge modelEdges)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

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
include hC in
/-- A theory reads an edge whose square is its value at a square member as that value. -/
theorem π₀_mk_edge_eq_squareEdge
    {W W' : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    (hW : SSet.π₀.mk W = SSet.π₀.mk W')
    {σ : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (CobordismLow.Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌}
    {q : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌}
    (hσ : SSet.π₀.mk σ = SSet.π₀.mk (squareMember.app (op ⦋0⦌) q))
    (e : levelPoint (diagramCells (CobordismGeneral.Values.fixIndex (.mk 1) 2 ⋙
      CobordismGeneral.Values.lastThree 0 ⋙ model D)) 1)
    (he : (Extension.squareReading D).app (op ⦋0⦌) (CobordismGeneral.Values.planeEdge e) =
      ((strictHom W).app _).app (op ⦋0⦌) σ) :
    SSet.π₀.mk e = SSet.π₀.mk (squareEdge D
      (((Functor.uncurry.obj (D ⋙ truncation 2 1)).map (eqToHom Extension.cubeCell_eq_cell)).app
        (op ⦋0⦌) ((coherentNat.evalAt discIndex q).app (op ⦋0⦌) W'))) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj (D ⋙ truncation 2 1)).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  let c₂ : CobordismLow.Local.Index 2 := CobordismLow.Local.Index.mk 1 (cellIndex 1 1)
  have hclass : SSet.π₀.mk (mapSpace.ofHom (strictHom W)) =
      SSet.π₀.mk (mapSpace.ofHom (strictHom W')) := by
    rw [ofHom_strictHom, ofHom_strictHom, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hW]
  refine Handles.π₀_mk_squareEdge_of_squareReading e _ ?_
  refine (congrArg SSet.π₀.mk he).trans ?_
  refine (TwoDim.π₀_app_eq_of_π₀_ofHom_eq hclass c₂ σ).trans ?_
  refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((strictHom W').app c₂))
    hσ).trans (SSet.mapπ₀_mk _ _))).trans ?_
  exact π₀_mk_strictHom_map hK W' (eqToHom Extension.cubeCell_eq_cell) q

/-- The image of a value at the discs as a square of the target. -/
theorem map_discSquare (ι : D ⟶ A)
    (v : ((Functor.uncurry.obj (D ⋙ truncation 2 1)).obj discIndex) _⦋0⦌)
    (h : (appendZeroFunctor 2 1).obj (cellIndex 1 1) =
      (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌)) :
    ((A.obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌) v)) =
      (((ι.app (1 : ℕ)).app (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (((Functor.uncurry.obj (D ⋙ truncation 2 1)).map (eqToHom Extension.cubeCell_eq_cell)).app
          (op ⦋0⦌) v)) := by
  have hT := map_eqToHom_truncated (ι.app (1 : ℕ))
    (congrArg Prod.snd Extension.cubeCell_eq_cell) (h.trans discIndex_place) rfl v
  refine (map_map_app (A.obj (1 : ℕ)) _ _ _).trans ?_
  refine Eq.trans ?_ (hT.symm.trans ?_)
  · rw [eqToHom_trans]
    rfl
  · rw [uncurry_map_eqToHom]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((A.obj (1 : ℕ)).map_id _) (op ⦋0⦌)) _

omit [IsAlgClosed k] in
include hcut hempty in
/-- **The value at the reflected disc.** When the oriented theory of a selected fixed point has at
the standard disc the square of `s`, it has at the reflected disc the square of every label right
adjoint to `s`. -/
theorem SelectedPointData.π₀_mk_reversed_square (hA : IsSymmetricMonoidalComplete A)
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
    {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)
    {x : (A.obj (1 : ℕ)).Obj} (S' : SelectedFixedPoint ι u π S.plane S.plane_restrict x)
    (hs : SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
              ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
                orientedDisc).app (op ⦋0⦌) S'.oriented))) =
        SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one (regular (vect k))) (P.one Q))
          (P.two s))) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
              ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
                reversedDisc).app (op ⦋0⦌) S'.oriented))) =
      SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one Q) (P.one (regular (vect k))))
        (P.two t)) := by
  obtain ⟨hW, hWcap⟩ := Extension.π₀_mk_strictVertex_selectedCap_eq S'.moved hD₃ hcut hempty
    S.plane_regular S.plane_restrict S'.moved_cuts S'.moved_empty S'.half_eq S'.half_class
    S.plane_cap
  obtain ⟨k', hk', hcol, harr⟩ :=
    Extension.exists_selectedMinimum S'.moved hD₃ hWcap S.square_image
  have hend := Extension.endOf_upperEdge_eq S'.moved S'.moved_empty
  obtain ⟨adjd⟩ := S.sides S'.moved S'.moved_cuts S'.moved_empty k' hk' hcol harr hend
  let hZ := isSymmetricMonoidalComplete_edge_model hA
  let M := targetMap (isSymmetricMonoidalComplete_edge_model hD₃) hZ (modelEdges ι) oneLabel
  let X := A.obj (1 : ℕ)
  have hp : (appendZeroFunctor 2 1).obj (cellIndex 1 1) =
      (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌) :=
    funext fun i => by fin_cases i <;> rfl
  -- an edge of the moved theory in the target
  have himage : ∀ {σ} {q : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌}
      (e : levelPoint (diagramCells (CobordismGeneral.Values.fixIndex (.mk 1) 2 ⋙
        CobordismGeneral.Values.lastThree 0 ⋙ model D)) 1) {p p'}
      (hx : startOf e = p) (hy : endOf e = p'),
      SSet.π₀.mk σ = SSet.π₀.mk (squareMember.app (op ⦋0⦌) q) →
      (Extension.squareReading D).app (op ⦋0⦌) (CobordismGeneral.Values.planeEdge e) =
        ((strictHom S'.moved).app _).app (op ⦋0⦌) σ →
      SSet.π₀.mk (mapPoint (pinnedι _) (M.map (valueArr
        (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
        (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃)) e hx hy)).edge) =
      SSet.π₀.mk (squareEdge A ((X.map (eqToHom hp).op).app (op ⦋0⦌)
        ((X.map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
              ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
                q).app (op ⦋0⦌) S'.oriented))))) := by
    intro σ q e p p' hx hy hσ he
    let φ := Bridge.cellsMap 1 ((modelEdges ι).app oneLabel)
    have hedge : mapPoint (pinnedι _) (M.map (valueArr
        (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
        (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃)) e hx hy)).edge =
        mapPoint φ e :=
      (mapPoint_pinnedMap φ _).trans (congrArg (mapPoint φ) (mapPoint_pinnedι_pinAt e))
    refine (congrArg SSet.π₀.mk hedge).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _)
      (π₀_mk_edge_eq_squareEdge (hC := hC) S'.moved_class hσ e he)).trans
        (SSet.mapπ₀_mk _ _))).trans ?_
    exact congrArg SSet.π₀.mk ((Handles.modelEdges_squareEdge ι _).trans
      (congrArg (squareEdge A) (map_discSquare ι _ hp).symm))
  have hlower := himage (lowerEdge (boundarySlices S'.moved)) rfl rfl
    (Extension.π₀_mk_lowerMember.trans π₀_mk_squareMember_orientedDisc.symm)
    (Extension.squareReading_planeEdge_lowerEdge S'.moved)
  have hupper := himage (upperEdge (boundarySlices S'.moved))
    (Extension.startOf_upperEdge (boundarySlices S'.moved)) hend
    (Extension.π₀_mk_upperMember.trans π₀_mk_maximumMember.symm)
    (Extension.squareReading_planeEdge_upperEdge S'.moved)
  -- a model of the square of a label
  have hlabel : ∀ {M' N' : FinBimodCat k (vect k) (vect k)} (f : M' ⟶ N') {z},
      SSet.π₀.mk z = SSet.π₀.mk (objMap (doubleArrowMap X (P.one M') (P.one N')) (P.two f)) →
        SSet.π₀.mk (squareEdge A ((X.map (eqToHom hp).op).app (op ⦋0⦌) z)) =
          SSet.π₀.mk (squareEdge A (labelSquare P f)) := fun f z hz => by
    have h := (SSet.mapπ₀_mk (X.map (eqToHom hp).op) z).symm.trans
      ((congrArg (SSet.mapπ₀ (X.map (eqToHom hp).op)) hz).trans (SSet.mapπ₀_mk _ _))
    let u₁ := ((CobordismLow.Local.model A).map
      (eqToHom CobordismGeneral.Values.planeEdgeIndex.symm))
    let u₀ := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)).app
      ((CobordismGeneral.Slices.appendLast 2).obj
        (CobordismLow.Local.Index.mk 1 (cellIndex 1 1)))
    exact (SSet.mapπ₀_mk (u₀ ≫ u₁) _).symm.trans
      ((congrArg (SSet.mapπ₀ (u₀ ≫ u₁)) h).trans (SSet.mapπ₀_mk (u₀ ≫ u₁) _))
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  obtain ⟨a', b', f, f', ⟨adj'⟩, hf, hf'⟩ := Handles.exists_adjunction_labelSquare P hA
    FinTensorCat.isSeparable_vect FinTensorCat.isSeparable_vect adj
  have hw := Handles.π₀_mk_squareEdge_injective (hupper.symm.trans
    ((Handles.π₀_pinnedι_eq_of_adjunctions (M.mapAdjunction adjd) adj'
      (hlower.trans ((hlabel s hs).trans hf.symm))).trans hf'))
  let back := X.map (eqToHom hp.symm).op
  have h := (SSet.mapπ₀_mk back _).symm.trans ((congrArg (SSet.mapπ₀ back) hw).trans
    (SSet.mapπ₀_mk back _))
  have hcancel : ∀ z, (X.map (eqToHom hp.symm).op).app (op ⦋0⦌)
      ((X.map (eqToHom hp).op).app (op ⦋0⦌) z) = z := fun z => by
    rw [eqToHom_op, eqToHom_op]
    exact Handles.map_eqToHom_app_cancel X _ _ z
  exact (congrArg SSet.π₀.mk (hcancel _)).symm.trans
    (h.trans (congrArg SSet.π₀.mk (hcancel _)))

include hcut hempty in
/-- **The values at both discs.** The oriented theory of a selected fixed point has at the standard
disc, in the target, the square of the label `s` of the disc, to which every transpose of the
selected label is right adjoint, and at the reflected disc the square of every label right
adjoint to `s`. -/
theorem SelectedPointData.exists_disc_squares (hA : IsSymmetricMonoidalComplete A)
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
      (∀ {x : (A.obj (1 : ℕ)).Obj} (S' : SelectedFixedPoint ι u π S.plane S.plane_restrict x)
        {t : Q ⟶ regular (vect k)}, Nonempty (Bicategory.Adjunction s t) →
        SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
          ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
            (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
              ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
                reversedDisc).app (op ⦋0⦌) S'.oriented))) =
        SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one Q) (P.one (regular (vect k))))
          (P.two t))) ∧
      ∀ (T' : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [T'.functor.Linear k],
        (∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
          (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (T'.functor.obj Y) ≫
            (S.cap.reading.unit (vect k)).hom) →
        Nonempty (Bicategory.Adjunction s (T'.functor.obj S.selection.label)) := by
  obtain ⟨Q, cQ, s, hbirth, hs, hadj⟩ := S.exists_birth_square hcut hempty
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have := Boundary.isSemisimple_composite_evaluation T S.cap.reading S.selection.cap hE
    (Dualizable.exists_eq_smul_id_product T hV.scalar
      (Dualizable.exists_eq_smul_id_mop hV.scalar)) hV.scalar cQ
  exact ⟨Q, cQ, s, hbirth, hs, fun S' _ ⟨adj⟩ =>
    S.π₀_mk_reversed_square hcut hempty hA adj S' (hbirth S'), hadj⟩

end FusionFieldTheory
