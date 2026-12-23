import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.Noncompact.Proofs.Caps.CapExistence
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.BendReading
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CornerPairs
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.UpperReading

/-!
# The objects with a good cap are those with a cap in the truncation of the model

For a target whose objects have duals, a theory on the lower half of the cut circle gives an
object, the two points of its lower elbow and the morphism of this elbow, which is bending.  A
corner with a universal cap over it makes the morphism of its right short edge right adjoint to
that morphism, and this edge carries a good pairing exactly when the morphism is universal.  So
the objects with a good cap are the objects with a cap.

## Main definitions and results

* `CobordismProgram.Noncompact.lowerPair`, `lowerUnit`, `lowerHom`, `baseValue`
* `CobordismProgram.Noncompact.exists_adjHom_of_cap`
* `CobordismProgram.Noncompact.mk_mem_capObjects_iff_hasCap`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow CobordismLow.DimensionTwo.DualPart CobordismLow.Slices
open CobordismLow.DimensionOne (IsUniversalArrow)
open CobordismLow.Local (part part_mono pairCorner cornerLeft cornerSides cornerLeft_le
  cornerSides_le cornerBoundary_le capClasses)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Noncompact

section Objects

/-- The point of an object, by any map to the index of objects. -/
theorem cellPoint_toTruncObj {X : NUpleSimplicialSpace.{0} 2} (x : X.Obj)
    (g : DimensionTwo.DualPart.cellIndex 0 0 ⟶ zeroIndex 2) :
    cellPoint (toTruncObj X x) = (X.map g.op).app (op ⦋0⦌) x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _).symm (op ⦋0⦌))
    (toTruncObj X x)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _).symm (op ⦋0⦌)) x).trans ?_
  exact congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) x)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- Objects joined by an invertible 1-morphism are isomorphic. -/
theorem nonempty_iso_of_isInvertible {m : SegalGamma}
    {A B : hoCat ((C ⋙ truncation 1 1).obj m)} {a b : LabelBicat hC m}
    (ha : a.mark = cellPoint A.as) (hb : b.mark = cellPoint B.as) {j : a ⟶ b}
    (hj : IsInvertible j) : Nonempty (A ≅ B) := by
  obtain ⟨f, hf⟩ := exists_morphism (H := hasCompleteCells hC m) j ha hb
  have := hf.isInvertible_iff.1 hj
  exact ⟨asIso f⟩

include hC in
/-- Objects with points in one component are isomorphic. -/
theorem nonempty_iso_of_π₀_eq {m : SegalGamma} {A B : hoCat ((C ⋙ truncation 1 1).obj m)}
    (h : SSet.π₀.mk (cellPoint A.as) = SSet.π₀.mk (cellPoint B.as)) : Nonempty (A ≅ B) := by
  obtain ⟨j, hj⟩ := exists_invertible_of_π₀_eq (hC := hC) (k := m)
    (a := ⟨cellPoint A.as⟩) (b := ⟨cellPoint B.as⟩) h
  exact nonempty_iso_of_isInvertible hC rfl rfl hj

include hC in
/-- The images of the objects over no label are isomorphic. -/
theorem nonempty_iso_of_isUnit {U U' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}
    (hU : ∃ u : hoCat ((C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty
      (U ≅ (hoCat.map ((C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj u))
    (hU' : ∃ u : hoCat ((C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty
      (U' ≅ (hoCat.map ((C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) :
    Nonempty (U ≅ U') := by
  obtain ⟨u, ⟨i⟩⟩ := hU
  obtain ⟨u', ⟨i'⟩⟩ := hU'
  have := subsingleton_π₀_gammaZero hC (op (DimensionTwo.DualPart.cellIndex 0 0))
  obtain ⟨k⟩ := nonempty_iso_of_π₀_eq hC (m := ((0 : ℕ) : SegalGamma)) (A := u) (B := u')
    (Subsingleton.elim
      (α := SSet.π₀ ((C.obj (0 : ℕ)).obj (op (DimensionTwo.DualPart.cellIndex 0 0)))) _ _)
  exact ⟨i ≪≫ (hoCat.map _).mapIso k ≪≫ i'.symm⟩

end Objects

/-- Renaming the target by an isomorphism keeps universality. -/
theorem isUniversalArrow_comp_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {T : hoCat (A.obj (2 : ℕ))} {U U' : hoCat (A.obj (1 : ℕ))}
    (f : (foldFunctor A).obj T ⟶ U) (i : U ⟶ U') [IsIso i] :
    IsUniversalArrow A (f ≫ i) ↔ IsUniversalArrow A f := by
  constructor <;> intro h
  · exact h.of_iso (Iso.refl T) (asIso i).symm (by simp)
  · exact h.of_iso (Iso.refl T) (asIso i) (by simp)

section Lower

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (ux : colouredFields lowerDirections ⟶ Local.model C)

/-- The two middle points of a theory on the lower half, as an object over two labels. -/
def lowerPair : hoCat ((modelTarget C ⋙ truncation 1 1).obj (2 : ℕ)) :=
  hoCat.mk (readPoint (X := (modelTarget C).obj (2 : ℕ)) (curveCell ux
    (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerEnds.1)))

/-- The start of the lower elbow, as an object. -/
def lowerUnit : hoCat ((modelTarget C ⋙ truncation 1 1).obj (1 : ℕ)) :=
  hoCat.mk (readPoint (X := (modelTarget C).obj (1 : ℕ)) (startOf
    (W := ((modelTarget C).obj (1 : ℕ)).cells 1) (curveCell ux
      (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1))))

/-- The value of a theory on the lower half at the point, as an object. -/
def baseValue : hoCat ((modelTarget C ⋙ truncation 1 1).obj (1 : ℕ)) :=
  hoCat.mk (toTruncObj ((modelTarget C).obj (1 : ℕ)) ((ux.app (objectIndex 2)).app (op ⦋0⦌)
    (fieldPointVertex (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections))))

/-- The lower elbow starts at the unit. -/
theorem startOf_lowerCell :
    startOf (W := ((modelTarget C).obj (1 : ℕ)).cells 1) (curveCell ux
      (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1)) =
      cellPoint (lowerUnit ux).as :=
  (cellPoint_readPoint (X := (modelTarget C).obj (1 : ℕ)) _).symm

/-- The lower elbow ends at the product of the values at the two points. -/
theorem endOf_lowerCell :
    endOf (W := ((modelTarget C).obj (1 : ℕ)).cells 1) (curveCell ux
      (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1)) =
      cellPoint ((foldFunctor (modelTarget C ⋙ truncation 1 1)).obj (lowerPair ux)).as := by
  refine (endOf_curveCell_lower ux _).trans (Eq.trans ?_
    (mapPoint_cellPoint ((modelTarget C).map gammaFold) (lowerPair ux).as))
  exact congrArg _ (cellPoint_readPoint (X := (modelTarget C).obj (2 : ℕ)) _).symm

/-- The morphism of the lower elbow. -/
def lowerHom :
    lowerUnit ux ⟶ (foldFunctor (modelTarget C ⋙ truncation 1 1)).obj (lowerPair ux) :=
  cellHom (X := (modelTarget C).obj (1 : ℕ)) _ (startOf_lowerCell ux) (endOf_lowerCell ux)

/-- The point of the value at the point. -/
theorem cellPoint_baseValue :
    cellPoint (baseValue ux).as = curveCell ux (m := 1) (k := 0)
      (fieldPointVertex (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections)) := by
  let g : DimensionTwo.DualPart.cellIndex 0 0 ⟶ zeroIndex 2 := fun _ ↦ SimplexCategory.const _ ⦋0⦌ 0
  refine (cellPoint_toTruncObj (X := (modelTarget C).obj (1 : ℕ)) _ g).trans ?_
  let h : objectIndex 2 ⟶ Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 0 0) := (𝟙 _, g.op)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ux.naturality h) (op ⦋0⦌))
    (fieldPointVertex _)).symm.trans (congrArg ((ux.app _).app (op ⦋0⦌)) ?_)
  refine congrArg (fun t ↦ ((Opens.fieldBord (colouredFrameType lowerDirections)).map t).app
    (op ⦋0⦌) (fieldPointVertex _)) (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

/-- **The first middle point is the point.** -/
theorem nonempty_iso_baseValue (hC : IsSymmetricMonoidalComplete C) :
    Nonempty ((partFunctor (modelTarget C ⋙ truncation 1 1) 0).obj (lowerPair ux) ≅
      baseValue ux) := by
  refine nonempty_iso_of_π₀_eq (C := modelTarget C)
    (Local.isSymmetricMonoidalComplete_curry_model hC) ?_
  let side := interLeft lowerDirections upperDirections
  let b₀ : lowerDirections := ⟨_, baseDirection_mem_lowerDirections⟩
  have hb₀ : side (sideColour 0) = b₀ :=
    Subtype.ext (Subtype.ext (funext (Fin.forall_fin_two.2
      ⟨by simp [side, b₀, sideColour, interLeft, baseDirection],
        by simp [side, b₀, sideColour, interLeft, baseDirection, poleSign]⟩)))
  have hside : ((recolour side).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)
      (fieldPointVertex (sideColour 0)) = fieldPointVertex b₀ := by
    have e : ∀ {Y : Type} [TopologicalSpace Y] (y : Y), fieldPointAt y =
        elementMap (F := colouredFields Y) (d := objectIndex 2) (fieldPointVertex y) :=
      fun y ↦ Local.elementMap_comp _ _
    have h := fieldPointAt_recolour side (sideColour 0)
    rw [e, e, hb₀] at h
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h
      (objectIndex 2)) (op ⦋0⦌)) (𝟙 (objectIndex 2))
    refine Eq.trans ?_ (h'.trans (elementMap_app_id _))
    exact congrArg (((recolour side).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌))
      (elementMap_app_id (F := colouredFields _) (d := objectIndex 2) _).symm
  have hpart : ((Opens.fieldBord (colouredFrameType lowerDirections)).map
      (curveArrow (SegalGamma.segalMorphism 2 0) (𝟙 ⦋0⦌))).app (op ⦋0⦌)
        (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerEnds.1) =
      ((recolour side).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌) (capEndVertex 0) := by
    have e : curveArrow (SegalGamma.segalMorphism 2 0) (𝟙 ⦋0⦌) =
        DimensionOne.segalIndex 2 0 0 :=
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦
        Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))
    rw [e]
    refine (capEnds_lower (DimensionOne.segalIndex 2 0 0)).symm.trans ?_
    refine congrArg (((recolour side).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (coprod.inl_desc (elementMap _) (elementMap _)) _) (op ⦋0⦌))
        (DimensionOne.segalIndex 2 0 0)).trans ?_
    refine congrArg (((Opens.fieldBord _).map (DimensionOne.segalIndex 2 0 0)).app (op ⦋0⦌)) ?_
    refine (congrArg (fun t : ⦋0⦌ ⟶ ⦋0⦌ ↦
      ((Opens.fieldBord (colouredFrameType SideDirections)).obj
        (DimensionOne.Index.mk 2 0)).map t.op
        (restrictColour capEndsFamily capEndsFamily_mem))
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans ?_
    exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ (op ⦋0⦌)) _
  refine (congrArg SSet.π₀.mk
    ((mapPoint_cellPoint ((modelTarget C).map (SegalGamma.segalMorphism 2 0))
      (lowerPair ux).as).symm.trans ((congrArg _ (cellPoint_readPoint
        (X := (modelTarget C).obj (2 : ℕ)) _)).trans
          ((mapPoint_curveCell ux (SegalGamma.segalMorphism 2 0) _).trans
            (congrArg (curveCell ux) hpart))))).trans ?_
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (cellPoint_baseValue ux)).symm
  rw [← hside]
  let f := (recolour side).app (DimensionOne.Index.mk 1 0) ≫
    (Opens.fieldBord (colouredFrameType lowerDirections)).map (cellRead 1 0) ≫
      ux.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 0 0))
  exact (SSet.mapπ₀_mk f (capEndVertex 0)).symm.trans
    ((congrArg (SSet.mapπ₀ f) π₀_mk_capEndVertex_zero).trans (SSet.mapπ₀_mk f _))

/-- The lower elbow starts at the image of an object over no label. -/
theorem exists_iso_unit_lowerUnit :
    ∃ u : hoCat ((modelTarget C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty (lowerUnit ux ≅
      (hoCat.map ((modelTarget C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj
        u) := by
  let f := lowerCircle.comp (circlePoint 0)
  let q := curveCell ux (((recolour f).app _).app (op ⦋0⦌)
    (((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 1 ≫
      ((SegalGamma.ofFun (m' := 0) ![0], 𝟙 _) :
        DimensionOne.Index.mk 1 0 ⟶ DimensionOne.Index.mk 0 0))).app (op ⦋0⦌) openLowerVertex.1))
  refine ⟨hoCat.mk (readPoint (X := (modelTarget C).obj (0 : ℕ)) q),
    ⟨eqToIso (congrArg hoCat.mk (cellPoint_injective ((startOf_lowerCell ux).symm.trans ?_)))⟩⟩
  refine Eq.trans ?_ (mapPoint_cellPoint ((modelTarget C).map _) _)
  refine Eq.trans ?_ (congrArg _ (cellPoint_readPoint (X := (modelTarget C).obj (0 : ℕ)) q).symm)
  refine (levelMap_curveCell ux _ _).trans (Eq.trans (congrArg (curveCell ux) ?_)
    (mapPoint_curveCell ux _ _).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((recolour f).naturality (DimensionOne.endArrow 1)) (op ⦋0⦌)) openLowerVertex.1).symm.trans
    ((congrArg (((recolour f).app _).app (op ⦋0⦌)) map_lowerElbow_start).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((recolour f).naturality DimensionOne.unitArrow) (op ⦋0⦌)) _))

/-- The arrow of a pairing with the points of the lower elbow starts at their fold. -/
theorem startOf_pairingArrowCell_eq {u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C}
    {T : hoCat ((modelTarget C ⋙ truncation 1 1).obj (2 : ℕ))}
    (hT : T.as = readPoint (X := (modelTarget C).obj (2 : ℕ)) (curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)))) :
    startOf (pairingArrowCell u) =
      cellPoint ((foldFunctor (modelTarget C ⋙ truncation 1 1)).obj T).as := by
  refine (startOf_pairingArrowCell u).trans (Eq.trans ?_
    (mapPoint_cellPoint ((modelTarget C).map gammaFold) T.as))
  refine congrArg _ ?_
  rw [hT]
  exact (cellPoint_readPoint (X := (modelTarget C).obj (2 : ℕ)) _).symm

variable (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The morphism of the lower elbow is bending. -/
theorem isBendingArrow_lowerHom :
    IsBendingArrow (modelTarget C ⋙ truncation 1 1) (lowerHom ux) := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let f := lowerCircle.comp (circlePoint 0)
  let w : LabelBicat hM twoLabel := middleObj hM ux f
  have hbend := isEquivalence_bend_lowerCell hM
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) ux f
    (o := ⟨startOf (lowerCell ux f)⟩) rfl (endOf_curveCell_lower ux f)
  exact @isBendingArrow_of_bend (modelTarget C) hM _ _ w
    (cellPoint_readPoint (X := (modelTarget C).obj (2 : ℕ)) _).symm
    ⟨startOf (lowerCell ux f)⟩
    (valueArr (isSegalSpace_cells_row hM oneLabel) (isSegalSpace_cells_column hM oneLabel)
      (lowerCell ux f) rfl (endOf_curveCell_lower ux f)) _
    (reads_valueArr_cellHom (hasCompleteCells hM (1 : ℕ)) _ _ _ _ _) hbend

include hC in
/-- For targets whose objects have duals the two middle points have a universal arrow to the
start of the lower elbow. -/
theorem exists_isUniversalArrow_lowerPair (hT' : HasDuals (C ⋙ truncation 1 1)) :
    ∃ e : (foldFunctor (modelTarget C ⋙ truncation 1 1)).obj (lowerPair ux) ⟶ lowerUnit ux,
      IsUniversalArrow (modelTarget C ⋙ truncation 1 1) e := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let f₁ : C(ℝ, lowerDirections) := lowerCircle.comp (circlePoint 1)
  let u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C :=
    Functor.whiskerLeft forgetLast (linePairing ≫ recolour f₁) ≫ ux
  have hgood : SSet.π₀.mk (mapSpace.ofHom u) ∈ pairingClasses hC := by
    have h := precomp_mem_pairingClasses hC (g := linePairing ≫ recolour f₁)
      (fun Z ↦ isGoodPairing_precomp_linePairing
        (isSymmetricMonoidalComplete_truncation hC) f₁ Z) (mapSpace.ofHom ux)
    rwa [mapSpace.precomp_ofHom] at h
  have hT : (lowerPair ux).as = readPoint (X := (modelTarget C).obj (2 : ℕ)) (curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) :=
    congrArg readPoint ((congrArg (curveCell ux) (recolour_lowerEnds lowerCircle)).trans
      (curveCell_linePairing_points ux f₁).symm)
  have he := (mk_mem_pairingClasses_iff_isUniversalArrow hC hT'
    (U := hoCat.mk (readPoint (X := (modelTarget C).obj (1 : ℕ)) (endOf (pairingArrowCell u))))
    hT (startOf_pairingArrowCell_eq hT)
    (cellPoint_readPoint (X := (modelTarget C).obj (1 : ℕ)) _).symm).1 hgood
  obtain ⟨j, hj⟩ := exists_invertible_endOf_upper hM ux (lowerCircle.comp (circlePoint 0)) f₁
  obtain ⟨i⟩ := nonempty_iso_of_isInvertible (C := modelTarget C) hM
    (A := hoCat.mk (readPoint (X := (modelTarget C).obj (1 : ℕ)) (endOf (pairingArrowCell u))))
    (B := lowerUnit ux)
    ((congrArg endOf (pairingArrowCell_linePairing ux f₁).symm).trans
      (cellPoint_readPoint (X := (modelTarget C).obj (1 : ℕ)) _).symm)
    (startOf_lowerCell ux) hj
  exact ⟨_, (isUniversalArrow_comp_iff _ i.hom).2 he⟩

include hC in
/-- **A corner with a universal cap** over a theory on the lower half, and a pairing with its
arrow and the two middle points, give a right adjoint of the morphism of the lower elbow which is
universal exactly when the pairing is good. -/
theorem exists_adjHom_of_cap (hT' : HasDuals (C ⋙ truncation 1 1))
    (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C)
    (hb : SSet.π₀.mk b ∈ capClasses hC)
    (hx : (mapSpace.precomp (Local.Sub.homOfLE (part_mono
      (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
        (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌)
          (mapSpace.ofHom ux))
    (hy₁ : (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
      (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom u) =
        (mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
          (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b)
    (hy₂ : (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
      (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) (Local.model C)).app
        (op ⦋0⦌) (mapSpace.ofHom u) =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast (capEnds ≫
          recolour (interLeft lowerDirections upperDirections))) (Local.model C)).app (op ⦋0⦌)
            (mapSpace.ofHom ux)) :
    ∃ g : (foldFunctor (modelTarget C ⋙ truncation 1 1)).obj (lowerPair ux) ⟶ lowerUnit ux,
      AdjHom (hasCompleteCells (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
        (lowerHom ux) g ∧
      (SSet.π₀.mk (mapSpace.ofHom u) ∈ pairingClasses hC ↔
        IsUniversalArrow (modelTarget C ⋙ truncation 1 1) g) := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let H := hasCompleteCells hM ((1 : ℕ) : SegalGamma)
  let f₀ : C(ℝ, lowerDirections) := lowerCircle.comp (circlePoint 0)
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hy₂
  have hT : (lowerPair ux).as = readPoint (X := (modelTarget C).obj (2 : ℕ)) (curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) :=
    congrArg readPoint (curveCell_points_eq_lower (mapSpace.ofHom_injective hy₂))
  let q := pairingArrowCell u
  let U := hoCat.mk (readPoint (X := (modelTarget C).obj (1 : ℕ)) (endOf q))
  have hqs := startOf_pairingArrowCell_eq hT
  have hqt : endOf q = cellPoint U.as :=
    (cellPoint_readPoint (X := (modelTarget C).obj (1 : ℕ)) _).symm
  have hq : q = ((((mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
      (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b).app
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌))
      (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌)) := by
    rw [mapSpace.precomp_ofHom] at hy₁
    refine (curveCell_app_generator u _).trans ?_
    exact congrArg (fun t ↦ (t.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app
      (op ⦋0⦌) (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌))) hy₁
  have h₀₁ : edgeOf (diagramCells (Local.model C)) (cornerTop b) 0 1 = lowerCell ux f₀ :=
    (edgeOf_cornerTop_zero_one b).trans (by rw [hx]; exact cellValue_lowerSides ux)
  have h₁₂ : edgeOf (diagramCells (Local.model C)) (cornerTop b) 1 2 = q :=
    (edgeOf_cornerTop_one_two b).trans hq.symm
  obtain ⟨b', hb', hu⟩ := hb
  have hz : SSet.π₀.mk (cornerTop b') = SSet.π₀.mk (cornerTop b) := π₀_mk_cellValue_congr hb' _
  obtain ⟨e, he, ⟨adj⟩⟩ := hu.exists_adjunction_valueArr hz
    ((congrArg startOf h₀₁).trans (startOf_lowerCell ux))
    ((congrArg endOf h₀₁).trans (endOf_lowerCell ux))
    ((congrArg startOf h₁₂).trans hqs) ((congrArg endOf h₁₂).trans hqt)
  obtain ⟨ê, hê⟩ := exists_morphism (H := H) (A := U) (B := lowerUnit ux) e rfl rfl
  have := hê.isInvertible_iff.1 he
  have key : ∀ {d d' : levelPoint (diagramCells (Local.model C)) 1} (_ : d' = d)
      {A B : hoCat ((modelTarget C ⋙ truncation 1 1).obj (1 : ℕ))}
      (hs : startOf d = cellPoint A.as) (ht : endOf d = cellPoint B.as)
      (hs' : startOf d' = cellPoint A.as) (ht' : endOf d' = cellPoint B.as),
      Reads H (valueArr H.segalRow H.column d' hs' ht')
        (cellHom (X := (modelTarget C).obj (1 : ℕ)) d hs ht) := by
    rintro _ _ rfl A B hs ht hs' ht'
    exact reads_valueArr_cellHom H _ hs' ht' hs ht
  refine ⟨cellHom (X := (modelTarget C).obj (1 : ℕ)) q hqs hqt ≫ ê,
    ⟨_, _, _, _, key h₀₁ (startOf_lowerCell ux) (endOf_lowerCell ux) _ _,
      (key h₁₂ hqs hqt _ _).comp hê, ⟨adj⟩⟩,
    (mk_mem_pairingClasses_iff_isUniversalArrow hC hT' hT hqs hqt).trans
      (isUniversalArrow_comp_iff (A := modelTarget C ⋙ truncation 1 1)
        (cellHom (X := (modelTarget C).obj (1 : ℕ)) q hqs hqt) ê).symm⟩

include hC in
/-- Over a corner agreeing with a theory on the lower half there is a pairing with the arrow of
its right short edge and the two ends. -/
theorem exists_pairing_of_corner (hT' : HasDuals (C ⋙ truncation 1 1))
    (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
    (hx : (mapSpace.precomp (Local.Sub.homOfLE (part_mono
      (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
        (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x) :
    ∃ y : (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
          (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b ∧
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach))
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast
          (capEnds ≫ recolour (interLeft lowerDirections upperDirections)))
            (Local.model C)).app (op ⦋0⦌) x := by
  let M := Local.model C
  obtain ⟨ends, hends⟩ := exists_isPushout_cornerSides
  have hr₀ : cornerEdge ≫ circleSides =
      Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing) ≫
        Functor.whiskerLeft forgetLast (recolour (partColours upperDirections)) := by
    rw [cornerEdge_comp_circleSides, ← Functor.whiskerLeft_comp, Category.assoc]
  obtain ⟨w, hw, -, hηw⟩ :=
    exists_endsColours endsToBoundary_ι lowerSides_comp_recolour hends hr₀
  obtain ⟨κ, -, hκ₁, hκ₂⟩ := exists_pairingComparison hC endsToBoundary_ι
    (isWeakEquivalence_precomp_endsToBoundary hC) (isWeakEquivalence_precomp_capEnds hC hT') hηw
  let iL := Functor.whiskerLeft forgetLast (recolour (interLeft lowerDirections upperDirections))
  obtain ⟨z, hz₁, hz₂⟩ := CategoryTheory.DiscretePresheaf.exists_pullback_vertex
    (mapSpace.precomp w M) (mapSpace.precomp (Functor.whiskerLeft forgetLast edgeBoundary.ι) M)
    ((mapSpace.precomp iL M).app (op ⦋0⦌) x)
    ((mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
      (cornerSides_le.trans cornerBoundary_le))) M).app (op ⦋0⦌) b) (by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← mapSpace.precomp_comp,
        ← mapSpace.precomp_comp, hw, mapSpace.precomp_comp, NatTrans.comp_app_apply, ← hx,
        ← NatTrans.comp_app_apply, ← mapSpace.precomp_comp]
      refine congrArg (fun t ↦ (mapSpace.precomp t M).app (op ⦋0⦌) b) ?_
      rw [← Category.assoc, ← hends.w, Category.assoc, Local.Sub.homOfLE_comp])
  refine ⟨κ.app (op ⦋0⦌) z, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, hκ₁, hz₂]
  · rw [← NatTrans.comp_app_apply, hκ₂, NatTrans.comp_app_apply, hz₁, ← NatTrans.comp_app_apply]
    exact congrArg (fun α ↦ α.app (op ⦋0⦌) x) ((mapSpace.precomp_comp _ _ M).symm.trans
      (congrArg (mapSpace.precomp · M) (Functor.whiskerLeft_comp _ _ _).symm))

end Lower

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The value at the point of a theory on the lower half is the evaluation of its restriction. -/
theorem evalModel_precomp_fieldPointAt (ux : colouredFields lowerDirections ⟶ Local.model C) :
    ((Local.evalModel C (objectIndex 2)).hom.app (op ⦋0⦌))
      ((mapSpace.precomp (fieldPointAt (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections))
        (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom ux)) =
      (ux.app (objectIndex 2)).app (op ⦋0⦌)
        (fieldPointVertex (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections)) := by
  refine congrArg ((ux.app (objectIndex 2)).app (op ⦋0⦌)) ?_
  have e : fieldPointAt (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections) =
      elementMap (F := colouredFields lowerDirections) (d := objectIndex 2)
        (fieldPointVertex _) :=
    Local.elementMap_comp _ _
  rw [e]
  exact elementMap_app_id (F := colouredFields lowerDirections) (d := objectIndex 2)
    (fieldPointVertex (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections))

variable (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- Objects of the model in one component are isomorphic in the truncation. -/
theorem nonempty_iso_toTruncObj_of_π₀_eq {a a' : ((modelTarget C).obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk a = SSet.π₀.mk a') :
    Nonempty ((hoCat.mk (toTruncObj _ a) :
        hoCat ((modelTarget C ⋙ truncation 1 1).obj (1 : ℕ))) ≅
      hoCat.mk (toTruncObj _ a')) := by
  refine nonempty_iso_of_π₀_eq (C := modelTarget C)
    (Local.isSymmetricMonoidalComplete_curry_model hC) ?_
  let g : DimensionTwo.DualPart.cellIndex 0 0 ⟶ zeroIndex 2 := fun _ ↦ SimplexCategory.const _ ⦋0⦌ 0
  let φ := ((modelTarget C).obj (1 : ℕ)).map g.op
  exact (congrArg SSet.π₀.mk (cellPoint_toTruncObj a g)).trans (((SSet.mapπ₀_mk φ a).symm.trans
    ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ a'))).trans
      (congrArg SSet.π₀.mk (cellPoint_toTruncObj a' g)).symm)

/-- **The objects with a good cap are those with a cap**, for targets whose objects have duals. -/
theorem mk_mem_capObjects_iff_hasCap (hT' : HasDuals (C ⋙ truncation 1 1))
    (x : (mapSpace (Local.corep (objectIndex 2)) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk x ∈ capObjects hC ↔
      HasCap (Local.isSymmetricMonoidalComplete_curry_model hC)
        (hoCat.mk (toTruncObj ((modelTarget C).obj (1 : ℕ))
          ((Local.evalModel C (objectIndex 2)).hom.app (op ⦋0⦌) x))) := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let P := mapSpace.precomp (fieldPointAt (⟨_, baseDirection_mem_lowerDirections⟩ :
    lowerDirections)) (Local.model C)
  have hval : ∀ ux : colouredFields lowerDirections ⟶ Local.model C,
      SSet.π₀.mk (P.app (op ⦋0⦌) (mapSpace.ofHom ux)) = SSet.π₀.mk x →
      Nonempty (baseValue ux ≅ hoCat.mk (toTruncObj ((modelTarget C).obj (1 : ℕ))
        ((Local.evalModel C (objectIndex 2)).hom.app (op ⦋0⦌) x))) := fun ux h ↦ by
    refine nonempty_iso_toTruncObj_of_π₀_eq hC ?_
    rw [← evalModel_precomp_fieldPointAt ux, ← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk]
  constructor
  · rintro ⟨c, ⟨x₀, b, y, rfl, hb, hbx, hy₁, hy₂, hy⟩, hc⟩
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨ux, rfl⟩ := mapSpace.ofHom_surjective x₀
    obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective y
    obtain ⟨g, hg, hiff⟩ := exists_adjHom_of_cap ux hC hT' b u hb hbx hy₁ hy₂
    obtain ⟨i⟩ := hval ux hc
    obtain ⟨j⟩ := nonempty_iso_baseValue ux hC
    exact ⟨_, _, _, g, ⟨j ≪≫ i⟩, exists_iso_unit_lowerUnit ux, hiff.1 hy,
      isBendingArrow_lowerHom ux hC, hg⟩
  · intro h
    have := contractibleSpace_lowerDirections
    obtain ⟨c, hc⟩ := (isWeakEquivalence_precomp_fieldPointAt hC hT'
      (⟨_, baseDirection_mem_lowerDirections⟩ : lowerDirections)).bijective_mapπ₀.2
        (SSet.π₀.mk x)
    obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨ux, rfl⟩ := mapSpace.ofHom_surjective x₀
    obtain ⟨i⟩ := hval ux ((SSet.mapπ₀_mk P _).symm.trans hc)
    obtain ⟨j⟩ := nonempty_iso_baseValue ux hC
    obtain ⟨e₀, he₀⟩ := exists_isUniversalArrow_lowerPair ux hC hT'
    obtain ⟨e, he, hadj⟩ := (h.congr i.symm).exists_adjHom j he₀
      (isBendingArrow_lowerHom ux hC)
      fun U hU ↦ nonempty_iso_of_isUnit hM (exists_iso_unit_lowerUnit ux) hU
    let f := lowerCircle.comp (circlePoint 0)
    have hF : Reads (hasCompleteCells hM ((1 : ℕ) : SegalGamma))
        (valueArr (hasCompleteCells hM ((1 : ℕ) : SegalGamma)).segalRow
          (hasCompleteCells hM ((1 : ℕ) : SegalGamma)).column (lowerCell ux f)
          (startOf_lowerCell ux) (endOf_lowerCell ux)) (lowerHom ux) :=
      reads_valueArr_cellHom _ _ _ _ _ _
    have hleft : IsLeftAdjointEdge (diagramCells (Local.model C)) (lowerCell ux f) :=
      mapPoint_pinnedι_pinAt (lowerCell ux f) ▸ (exists_adjHom_iff hF).1 ⟨e, hadj⟩
    obtain ⟨p, hp⟩ := exists_π₀_mk_lowerSides_bottom hM (mapSpace.ofHom ux)
    obtain ⟨b, hb, hunit⟩ := Noncompact.exists_isUnitCorner
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) hM
      ((mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom ux)) hp
      (by
        refine Eq.subst (motive := IsLeftAdjointEdge _) ?_ hleft
        exact (cellValue_lowerSides ux).symm)
    obtain ⟨y, hy₁, hy₂⟩ := exists_pairing_of_corner hC hT' b (mapSpace.ofHom ux) hb
    obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective y
    obtain ⟨g, hg, hiff⟩ := exists_adjHom_of_cap ux hC hT' b u ⟨b, rfl, hunit⟩ hb hy₁ hy₂
    exact ⟨_, ⟨mapSpace.ofHom ux, b, mapSpace.ofHom u, rfl, ⟨b, rfl, hunit⟩, hb, hy₁, hy₂,
      hiff.2 (hadj.right_unique hg ▸ he)⟩, hc⟩

end CobordismProgram.Noncompact
