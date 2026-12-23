import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Equivalence
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowPairing

/-!
# The good pairings of the upper elbow

Theories of the diagram of a pairing read in two directions are coherent pairings in the
truncation of the target, and so have components of good pairings.  For targets with duals these
are the objects, by the positive point.  So when restriction along a map out of the diagram of a
pairing lands in good pairings, it is a weak equivalence onto them when evaluation at the
image of the positive point is one.

## Main definitions

* `CobordismLow.Slices.pairingClasses`: the components of good pairings.

## Main results

* `CobordismLow.Slices.mk_mem_pairingClasses`: membership is goodness in the truncation.
* `CobordismLow.Slices.isWeakEquivalence_componentsLift_pairingClasses`: the equivalence.
* `CobordismLow.Slices.π₀_mk_capUpperPairing_positive`: the positive end of the upper elbow is
  the coloured point.
* `CobordismLow.Slices.exists_isWeakEquivalence_capUpperPairing`: for the upper elbow of the cap.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat Canon.Bordism
open Canon (componentsSubcomplex componentsLift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- Theories of pairings read in two directions, as coherent pairings in the truncation. -/
def pairingReading :
    Canon.mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C) ⟶
      coherentNat DimensionOne.dualBase
        (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :=
  truncationReading C DimensionOne.dualBase ≫
    (Bridge.coherentNatIso DimensionOne.dualBase _).inv

/-- The components of theories of pairings which are good in the truncation. -/
def pairingClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (Canon.mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C))) :=
  SSet.mapπ₀ (pairingReading C) ⁻¹'
    DimensionOne.goodClasses (isSymmetricMonoidalComplete_truncation hC)

/-- A theory of pairings is in the components exactly when its reading is good. -/
theorem mk_mem_pairingClasses (hC : IsSymmetricMonoidalComplete C)
    (z : (Canon.mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ pairingClasses hC ↔
      DimensionOne.IsGoodPairing (isSymmetricMonoidalComplete_truncation hC)
        ((pairingReading C).app (op ⦋0⦌) z) := by
  rw [pairingClasses, Set.mem_preimage, SSet.mapπ₀_mk]
  exact DimensionOne.mem_goodClasses _ _

/-- The reading of the restriction along a map out of the diagram of a pairing is a restriction. -/
theorem precomp_pairingReading {X : Local.Diagram 1} (g : DimensionOne.dualBase ⟶ X) :
    Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast g) (Local.model C) ≫ pairingReading C =
      (truncationReading C X ≫ (Bridge.coherentNatIso X _).inv) ≫
        coherentNat.precomp g
          (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1)) := by
  rw [pairingReading, ← Category.assoc, precomp_truncationReading, Category.assoc, Category.assoc]
  refine congrArg (truncationReading C X ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, Bridge.precomp_coherentNatIso, Iso.inv_hom_id_assoc]

/-- A map out of the diagram of a pairing whose theories are good pairings restricts into their
components. -/
theorem precomp_mem_pairingClasses (hC : IsSymmetricMonoidalComplete C) {X : Local.Diagram 1}
    {g : DimensionOne.dualBase ⟶ X}
    (hgood : ∀ Z, DimensionOne.IsGoodPairing (isSymmetricMonoidalComplete_truncation hC)
      ((coherentNat.precomp g (Functor.uncurry.obj
        (C ⋙ NUpleSimplicialSpace.truncation 1 1))).app (op ⦋0⦌) Z))
    (z : (Canon.mapSpace (forgetLast ⋙ X) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast g) (Local.model C)).app
      (op ⦋0⦌) z) ∈ pairingClasses hC := by
  rw [mk_mem_pairingClasses, ← NatTrans.comp_app_apply, precomp_pairingReading,
    NatTrans.comp_app_apply]
  exact hgood _

/-- Every object of the truncation of a target with duals is dualizable. -/
theorem isIso_dualizableCore_ι (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsIso (dualizableCore (isSymmetricMonoidalComplete_truncation hC)).ι := by
  let T := C ⋙ NUpleSimplicialSpace.truncation 1 1
  have hT : IsSymmetricMonoidalComplete T := isSymmetricMonoidalComplete_truncation hC
  have hall : DimensionOne.dualizableClasses hT.1 = Set.univ := Set.eq_univ_of_forall fun c ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact (DimensionOne.mem_dualizableClasses hT.1 x).2 (isDualizable_truncation hC hD x)
  rw [DimensionOne.dualizableCore_eq_componentsSubcomplex hT, hall]
  have : ∀ l, IsIso ((componentsSubcomplex (T.obj (1 : ℕ)).core Set.univ).ι.app l) := fun l ↦
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, fun _ ↦ trivial⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- For targets with duals, evaluation at the positive point is a weak equivalence on the good
pairings of the truncation. -/
theorem isWeakEquivalence_evalAt_goodClasses (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (DimensionOne.goodClasses (isSymmetricMonoidalComplete_truncation hC))).ι ≫
        coherentNat.evalAt (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1))
          (DimensionOne.Index.mk 1 0) DimensionOne.dualBase.positive) := by
  have hT : IsSymmetricMonoidalComplete (C ⋙ NUpleSimplicialSpace.truncation 1 1) :=
    isSymmetricMonoidalComplete_truncation hC
  obtain ⟨ev, hev, hev'⟩ := DimensionOne.exists_equivalence_goodPairings hT
  let i := (SSet.Subcomplex.eqToIso (DimensionOne.goodPairings_eq_componentsSubcomplex hT)).inv
  have hi : i ≫ (DimensionOne.goodPairings hT).ι =
      (componentsSubcomplex _ (DimensionOne.goodClasses hT)).ι := rfl
  rw [← hi, Category.assoc, ← hev]
  exact (Canon.IsWeakEquivalence.of_isIso i).comp (((Bridge.isWeakEquivalence_iff _).2 hev').comp
    (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_dualizableCore_ι hC hD)))

/-- The reading of a pairing at the positive point is the reading of its restriction to it. -/
theorem pairingReading_evalAt_positive :
    pairingReading C ≫ coherentNat.evalAt
        (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1))
        (DimensionOne.Index.mk 1 0) DimensionOne.dualBase.positive =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.positivePoint)
          (Local.model C) ≫ truncationReading C _ ≫
        (Canon.mapSpace.evalCorep _ (Local.model
          (C ⋙ NUpleSimplicialSpace.truncation 1 1))).hom ≫
          Canon.InjectiveReplacement.counit _ (DimensionOne.Index.mk 1 0) := by
  rw [DimensionOne.evalAt_positive, pairingReading, Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (precomp_truncationReading (C := C) DimensionOne.positivePoint).symm).trans
      (Category.assoc _ _ _))

/-- **The good pairings are the objects**: restriction along a map out of the diagram of a pairing
whose theories are good is a weak equivalence onto the components of good pairings when evaluation
at the image of the positive point is one, for targets with duals. -/
theorem isWeakEquivalence_componentsLift_pairingClasses (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) {X : Local.Diagram 1} (g : DimensionOne.dualBase ⟶ X)
    (hpos : Canon.IsWeakEquivalence (Canon.mapSpace.precomp
      (pointCurves ≫ Functor.whiskerLeft forgetLast (DimensionOne.positivePoint ≫ g))
      (Local.model C)))
    (h : ∀ z, SSet.π₀.mk ((Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast g)
      (Local.model C)).app (op ⦋0⦌) z) ∈ pairingClasses hC) :
    Canon.IsWeakEquivalence (componentsLift (pairingClasses hC)
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast g) (Local.model C)) h) := by
  let T := C ⋙ NUpleSimplicialSpace.truncation 1 1
  have hT : IsSymmetricMonoidalComplete T := isSymmetricMonoidalComplete_truncation hC
  have htarget := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let U := Functor.uncurry.obj T
  let p := DimensionOne.positivePoint
  have := isIso_pointCurves
  -- the objects
  have hpt : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (p ≫ g)) (Local.model C)) := by
    rw [Canon.mapSpace.precomp_comp, Canon.IsWeakEquivalence.comp_iff_left
      ((Local.isLocal_of_isIso pointCurves).isWeakEquivalence htarget)] at hpos
    exact hpos
  -- the reading
  have hE : Canon.IsWeakEquivalence (pairingReading C) :=
    (isWeakEquivalence_truncationReading hC _).comp (Canon.IsWeakEquivalence.of_isIso _)
  have : SSet.KanComplex (Canon.mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) :=
    Local.kanComplex_mapSpace_model htarget _
  have : SSet.KanComplex (coherentNat DimensionOne.dualBase U) :=
    Bridge.kanComplex_coherentNat DimensionOne.dualBase
      (Local.isTarget_of_isSymmetricMonoidalComplete hT).kan
  let S := DimensionOne.goodClasses hT
  let e : (componentsSubcomplex _ (pairingClasses hC) : SSet.{0}) ⟶
      (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S ((componentsSubcomplex _ (pairingClasses hC)).ι ≫ pairingReading C) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex (pairingClasses hC) z
  have he : Canon.IsWeakEquivalence e :=
    Canon.isWeakEquivalence_componentsLift hE (fun _ ↦ Iff.rfl) rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (he.comp (isWeakEquivalence_evalAt_goodClasses hC hD))).1 ?_
  rw [reassoc_of% (Canon.componentsLift_ι S _ _ : e ≫ (componentsSubcomplex _ S).ι = _),
    reassoc_of% (Canon.componentsLift_ι (pairingClasses hC) _ h), pairingReading_evalAt_positive,
    ← Category.assoc, ← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp]
  exact hpt.comp ((isWeakEquivalence_truncationReading hC _).comp
    ((Canon.IsWeakEquivalence.of_isIso (Canon.mapSpace.evalCorep
      (DimensionOne.Index.mk 1 0) (Local.model T)).hom).comp
      (DimensionOne.isWeakEquivalence_counit U (DimensionOne.Index.mk 1 0))))

/-! ### The upper elbow -/

open DimensionOne.Lists in
/-- A family of lists and the one with the names changed are in one component. -/
theorem π₀_mk_familyVertex_rename {m k : ℕ} (e : Name ≃ Name) (F : Family m k) :
    SSet.π₀.mk (DimensionOne.Lists.familyVertex (F.rename e)) =
      SSet.π₀.mk (DimensionOne.Lists.familyVertex F) := by
  let r : List (Pt k) ↪ List (Pt k) :=
    ⟨List.map (Family.renamePt e), List.map_injective_iff.2 (Family.renamePt e).injective⟩
  obtain ⟨f, -⟩ := Family.exists_hom (F := F) (G := F.rename e)
    (fun i ↦ Equiv.ofBijective (fun l ↦ ⟨r l.1, Finset.mem_map_of_mem r l.2⟩)
      ⟨fun l l' h ↦ Subtype.ext (r.injective (congrArg Subtype.val h :)), fun l ↦ by
        obtain ⟨c, hc, hl⟩ := Finset.mem_map.1 l.2
        exact ⟨⟨c, hc⟩, Subtype.ext hl⟩⟩)
    fun i l ↦ shape_map_name e l.1
  refine (SSet.π₀.sound (SSet.Edge.mk (ComposableArrows.mk₁ (f : F ⟶ F.rename e)) ?_ ?_)).symm
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

/-- The positive end of the upper elbow, among the open framed curves. -/
abbrev openPositive : (DimensionOne.openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
  ((lineOpenPairing ≫ forgetOpen ℝ).app _).app _ DimensionOne.dualBase.positive

/-- It is in the component of the point: its list is a renamed positive crossing. -/
theorem π₀_mk_openPositive :
    SSet.π₀.mk openPositive = SSet.π₀.mk DimensionOne.openPoint := by
  refine ((Bridge.isWeakEquivalence_iff _).2
    (DimensionOne.isWeakEquivalence_toListBord_app _)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans ?_ DimensionOne.π₀_mk_baseToList_positive
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    lineOpenPairing_toListBord (DimensionOne.Index.mk 1 0)) (op ⦋0⦌))
    DimensionOne.dualBase.positive
  refine (congrArg SSet.π₀.mk h).trans ?_
  refine (congrArg SSet.π₀.mk (congrArg (((DimensionOne.Lists.renameLists elbowNames).app
    (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)) DimensionOne.baseToList_positive)).trans ?_
  refine Eq.trans (Eq.trans ?_ (π₀_mk_familyVertex_rename elbowNames _))
    (congrArg SSet.π₀.mk DimensionOne.baseToList_positive).symm
  exact congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)

/-- The point with one colour is the coloured point. -/
theorem plainColour_openPoint {Y : Type} [TopologicalSpace Y] (y : Y) :
    ((plainColour y).app (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌) DimensionOne.openPoint =
      ((colouredPairing Y).app (forgetLast.obj (objectIndex 2))).app (op ⦋0⦌)
        (HigherBord.PBordFrGamma.point 1, colourVertex y) := by
  symm
  refine StructuredFamily.eq_of_value_eq
    (congrArg (fun σ : StructuredFamily (framingStructure 1) _ _ _ ↦ σ.family)
      (HigherBord.toOfDim_point 1)) fun p hp hp' ↦ ?_
  refine (value_colouredPairing Y (forgetLast.obj (objectIndex 2)) (op ⦋0⦌) _ _ ⟨p, hp⟩).trans ?_
  have hv : ∀ (σ τ : StructuredFamily (framingStructure 1) 1 (fun _ : Fin 1 ↦ 0) ⦋0⦌)
      (_ : σ = τ) (hs : p ∈ σ.family.total) (ht : p ∈ τ.family.total),
      (σ.str : Framing _).vec ⟨p, hs⟩ = (τ.str : Framing _).vec ⟨p, ht⟩ := by
    rintro σ τ rfl hs ht
    rfl
  exact Prod.ext (hv _ _ (HigherBord.toOfDim_point 1) hp hp') rfl

/-- Colours read along the line may all be read as the colour at zero, at a vertex. -/
theorem π₀_mk_recolour_line {Y : Type} [TopologicalSpace Y] (f : C(ℝ, Y)) {d : Local.Index 1}
    (c : ((Opens.fieldBord (colouredFrameType ℝ)).obj d) _⦋0⦌) :
    SSet.π₀.mk (((recolour f).app d).app _ c) =
      SSet.π₀.mk (((recolour (ContinuousMap.const ℝ (f 0))).app d).app _ c) := by
  let F := contractLine f
  have h₀ : colourAt F 0 = f := ContinuousMap.ext fun r ↦ congrArg f (by simp)
  have h₁ : colourAt F 1 = ContinuousMap.const ℝ (f 0) :=
    ContinuousMap.ext fun r ↦ congrArg f (by simp)
  let X := (Opens.fieldBord (colouredFrameType ℝ)).obj d
  have hend : ∀ j : Fin 2, (((Opens.fieldBord (colouredFrameType Y)).obj d).δ j) (colourEdge F c) =
      ((colourHomotopy F).app d).app (op ⦋0⦌)
        (c, SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 0) j)) := fun j ↦ by
    refine (NatTrans.naturality_apply ((colourHomotopy F).app d)
      (SimplexCategory.δ j).op _).symm.trans
      (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌)) (Prod.ext ?_ rfl))
    refine ((Functor.map_comp_apply X _ _ c).symm.trans ?_)
    rw [← op_comp, Subsingleton.elim (SimplexCategory.δ j ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), op_id,
      Functor.map_id_apply]
  rw [← h₁]
  conv_lhs => rw [← h₀]
  refine SSet.π₀.sound (SSet.Edge.mk (colourEdge F c) ((hend 1).trans ?_) ((hend 0).trans ?_))
  · refine Eq.trans (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌))
      (?_ : _ = (SSet.ι₀.app (op ⦋0⦌) c)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_colourHomotopy F d) (op ⦋0⦌)) c)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    rfl
  · refine Eq.trans (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌))
      (?_ : _ = (SSet.ι₁.app (op ⦋0⦌) c)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_colourHomotopy F d) (op ⦋0⦌)) c)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    rfl

/-- **The positive end of the upper elbow is the coloured point.** -/
theorem π₀_mk_capUpperPairing_positive :
    SSet.π₀.mk ((capUpperPairing.app _).app (op ⦋0⦌) DimensionOne.dualBase.positive) =
      SSet.π₀.mk (((colouredPairing upperDirections).app (forgetLast.obj (objectIndex 2))).app
        (op ⦋0⦌) (HigherBord.PBordFrGamma.point 1, colourVertex (upperColour 0))) := by
  let y := upperColour 0
  let c : ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
    (linePairing.app _).app _ DimensionOne.dualBase.positive
  have hedge := π₀_mk_recolour_line upperColour c
  refine hedge.trans ?_
  have e : linePairing ≫ recolour (ContinuousMap.const ℝ y) =
      (lineOpenPairing ≫ forgetOpen ℝ) ≫ plainColour y := by
    rw [← lineOpenPairing_openFieldι, Category.assoc, Category.assoc, forgetOpen_plainColour]
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app e _) (op ⦋0⦌)) DimensionOne.dualBase.positive)).trans ?_
  refine ((SSet.mapπ₀_mk ((plainColour y).app _) openPositive).symm.trans
    ((congrArg (SSet.mapπ₀ ((plainColour y).app _)) π₀_mk_openPositive).trans
      (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (plainColour_openPoint y))

/-- **Over the upper colours the pairings along the upper elbow are the good ones.** -/
theorem exists_isWeakEquivalence_capUpperPairing (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (pairingClasses hC)
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) (Local.model C))
        h) := by
  refine ⟨precomp_mem_pairingClasses hC (isGoodPairing_capUpperPairing _),
    isWeakEquivalence_componentsLift_pairingClasses hC hD _ ?_ _⟩
  have := contractibleSpace_upperDirections
  have hpos := isWeakEquivalence_precomp_fieldPointAt hC hD (upperColour 0)
  refine Canon.IsWeakEquivalence.congr_isHomotopic hpos ?_
  rw [show fieldPointAt (upperColour 0) = _ from Local.elementMap_comp _ _,
    show pointCurves ≫
      Functor.whiskerLeft forgetLast (DimensionOne.positivePoint ≫ capUpperPairing) = _ from
        Local.elementMap_comp _ _]
  refine isHomotopic_precomp_elementMap ?_ _
  refine π₀_mk_capUpperPairing_positive.symm.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg ((capUpperPairing.app _).app (op ⦋0⦌))
    (congrArg ((DimensionOne.dualBase.points.app _).app (op ⦋0⦌))
      (Category.comp_id (DimensionOne.pointArrow 0))).symm

end CobordismLow.Slices
