import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapInputs
import Canon.CobordismProgram.Noncompact.Proofs.Caps.CapComponents
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ComponentPairs
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.RestrictedPairs
import Canon.CobordismProgram.Noncompact.Proofs.Slices.UpperPairings

/-!
# Pairs with a universal cap, for targets whose objects have duals

Without adjoints for all 1-morphisms a theory on the lower half of the cut circle may have no
universal cap, or one whose right short edge is no good pairing.  The pairs of a theory without
critical points and a universal cap are the objects of those lower halves which have a cap with
a good right short edge.

## Main results

* `CobordismProgram.Noncompact.exists_isWeakEquivalence_cornerPairs_of`
* `CobordismProgram.Noncompact.capObjects`, `exists_isWeakEquivalence_cornerPairs`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat HigherBord
  HomotopicalAlgebra Canon.Bordism
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismLow CobordismLow.DimensionTwo CobordismLow.Slices
open CobordismLow.Local (part Sub cornerLeft cornerLeft_le cornerSides cornerSides_le
  cornerBoundary cornerBoundary_le pairCorner capPairs capClasses)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Pairs with a universal cap are the objects of the lower halves that have a cap with a good
right edge**, given the boundary of the cap in coloured curves and the pairings on the right short
edge. -/
theorem exists_isWeakEquivalence_cornerPairs_of (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1))
    (s : directionSimplices _⦋0⦌)
    (hspine : Local.IsLocal (Local.Sub.homOfLE (Local.part_mono cornerSides_le)))
    {circleSides : (part cornerSides).toDiagram ⟶ colouredFields Directions}
    {lowerSides : (part cornerLeft).toDiagram ⟶ colouredFields lowerDirections}
    (hlower : lowerSides ≫
      Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections)) =
      Local.Sub.homOfLE (Local.part_mono cornerLeft_le) ≫ circleSides)
    (hhom : Canon.IsHomotopic
      (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerSides_le) ≫
        Sites.cornerCapBoundary s) (Local.model C))
      (mapSpace.precomp (circleSides ≫ curveMap) (Local.model C)))
    {E : DimensionOne.Diagram} {ιE : E ⟶ Local.corep (DimensionOne.Index.mk 1 1)} [Mono ιE]
    {η : Local.corep (DimensionOne.Index.mk 1 0) ⨿
      Local.corep (DimensionOne.Index.mk 1 0) ⟶ E}
    (hη : η ≫ ιE = DimensionOne.pairingEnds)
    (hηwe : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft forgetLast η) (Local.model C)))
    {edge : forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) ⟶
      (part cornerSides).toDiagram}
    {ends : forgetLast ⋙ E ⟶ (part cornerLeft).toDiagram}
    (hedge : IsPushout ends (Functor.whiskerLeft forgetLast ιE)
      (Local.Sub.homOfLE (Local.part_mono cornerLeft_le)) edge)
    (hright : edge ≫ circleSides = Functor.whiskerLeft forgetLast
      (DimensionOne.dualBase.arrow ≫ capUpperPairing ≫ recolour (partColours upperDirections)))
    (hEnds : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) (Local.model C)))
    {P : Set (SSet.π₀ (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)))}
    (hP : ∃ h, Canon.IsWeakEquivalence (componentsLift P
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) (Local.model C)) h))
    {Q : Set (SSet.π₀ (mapSpace (colouredFields lowerDirections) (Local.model C)))}
    (hQ : ∀ c, c ∈ Q ↔ ∃ (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
      (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
      (y : (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌),
      SSet.π₀.mk x = c ∧ SSet.π₀.mk b ∈ capClasses hC ∧
      (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
            (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x ∧
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (edge ≫ Local.Sub.homOfLE (Local.part_mono
          (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b ∧
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach))
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast
          (capEnds ≫ recolour (interLeft lowerDirections upperDirections)))
            (Local.model C)).app (op ⦋0⦌) x ∧
      SSet.π₀.mk y ∈ P) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (mapSpace.precomp (fieldPointAt (⟨_, baseDirection_mem_lowerDirections⟩ :
        lowerDirections)) (Local.model C)) '' Q)
      ((capPairs (mapSpace.precomp (Sites.cornerCapBoundary s) (Local.model C))
        (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerBoundary_le)) (Local.model C))
          (capClasses hC)).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp (elementMap (Framed.labelledPoint fun _ ↦ False)) (Local.model C)) h) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  let M := Local.model C
  have hK : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W M) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  have := contractibleSpace_lowerDirections
  -- the boundary is seen on the two short edges
  have := Canon.mapSpace.fibration_precomp
    (Local.Sub.homOfLE (Local.part_mono cornerBoundary_le)) hfib
  have := Canon.mapSpace.fibration_precomp
    (Local.Sub.homOfLE (Local.part_mono cornerSides_le)) hfib
  refine liftsTo_components_pullback_of_base (hspine.isWeakEquivalence hT) _ _ _ ?_
  rw [← Canon.mapSpace.precomp_comp]
  refine liftsTo_components_pullback_of_isHomotopic hhom _ _ ?_
  -- theories of coloured curves
  rw [← fieldPointAt_comp_curveMap, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  refine liftsTo_components_pullback_of_map
    (isWeakEquivalence_precomp_curveMap hC) _ _ _ ?_
  -- the two halves
  let iL := Functor.whiskerLeft forgetLast (recolour (interLeft lowerDirections upperDirections))
  let iR := Functor.whiskerLeft forgetLast (recolour (interRight lowerDirections upperDirections))
  have : Fibration (mapSpace.precomp iL M) := fibration_precomp_recolour hfib fun _ _ h ↦
    Subtype.ext (congrArg (fun z : lowerDirections ↦ z.1) h)
  have : Fibration (mapSpace.precomp iR M) := fibration_precomp_recolour hfib fun _ _ h ↦
    Subtype.ext (congrArg (fun z : upperDirections ↦ z.1) h)
  have := Canon.fibration_pullback_fst (mapSpace.precomp iL M) (mapSpace.precomp iR M)
  have hψ := isWeakEquivalence_restrictFields lowerDirections upperDirections hC
    isOpen_lowerDirections isOpen_upperDirections lower_union_upperDirections
  -- the sides as left sides and right short edge
  have : Mono (Functor.whiskerLeft forgetLast ιE) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast).map ιE))
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft forgetLast ιE) hfib
  have sides := Canon.mapSpace.isPullback_precomp hedge M
  let r : forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) ⟶
      colouredFields upperDirections :=
    Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing)
  have hr₀ : edge ≫ circleSides =
      r ≫ Functor.whiskerLeft forgetLast (recolour (partColours upperDirections)) := by
    rw [hright, ← Functor.whiskerLeft_comp, Category.assoc]
  obtain ⟨w, hw, hr, hηw⟩ := exists_endsColours hη hlower hedge hr₀
  have hl' := precomp_comm hw.symm M
  have hr' := precomp_comm hr.symm M
  let Φ := sides.lift
    (pullback.fst (mapSpace.precomp iL M) (mapSpace.precomp iR M) ≫ mapSpace.precomp lowerSides M)
    (pullback.snd _ _ ≫ mapSpace.precomp r M)
    (by rw [Category.assoc, hl', pullback.condition_assoc, Category.assoc, hr'])
  have hΦ := restrictFields_comp_of_sides hedge hlower hr₀.symm
    (Φ := Φ) (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  have : SSet.KanComplex
      (pullback (mapSpace.precomp iL M) (mapSpace.precomp iR M)) :=
    have := Canon.fibration_pullback_snd (mapSpace.precomp iL M) (mapSpace.precomp iR M)
    isFibrant_of_fibration (pullback.snd (mapSpace.precomp iL M) (mapSpace.precomp iR M))
  rw [precomp_fieldPointAt_baseDirection, ← hΦ]
  refine liftsTo_components_pullback_of_map hψ _ _ _ ?_
  -- the pairings on the right short edge
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ := exists_pairingComparison hC hη hηwe hEnds hηw
  obtain ⟨hVR, hR⟩ := exists_upperPairingComponents hC hκ hκ₁ hκ₂ hr'.symm hP
  -- a pairing is determined by its arrow and its ends
  have : Mono (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast).map
      DimensionOne.pairingEnds))
  have sq : IsPullback
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
        (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingAttach) M) :=
    Canon.mapSpace.isPullback_precomp ((IsPushout.of_hasPushout DimensionOne.pairingEnds
      DimensionOne.pairingAttach).map ((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast)) M
  -- over the lower half
  have hpL := (Category.assoc _ _ _).trans (precomp_cornerLeft_comp M)
  let pB := mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerBoundary_le)) M ≫
    mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerSides_le)) M
  have : Fibration pB := inferInstance
  have hcond : ∀ (x : (mapSpace (colouredFields lowerDirections) M) _⦋0⦌)
      (b : (mapSpace (part pairCorner).toDiagram M) _⦋0⦌)
      (z : (pullback (mapSpace.precomp w M)
        (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M) : SSet.{0}) _⦋0⦌),
      (pullback.fst (mapSpace.precomp w M)
        (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M)).app (op ⦋0⦌) z =
          (mapSpace.precomp iL M).app (op ⦋0⦌) x →
      (pullback.snd (mapSpace.precomp w M)
        (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M)).app (op ⦋0⦌) z =
          (pB ≫ mapSpace.precomp edge M).app (op ⦋0⦌) b →
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow) M).app
          (op ⦋0⦌) (κ.app (op ⦋0⦌) z) =
        (mapSpace.precomp (edge ≫ Local.Sub.homOfLE (Local.part_mono
          (cornerSides_le.trans cornerBoundary_le))) M).app (op ⦋0⦌) b ∧
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) M).app
            (op ⦋0⦌) (κ.app (op ⦋0⦌) z) =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast
          (capEnds ≫ recolour (interLeft lowerDirections upperDirections))) M).app
            (op ⦋0⦌) x := fun x b z h₁ h₂ ↦ by
    refine ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, hκ₁, h₂, Canon.mapSpace.precomp_comp,
        ← Local.Sub.homOfLE_comp (Local.part_mono cornerSides_le)
          (Local.part_mono cornerBoundary_le),
        Canon.mapSpace.precomp_comp]
    · rw [← NatTrans.comp_app_apply, hκ₂, NatTrans.comp_app_apply, h₁, ← NatTrans.comp_app_apply]
      exact congrArg (fun α ↦ α.app (op ⦋0⦌) x) ((Canon.mapSpace.precomp_comp _ _ M).symm.trans
        (congrArg (mapSpace.precomp · M) (Functor.whiskerLeft_comp _ _ _).symm))
  have hUA := isWeakEquivalence_componentsLift_of_eq (p := mapSpace.precomp (Local.Sub.homOfLE
      (Local.part_mono (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) M)
    (q := pB ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerLeft_le)) M)
    hpL (isWeakEquivalence_capClasses_cornerLeft hC)
    fun z ↦ by
      rw [hpL]
      exact ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩
  have hUA' : ∀ b, SSet.π₀.mk b ∈ capClasses hC →
      SSet.π₀.mk ((pB ≫ mapSpace.precomp (Local.Sub.homOfLE
        (Local.part_mono cornerLeft_le)) M).app (op ⦋0⦌) b) ∈
      SSet.mapπ₀ (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) M) '' capClasses hC :=
    fun b hb ↦ by rw [hpL]; exact ⟨_, hb, SSet.mapπ₀_mk _ _⟩
  rw [← Category.assoc, ← Category.assoc]
  refine LiftsTo.postcomp ?_ (isWeakEquivalence_precomp_fieldPointAt hC hT' _)
  rw [Category.assoc]
  refine exists_isWeakEquivalence_capPairs_split hl' hr' sides Φ
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _) pB _ hUA' hUA hVR hR
    (fun x hx ↦ ?_) (fun x b z hxQ hb hbx h₁ h₂ ↦ ?_) fun x b z hb hbx h₁ h₂ hz ↦ ?_
  · obtain ⟨x₀, b₀, -, hx₀, hb₀, hbx₀, -⟩ := (hQ _).1 hx
    refine ⟨_, hb₀, ?_⟩
    rw [SSet.mapπ₀_mk, hbx₀, ← SSet.mapπ₀_mk (mapSpace.precomp lowerSides _), hx₀, SSet.mapπ₀_mk]
  · rw [Set.mem_preimage, SSet.mapπ₀_mk]
    obtain ⟨x₀, b₀, y₀, hx₀, hb₀, hbx₀, hy₁, hy₂, hy⟩ := (hQ _).1 hxQ
    have hbx₀' : (pB ≫ mapSpace.precomp (Local.Sub.homOfLE
        (Local.part_mono cornerLeft_le)) M).app (op ⦋0⦌) b₀ =
        (mapSpace.precomp lowerSides M).app (op ⦋0⦌) x₀ := by rw [hpL]; exact hbx₀
    obtain ⟨z₀, hz₁, hz₂⟩ := CategoryTheory.DiscretePresheaf.exists_pullback_vertex
      (mapSpace.precomp w M) (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M)
      ((mapSpace.precomp iL M).app (op ⦋0⦌) x₀)
      ((pB ≫ mapSpace.precomp edge M).app (op ⦋0⦌) b₀) (by
        rw [← NatTrans.comp_app_apply, ← hl', NatTrans.comp_app_apply, ← hbx₀',
          ← NatTrans.comp_app_apply, Category.assoc, sides.w]
        rfl)
    obtain ⟨e₁, e₂⟩ := hcond x₀ b₀ z₀ hz₁ hz₂
    have hzy : κ.app (op ⦋0⦌) z₀ = y₀ := by
      refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_) <;>
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      · rw [e₁, hy₁]
      · rw [e₂, hy₂]
    have hπ := π₀_mk_eq_of_split hl' sides pB (capClasses hC) hUA' hUA hx₀.symm hb hb₀
      hbx hbx₀' h₁ h₂ hz₁ hz₂
    rw [← SSet.mapπ₀_mk κ z, hπ, SSet.mapπ₀_mk, hzy]
    exact hy
  · rw [Set.mem_preimage, SSet.mapπ₀_mk] at hz
    obtain ⟨e₁, e₂⟩ := hcond x b z h₁ h₂
    exact (hQ _).2 ⟨x, b, _, rfl, hb, by rwa [hpL] at hbx, e₁, e₂, hz⟩

/-- The objects of the theories on the lower half whose lower elbow has a universal cap with a
good pairing on its right short edge. -/
def capObjects (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (Local.corep (objectIndex 2)) (Local.model C))) :=
  SSet.mapπ₀ (mapSpace.precomp (fieldPointAt (⟨_, baseDirection_mem_lowerDirections⟩ :
    lowerDirections)) (Local.model C)) ''
  {c | ∃ (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (y : (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌),
    SSet.π₀.mk x = c ∧ SSet.π₀.mk b ∈ capClasses hC ∧
    (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
          (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x ∧
    (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
        (Local.model C)).app (op ⦋0⦌) y =
      (mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (Local.part_mono
        (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b ∧
    (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
        (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach))
        (Local.model C)).app (op ⦋0⦌) y =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast
        (capEnds ≫ recolour (interLeft lowerDirections upperDirections)))
          (Local.model C)).app (op ⦋0⦌) x ∧
    SSet.π₀.mk y ∈ pairingClasses hC}

/-- **Pairs with a universal cap are the objects with a good cap**: for targets whose objects
have duals, evaluation at the point is a weak equivalence from the pairs of a theory on the
boundary of the cap and one on the corner with a universal cap onto the components of these
objects. -/
theorem exists_isWeakEquivalence_cornerPairs (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1))
    (s : directionSimplices _⦋0⦌) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (capObjects hC)
      ((capPairs (mapSpace.precomp (Sites.cornerCapBoundary s) (Local.model C))
        (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono cornerBoundary_le)) (Local.model C))
          (capClasses hC)).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp (elementMap (Framed.labelledPoint fun _ ↦ False)) (Local.model C)) h) := by
  obtain ⟨w, hw⟩ := exists_isPushout_cornerSides
  exact exists_isWeakEquivalence_cornerPairs_of hC hT' s DualPart.isLocal_cornerSides_le
    lowerSides_comp_recolour (isHomotopic_precomp_circleSides s _) endsToBoundary_ι
    (isWeakEquivalence_precomp_endsToBoundary hC) hw cornerEdge_comp_circleSides
    (isWeakEquivalence_precomp_capEnds hC hT')
    (exists_isWeakEquivalence_capUpperPairing hC hT') fun _ ↦ Iff.rfl

end CobordismProgram.Noncompact
