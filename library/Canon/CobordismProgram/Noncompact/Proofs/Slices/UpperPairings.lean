import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings
import Canon.CobordismProgram.Noncompact.Proofs.Slices.ColouredTheories

/-!
# The ends and the pairings of the upper elbow, in targets whose objects have duals

When every object of the truncation of the target has a dual, maps out of the bordisms coloured
in two half planes are the pairs of objects at the two ends of the upper elbow, and the pairings
along this elbow are the good ones.  No adjoint of a 1-morphism enters.

## Main results

* `CobordismProgram.Noncompact.isWeakEquivalence_precomp_capEnds`
* `CobordismProgram.Noncompact.isWeakEquivalence_componentsLift_pairingClasses`
* `CobordismProgram.Noncompact.exists_isWeakEquivalence_capUpperPairing`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism Set
open Canon (componentsSubcomplex componentsLift)
open scoped SSet.modelCategoryQuillen
open CobordismLow CobordismLow.Slices

noncomputable section

namespace CobordismProgram.Noncompact

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- **Colours in two disjoint contractible open pieces give pairs of objects at points of the two
signs**, for targets whose objects have duals. -/
theorem isWeakEquivalence_precomp_fieldPointAt_pair [T1Space X] [ContractibleSpace U]
    [ContractibleSpace V] (oU : IsOpen U) (oV : IsOpen V) (hUV : U ∪ V = univ)
    (hdis : Disjoint U V) (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) (u : U) (v : V) :
    Canon.IsWeakEquivalence (CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp (fieldPointAt (u : X)) (Local.model C))
      (Canon.mapSpace.precomp (negPointAt (v : X)) (Local.model C))) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  have : IsEmpty (U ∩ V : Set X) := Set.isEmpty_coe_sort.2 (Set.disjoint_iff_inter_eq_empty.1 hdis)
  let G := Local.model C
  let a := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interLeft U V))) G
  let b := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interRight U V))) G
  let a' := Canon.mapSpace.precomp (colourMap (interLeft U V)) G
  let b' := Canon.mapSpace.precomp (colourMap (interRight U V)) G
  have wa : a ≫ Canon.mapSpace.precomp (toFields _) G =
      Canon.mapSpace.precomp (toFields _) G ≫ a' := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, toFields_natural]
  have wb : b ≫ Canon.mapSpace.precomp (toFields _) G =
      Canon.mapSpace.precomp (toFields _) G ≫ b' := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, toFields_natural]
  have hi : Function.Injective (interLeft U V) := fun x y h ↦
    Subtype.ext (congrArg (fun z : U ↦ (z : X)) h)
  have := fibration_precomp_recolour hfib hi
  have := fibration_precomp_colourMap hfib _ hi
  have := Local.kanComplex_mapSpace_model hT (colouredFields V)
  have := Local.kanComplex_mapSpace_model hT (colouredFields (U ∩ V : Set X))
  have := Local.kanComplex_mapSpace_model hT (colouredCurves V)
  have := Local.kanComplex_mapSpace_model hT (colouredCurves (U ∩ V : Set X))
  have hm := Canon.IsWeakEquivalence.pullback_map wa wb
    (isWeakEquivalence_precomp_toFields (X := U) hC)
    (isWeakEquivalence_precomp_toFields (X := V) hC)
    (isWeakEquivalence_precomp_toFields (X := (U ∩ V : Set X)) hC)
  let pairF : pullback a b ⟶ _ ⊗ _ :=
    CartesianMonoidalCategory.lift (pullback.fst a b) (pullback.snd a b)
  let pairC : pullback a' b' ⟶ _ ⊗ _ :=
    CartesianMonoidalCategory.lift (pullback.fst a' b') (pullback.snd a' b')
  have : IsIso pairC :=
    ⟨pullback.lift (fst _ _) (snd _ _) (subsingleton_hom_mapSpace_of_isEmpty _ _),
      pullback.hom_ext (by simp only [pairC, Category.assoc, pullback.lift_fst,
          CartesianMonoidalCategory.lift_fst, Category.id_comp])
        (by simp only [pairC, Category.assoc, pullback.lift_snd,
          CartesianMonoidalCategory.lift_snd, Category.id_comp]),
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [pairC, Category.assoc, CartesianMonoidalCategory.lift_fst,
          pullback.lift_fst, Category.id_comp])
        (by simp only [pairC, Category.assoc, CartesianMonoidalCategory.lift_snd,
          pullback.lift_snd, Category.id_comp])⟩
  have hpairF : Canon.IsWeakEquivalence pairF := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      ((isWeakEquivalence_precomp_toFields (X := U) hC).tensorHom
        (isWeakEquivalence_precomp_toFields (X := V) hC))).1 ?_
    have e : pairF ≫ (Canon.mapSpace.precomp (toFields U) G ⊗ₘ
        Canon.mapSpace.precomp (toFields V) G) =
        pullback.map a b a' b' _ _ _ wa wb ≫ pairC := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [pairF, pairC, Category.assoc, tensorHom_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
          pullback.lift_fst]
      · simp only [pairF, pairC, Category.assoc, tensorHom_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          pullback.lift_snd]
    exact e ▸ hm.comp (Canon.IsWeakEquivalence.of_isIso pairC)
  have e : CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp (fieldPointAt (u : X)) G)
      (Canon.mapSpace.precomp (negPointAt (v : X)) G) =
    restrictFields U V G ≫ pairF ≫
      (Canon.mapSpace.precomp (fieldPointAt u) G ⊗ₘ Canon.mapSpace.precomp (negPointAt v) G) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [pairF, CartesianMonoidalCategory.lift_fst, Category.assoc, tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, restrictFields, pullback.lift_fst_assoc, a, b]
      rw [← Canon.mapSpace.precomp_comp, fieldPointAt_recolour]
      rfl
    · simp only [pairF, CartesianMonoidalCategory.lift_snd, Category.assoc, tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, restrictFields, pullback.lift_snd_assoc, a, b]
      rw [← Canon.mapSpace.precomp_comp, negPointAt_recolour]
      rfl
  rw [e]
  exact (isWeakEquivalence_restrictFields U V hC oU oV hUV).comp
    (hpairF.comp ((isWeakEquivalence_precomp_fieldPointAt hC hT' u).tensorHom
      (isWeakEquivalence_precomp_negPointAt hC hT' v)))

/-- **Maps out of the colours of both halves are the pairs of objects at the two ends of the
cap**, for targets whose objects have duals. -/
theorem isWeakEquivalence_precomp_capEnds (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let G := Local.model C
  have hinl : Local.IsLocal (coprod.inl : Local.corep (DimensionOne.Index.mk 2 0) ⟶
      Local.corep (DimensionOne.Index.mk 2 0) ⨿ Local.corep (DimensionOne.Index.mk 0 0)) :=
    isLocal_coprod_inl _
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_precomp_forgetLast hinl hC)).1 ?_
  have e : Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) G ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast coprod.inl) G =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (elementMap
        (F := Opens.fieldBord (colouredFrameType SideDirections))
        (d := DimensionOne.Index.mk 2 0) (restrictColour capEndsFamily capEndsFamily_mem))) G := by
    rw [← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp, capEnds, coprod.inl_desc]
  refine e.symm ▸ isWeakEquivalence_precomp_labels hC _ ?_
  have := contractibleSpace_sideHalf 0
  have := contractibleSpace_sideHalf 1
  have h := isWeakEquivalence_precomp_fieldPointAt_pair (sideHalf 0) (sideHalf 1)
      (isOpen_sideHalf 0)
    (isOpen_sideHalf 1) sideHalf_union disjoint_sideHalf hC hT' ⟨_, sideColour_mem 0⟩
    ⟨_, sideColour_mem 1⟩
  have := Local.kanComplex_mapSpace_model hT (Local.corep (objectIndex 2))
  refine h.congr_isHomotopic (isHomotopic_lift ?_ ?_)
  · have e₀ : fieldPointAt (sideColour 0) = elementMap (F := colouredFields SideDirections)
        (d := objectIndex 2) (fieldPointVertex (sideColour 0)) :=
      Local.elementMap_comp _ _
    exact e₀ ▸ isHomotopic_precomp_elementMap (F := colouredFields SideDirections)
      (d := objectIndex 2) π₀_mk_capEndVertex_zero.symm G
  · have e₁ : negPointAt (sideColour 1) = elementMap (F := colouredFields SideDirections)
        (d := objectIndex 2) (((reverseFrames SideDirections).app (objectIndex 1)).app (op ⦋0⦌)
          (fieldPointVertex (sideColour 1))) :=
      (congrArg (· ≫ _) (Local.elementMap_comp _ _)).trans (Local.elementMap_comp _ _)
    exact e₁ ▸ isHomotopic_precomp_elementMap (F := colouredFields SideDirections)
      (d := objectIndex 2) π₀_mk_capEndVertex_one.symm G

/-- Every object of the truncation of a target whose objects have duals is dualizable. -/
theorem isIso_dualizableCore_ι (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    IsIso (dualizableCore (isSymmetricMonoidalComplete_truncation hC)).ι := by
  let T := C ⋙ NUpleSimplicialSpace.truncation 1 1
  have hT : IsSymmetricMonoidalComplete T := isSymmetricMonoidalComplete_truncation hC
  have hall : DimensionOne.dualizableClasses hT.1 = Set.univ := Set.eq_univ_of_forall fun c ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact (DimensionOne.mem_dualizableClasses hT.1 x).2 ((DualLink.hasDuals_iff_forall_isDualizable
      (isSymmetricMonoidalComplete_truncation hC).1).1 hT' x)
  rw [DimensionOne.dualizableCore_eq_componentsSubcomplex hT, hall]
  have : ∀ l, IsIso ((componentsSubcomplex (T.obj (1 : ℕ)).core Set.univ).ι.app l) := fun l ↦
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, fun _ ↦ trivial⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- For targets whose objects have duals, evaluation at the positive point is a weak equivalence on
the good pairings of the truncation. -/
theorem isWeakEquivalence_evalAt_goodClasses (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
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
    (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_dualizableCore_ι hC hT')))

/-- **The good pairings are the objects**: restriction along a map out of the diagram of a pairing
whose theories are good is a weak equivalence onto the components of good pairings when evaluation
at the image of the positive point is one, for targets whose objects have duals. -/
theorem isWeakEquivalence_componentsLift_pairingClasses (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) {X : Local.Diagram 1}
    (g : DimensionOne.dualBase ⟶ X)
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
    (he.comp (isWeakEquivalence_evalAt_goodClasses hC hT'))).1 ?_
  rw [reassoc_of% (Canon.componentsLift_ι S _ _ : e ≫ (componentsSubcomplex _ S).ι = _),
    reassoc_of% (Canon.componentsLift_ι (pairingClasses hC) _ h), pairingReading_evalAt_positive,
    ← Category.assoc, ← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp]
  exact hpt.comp ((isWeakEquivalence_truncationReading hC _).comp
    ((Canon.IsWeakEquivalence.of_isIso (Canon.mapSpace.evalCorep
      (DimensionOne.Index.mk 1 0) (Local.model T)).hom).comp
      (DimensionOne.isWeakEquivalence_counit U (DimensionOne.Index.mk 1 0))))

/-- **Over the upper colours the pairings along the upper elbow are the good ones.** -/
theorem exists_isWeakEquivalence_capUpperPairing (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (pairingClasses hC)
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) (Local.model C))
        h) := by
  refine ⟨precomp_mem_pairingClasses hC (isGoodPairing_capUpperPairing _),
    isWeakEquivalence_componentsLift_pairingClasses hC hT' _ ?_ _⟩
  have := contractibleSpace_upperDirections
  have hpos := isWeakEquivalence_precomp_fieldPointAt hC hT' (upperColour 0)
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


end CobordismProgram.Noncompact
