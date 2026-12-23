import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PairingSquare
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapHalves
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ColourCover
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# Theories on the bordisms without critical points with a universal cap

On the boundary of the cap a theory of coloured curves is seen on the two short edges of the
corner, whose colours lie in two contractible halves.  The theories are those on the lower half
and on the upper one agreeing on their intersection; the upper ones are the good pairings on the
ends, and the right short edge of a corner with a universal cap over a lower half is one.  So the
theories with a universal cap are those on the lower half, which are the objects.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_precomp_curveMap`: theories of the bordisms without
  critical points are those of coloured curves.
* `CobordismLow.Slices.fieldPointAt_comp_curveMap`: the point with the direction of the last time
  is the labelled point.
* `CobordismLow.Slices.isWeakEquivalence_cornerPairs_of`: pairs with a universal cap are objects.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat HigherBord
  HomotopicalAlgebra Canon.Bordism
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismLow.DimensionTwo
open CobordismLow.Local (part Sub cornerLeft cornerLeft_le cornerSides cornerSides_le
  cornerBoundary cornerBoundary_le pairCorner capPairs capClasses)

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of the bordisms without critical points are those of coloured curves.** -/
theorem isWeakEquivalence_precomp_curveMap (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp curveMap (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have : IsIso (Sub.homOfLE
      (criticalSub_false_eq.ge : regularSub (fieldStructure Framed.labelType) ≤ _)) :=
    ⟨Sub.homOfLE criticalSub_false_eq.le, homOfLE_comp_homOfLE _ _, homOfLE_comp_homOfLE _ _⟩
  exact ((isLocal_toRegular.comp (isLocal_zeroRegular.comp (Local.isLocal_of_isIso
    (Sub.homOfLE (criticalSub_false_eq.ge :
      regularSub (fieldStructure Framed.labelType) ≤ _))))).isWeakEquivalence hT)

/-- **The point with the direction of the last time is the labelled point.** -/
theorem fieldPointAt_comp_curveMap :
    fieldPointAt baseDirection ≫ curveMap = elementMap (Framed.labelledPoint fun _ ↦ False) := by
  rw [fieldPointAt, Category.assoc, pointAt]
  refine (Local.elementMap_comp _ _).trans (congrArg elementMap ?_)
  exact Subtype.ext sliceMap_point

/-- The base direction lies in the lower set. -/
theorem baseDirection_mem_lowerDirections : baseDirection ∈ lowerDirections :=
  Or.inr (by simp [baseDirection])

/-- A map of fibre products is a weak equivalence when its three parts are, the second legs being
fibrations. -/
theorem isWeakEquivalence_pullback_map_flip {X Y Z X' Y' Z' : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex X'] [SSet.KanComplex Z] [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} [Fibration g] [Fibration g'] {a : X ⟶ X'} {b : Y ⟶ Y'}
    {c : Z ⟶ Z'} (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') (ha : Canon.IsWeakEquivalence a)
    (hb : Canon.IsWeakEquivalence b) (hc : Canon.IsWeakEquivalence c) :
    Canon.IsWeakEquivalence (pullback.map f g f' g' a b c w₁ w₂) := by
  have e : pullback.map f g f' g' a b c w₁ w₂ =
      (pullbackSymmetry f g).hom ≫ pullback.map g f g' f' b a c w₂ w₁ ≫
        (pullbackSymmetry g' f').hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
        pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    ((Canon.IsWeakEquivalence.pullback_map w₂ w₁ hb ha hc).comp (.of_isIso _))

/-- Maps to the coloured framings of two parts which agree in the whole are those to the coloured
framings of their intersection. -/
theorem exists_lift_interColours {X : Type} [TopologicalSpace X] (U V : Set X)
    {W : Local.Diagram 2}
    (a : W ⟶ colouredFields U) (b : W ⟶ colouredFields V)
    (h : a ≫ Functor.whiskerLeft forgetLast (recolour (partColours U)) =
      b ≫ Functor.whiskerLeft forgetLast (recolour (partColours V))) :
    ∃ c : W ⟶ colouredFields (U ∩ V : Set X),
      c ≫ Functor.whiskerLeft forgetLast (recolour (interLeft U V)) = a ∧
        c ≫ Functor.whiskerLeft forgetLast (recolour (interRight U V)) = b := by
  let iU := Functor.whiskerLeft forgetLast (recolour (interLeft U V))
  let x := a ≫ Functor.whiskerLeft forgetLast (recolour (partColours U))
  have hpU : Mono (Functor.whiskerLeft forgetLast (recolour (partColours U))) :=
    mono_recolour Subtype.val_injective
  have hpV : Mono (Functor.whiskerLeft forgetLast (recolour (partColours V))) :=
    mono_recolour Subtype.val_injective
  have : Mono iU := mono_recolour fun _ _ h ↦ Subtype.ext (congrArg (fun z : U ↦ z.1) h)
  have hmem : ∀ d L (z : (W.obj d).obj L) p,
      (Opens.value (D := colouredFrameType X) ((x.app d).app L z) p).2 ∈ U ∩ V := by
    intro d L z
    have hz := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h d) L) z
    intro p
    refine ⟨(Opens.value (D := colouredFrameType U) ((a.app d).app L z) p).2.2, ?_⟩
    revert p
    show ∀ p, (Opens.value (D := colouredFrameType X) ((x.app d).app L z) p).2 ∈ V
    rw [show (x.app d).app L z = _ from hz]
    exact fun p ↦ (Opens.value (D := colouredFrameType V) ((b.app d).app L z) p).2.2
  let c₀ : ∀ d L, (W.obj d).obj L → ((colouredFields (U ∩ V : Set X)).obj d).obj L :=
    fun d L z ↦ restrictColour (U := U ∩ V) ((x.app d).app L z) (hmem d L z)
  have hc₀ : ∀ d L z, (iU.app d).app L (c₀ d L z) = (a.app d).app L z := by
    intro d L z
    have : Mono (((Functor.whiskerLeft forgetLast (recolour (partColours U))).app d).app L) :=
      inferInstance
    refine (mono_iff_injective _).1 this ?_
    exact recolour_restrictColour (X := X) ((x.app d).app L z) (hmem d L z)
  have hinj : ∀ d L, Function.Injective ((iU.app d).app L) := fun d L ↦
    (mono_iff_injective _).1 inferInstance
  let c : W ⟶ colouredFields (U ∩ V : Set X) :=
    { app := fun d ↦
        { app := fun L ↦ ↾(c₀ d L)
          naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hinj d L' (by
            refine (hc₀ d L' _).trans ?_
            refine ((NatTrans.naturality_apply (a.app d) f z).trans ?_)
            exact ((congrArg (((colouredFields U).obj d).map f) (hc₀ d L z).symm).trans
              (NatTrans.naturality_apply (iU.app d) f (c₀ d L z)).symm)) }
      naturality := fun d d' g ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        hinj d' L (by
          refine (hc₀ d' L _).trans ?_
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality g) L) z).trans ?_
          exact (congrArg (((colouredFields U).map g).app L) (hc₀ d L z).symm).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (iU.naturality g) L)
              (c₀ d L z)).symm) }
  have hc : c ≫ iU = a := by
    ext d L z
    exact hc₀ d L z
  refine ⟨c, hc, (cancel_mono _).1 (Eq.trans ?_ h)⟩
  rw [← hc, Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerLeft_comp]
  rfl

/-- The ends of the right short edge are coloured in both halves, and on the two ends by the
colours of the cap. -/
theorem exists_endsColours
    {circleSides : (part cornerSides).toDiagram ⟶ colouredFields Directions}
    {lowerSides : (part cornerLeft).toDiagram ⟶ colouredFields lowerDirections}
    {E : DimensionOne.Diagram} {ιE : E ⟶ Local.corep (DimensionOne.Index.mk 1 1)}
    {η : Local.corep (DimensionOne.Index.mk 1 0) ⨿
      Local.corep (DimensionOne.Index.mk 1 0) ⟶ E}
    (hη : η ≫ ιE = DimensionOne.pairingEnds)
    (hlower : lowerSides ≫
      Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections)) =
      Sub.homOfLE (Local.part_mono cornerLeft_le) ≫ circleSides)
    {edge : forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) ⟶
      (part cornerSides).toDiagram}
    {ends : forgetLast ⋙ E ⟶ (part cornerLeft).toDiagram}
    (hedge : IsPushout ends (Functor.whiskerLeft forgetLast ιE)
      (Sub.homOfLE (Local.part_mono cornerLeft_le)) edge)
    (hr₀ : edge ≫ circleSides =
      Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing) ≫
        Functor.whiskerLeft forgetLast (recolour (partColours upperDirections))) :
    ∃ w : forgetLast ⋙ E ⟶ colouredFields (lowerDirections ∩ upperDirections : Set Directions),
      w ≫ Functor.whiskerLeft forgetLast (recolour (interLeft lowerDirections upperDirections)) =
        ends ≫ lowerSides ∧
      w ≫ Functor.whiskerLeft forgetLast (recolour (interRight lowerDirections upperDirections)) =
        Functor.whiskerLeft forgetLast ιE ≫
          Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing) ∧
      Functor.whiskerLeft forgetLast η ≫ w =
        Functor.whiskerLeft forgetLast (DimensionOne.pairingAttach ≫ capEnds) := by
  let iR := Functor.whiskerLeft forgetLast (recolour (interRight lowerDirections upperDirections))
  let r : forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) ⟶
      colouredFields upperDirections :=
    Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing)
  obtain ⟨w, hw, hr⟩ := exists_lift_interColours lowerDirections upperDirections
    (ends ≫ lowerSides) (Functor.whiskerLeft forgetLast ιE ≫ r) (by
      rw [Category.assoc, hlower, ← Category.assoc, hedge.w, Category.assoc, hr₀, Category.assoc])
  have hηw : Functor.whiskerLeft forgetLast η ≫ w =
      Functor.whiskerLeft forgetLast (DimensionOne.pairingAttach ≫ capEnds) := by
    have : Mono iR := mono_recolour fun _ _ h ↦
      Subtype.ext (congrArg (fun z : upperDirections ↦ z.1) h)
    refine (cancel_mono iR).1 ?_
    rw [Category.assoc, hr, ← Category.assoc, ← Functor.whiskerLeft_comp, hη]
    simp only [r, iR, ← Functor.whiskerLeft_comp]
    exact congrArg (Functor.whiskerLeft forgetLast) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ capUpperPairing) pushout.condition).trans ((Category.assoc _ _ _).trans
        ((congrArg (DimensionOne.pairingAttach ≫ ·) capEnds_upper.symm).trans
          (Category.assoc _ _ _).symm))))
  exact ⟨w, hw, hr, hηw⟩

/-- Components pulled back along a weak equivalence: a map is equivalent to them when its
composite is equivalent to those chosen. -/
theorem isWeakEquivalence_componentsLift_preimage {V X Y : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] {κ : X ⟶ Y} (hκ : Canon.IsWeakEquivalence κ) (t : V ⟶ X) {t' : V ⟶ Y}
    (ht : t ≫ κ = t') {P : Set (SSet.π₀ Y)} {hP : ∀ z, SSet.π₀.mk (t'.app (op ⦋0⦌) z) ∈ P}
    (h : Canon.IsWeakEquivalence (componentsLift P t' hP))
    (hV : ∀ z, SSet.π₀.mk (t.app (op ⦋0⦌) z) ∈ SSet.mapπ₀ κ ⁻¹' P) :
    Canon.IsWeakEquivalence (componentsLift (SSet.mapπ₀ κ ⁻¹' P) t hV) := by
  let k := componentsLift P ((componentsSubcomplex _ (SSet.mapπ₀ κ ⁻¹' P)).ι ≫ κ) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk κ]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ κ ⁻¹' P) z
  have hk : Canon.IsWeakEquivalence k :=
    Canon.isWeakEquivalence_componentsLift hκ (fun _ ↦ Iff.rfl) rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left hk).1 ?_
  have e : componentsLift (SSet.mapπ₀ κ ⁻¹' P) t hV ≫ k = componentsLift P _ hP :=
    (cancel_mono (componentsSubcomplex _ P).ι).1 (by
      rw [Category.assoc, Canon.componentsLift_ι, ← Category.assoc, Canon.componentsLift_ι,
        Canon.componentsLift_ι, ht])
  rwa [e]

/-- Maps to the ends and the right short edge agreeing on the two ends are pairings. -/
theorem exists_pairingComparison (hC : IsSymmetricMonoidalComplete C) {E : DimensionOne.Diagram}
    {ιE : E ⟶ Local.corep (DimensionOne.Index.mk 1 1)} [Mono ιE]
    {η : Local.corep (DimensionOne.Index.mk 1 0) ⨿
      Local.corep (DimensionOne.Index.mk 1 0) ⟶ E}
    (hη : η ≫ ιE = DimensionOne.pairingEnds)
    (hηwe : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft forgetLast η) (Local.model C)))
    (hEnds : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) (Local.model C)))
    {w : forgetLast ⋙ E ⟶ colouredFields (lowerDirections ∩ upperDirections : Set Directions)}
    (hηw : Functor.whiskerLeft forgetLast η ≫ w =
      Functor.whiskerLeft forgetLast (DimensionOne.pairingAttach ≫ capEnds)) :
    ∃ κ : pullback (mapSpace.precomp w (Local.model C))
        (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) (Local.model C)) ⟶
          mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C),
      Canon.IsWeakEquivalence κ ∧
      κ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
        (Local.model C) = pullback.snd _ _ ∧
      κ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) (Local.model C) =
        pullback.fst _ _ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast
          (G := Local.corep (DimensionOne.Index.mk 2 0) ⨿
            Local.corep (DimensionOne.Index.mk 0 0)) capEnds) (Local.model C) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  let M := Local.model C
  have hK : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W M) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  have : Mono (Functor.whiskerLeft forgetLast ιE) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast).map ιE))
  have : Mono (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast).map
      DimensionOne.pairingEnds))
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft forgetLast ιE) hfib
  have := Canon.mapSpace.fibration_precomp
    (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) hfib
  let inr' := Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
    (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)
  have sq : IsPullback
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow) M)
      (mapSpace.precomp inr' M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingAttach) M) :=
    Canon.mapSpace.isPullback_precomp ((IsPushout.of_hasPushout DimensionOne.pairingEnds
      DimensionOne.pairingAttach).map ((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast)) M
  let e := mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M
  let e₁ := mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) M
  let a₁ := mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingAttach) M
  let q := mapSpace.precomp (Functor.whiskerLeft forgetLast η) M
  let cE := mapSpace.precomp (Functor.whiskerLeft forgetLast
    (G := Local.corep (DimensionOne.Index.mk 2 0) ⨿
      Local.corep (DimensionOne.Index.mk 0 0)) capEnds) M
  have hq₁ : e ≫ q = 𝟙 _ ≫ e₁ := by
    rw [Category.id_comp, ← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp, hη]
  have hq₂ : mapSpace.precomp w M ≫ q = cE ≫ a₁ := by
    exact (Canon.mapSpace.precomp_comp _ _ M).symm.trans
      ((congrArg (mapSpace.precomp · M) (hηw.trans (Functor.whiskerLeft_comp _ _ _))).trans
        (Canon.mapSpace.precomp_comp _ _ M))
  let φ : pullback (mapSpace.precomp w M) e ⟶ pullback a₁ e₁ :=
    pullback.map _ _ _ _ cE (𝟙 _) q hq₂ hq₁
  let κ := φ ≫ sq.flip.isoPullback.inv
  have := Canon.fibration_pullback_fst (mapSpace.precomp w M) e
  have : SSet.KanComplex (pullback (mapSpace.precomp w M) e) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp w M) e)
  have hκ : Canon.IsWeakEquivalence κ :=
    (isWeakEquivalence_pullback_map_flip hq₂ hq₁ hEnds (.of_isIso _) hηwe).comp (.of_isIso _)
  have hκ₁ : κ ≫ mapSpace.precomp
      (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow) M = pullback.snd _ e :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) sq.flip.isoPullback_inv_snd).trans
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  have hκ₂ : κ ≫ mapSpace.precomp inr' M = pullback.fst _ e ≫ cE :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) sq.flip.isoPullback_inv_fst).trans
      (pullback.lift_fst _ _ _))
  exact ⟨κ, hκ, hκ₁, hκ₂⟩

/-- Evaluation at the base direction is evaluation on the lower half. -/
theorem precomp_fieldPointAt_baseDirection (Z : Local.Diagram 2) :
    mapSpace.precomp (fieldPointAt baseDirection) Z =
      restrictFields lowerDirections upperDirections Z ≫ pullback.fst _ _ ≫
        mapSpace.precomp (fieldPointAt ⟨_, baseDirection_mem_lowerDirections⟩) Z := by
  rw [restrictFields, pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp,
    fieldPointAt_recolour]
  rfl

/-- A comparison of the two halves with the two short edges sees theories of coloured curves as
their restrictions to the two edges. -/
theorem restrictFields_comp_of_sides {S L R A : Local.Diagram 2} {iL : L ⟶ S} {iR : R ⟶ S}
    {a : A ⟶ L} {b : A ⟶ R} (hS : IsPushout a b iL iR)
    {c : S ⟶ colouredFields Directions} {l : L ⟶ colouredFields lowerDirections}
    {r : R ⟶ colouredFields upperDirections}
    (hl : l ≫ Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections)) = iL ≫ c)
    (hr : r ≫ Functor.whiskerLeft forgetLast (recolour (partColours upperDirections)) = iR ≫ c)
    {Z : Local.Diagram 2}
    {Φ : pullback
      (mapSpace.precomp
        (Functor.whiskerLeft forgetLast (recolour (interLeft lowerDirections upperDirections))) Z)
      (mapSpace.precomp
        (Functor.whiskerLeft forgetLast (recolour (interRight lowerDirections upperDirections))) Z)
      ⟶ mapSpace S Z}
    (hΦL : Φ ≫ mapSpace.precomp iL Z = pullback.fst _ _ ≫ mapSpace.precomp l Z)
    (hΦR : Φ ≫ mapSpace.precomp iR Z = pullback.snd _ _ ≫ mapSpace.precomp r Z) :
    restrictFields lowerDirections upperDirections Z ≫ Φ = mapSpace.precomp c Z := by
  refine (Canon.mapSpace.isPullback_precomp hS Z).hom_ext ?_ ?_
  · rw [Category.assoc, hΦL, restrictFields, pullback.lift_fst_assoc,
      ← Canon.mapSpace.precomp_comp, hl, Canon.mapSpace.precomp_comp]
  · rw [Category.assoc, hΦR, restrictFields, pullback.lift_snd_assoc,
      ← Canon.mapSpace.precomp_comp, hr, Canon.mapSpace.precomp_comp]

/-- Theories on the upper half are the components of the maps to the ends and the right short
edge which compare with the chosen pairings. -/
theorem exists_upperPairingComponents (hC : IsSymmetricMonoidalComplete C)
    {E : DimensionOne.Diagram} {ιE : E ⟶ Local.corep (DimensionOne.Index.mk 1 1)} [Mono ιE]
    {w : forgetLast ⋙ E ⟶ colouredFields (lowerDirections ∩ upperDirections : Set Directions)}
    {κ : pullback (mapSpace.precomp w (Local.model C))
        (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) (Local.model C)) ⟶
          mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)}
    (hκ : Canon.IsWeakEquivalence κ)
    (hκ₁ : κ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
        (Local.model C) = pullback.snd _ _)
    (hκ₂ : κ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) (Local.model C) =
        pullback.fst _ _ ≫ mapSpace.precomp (Functor.whiskerLeft forgetLast
          (G := Local.corep (DimensionOne.Index.mk 2 0) ⨿
            Local.corep (DimensionOne.Index.mk 0 0)) capEnds) (Local.model C))
    (hr : mapSpace.precomp (Functor.whiskerLeft forgetLast
          (recolour (interRight lowerDirections upperDirections))) (Local.model C) ≫
          mapSpace.precomp w (Local.model C) =
        mapSpace.precomp
          (Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ capUpperPairing))
          (Local.model C) ≫
            mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) (Local.model C))
    {P : Set (SSet.π₀ (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)))}
    (hP : ∃ h, Canon.IsWeakEquivalence (componentsLift P
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) (Local.model C)) h)) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift (SSet.mapπ₀ κ ⁻¹' P)
      (pullback.lift _ _ hr) h) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  let M := Local.model C
  have hK : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W M) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  have : Mono (Functor.whiskerLeft forgetLast ιE) :=
    inferInstanceAs (Mono (((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast).map ιE))
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft forgetLast ιE) hfib
  have sq : IsPullback
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
        (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingEnds) M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.pairingAttach) M) :=
    Canon.mapSpace.isPullback_precomp ((IsPushout.of_hasPushout DimensionOne.pairingEnds
      DimensionOne.pairingAttach).map ((Functor.whiskeringLeft _ _ SSet.{0}).obj forgetLast)) M
  have := Canon.fibration_pullback_fst (mapSpace.precomp w M)
    (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M)
  have : SSet.KanComplex (pullback (mapSpace.precomp w M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp w M)
      (mapSpace.precomp (Functor.whiskerLeft forgetLast ιE) M))
  obtain ⟨hPmem, hPwe⟩ := hP
  let t := pullback.lift _ _ hr
  have ht : t ≫ κ = mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) M := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc]
      refine (congrArg (t ≫ ·) hκ₁).trans ((pullback.lift_snd _ _ _).trans ?_)
      rw [← Canon.mapSpace.precomp_comp]
      rfl
    · rw [Category.assoc]
      refine (congrArg (t ≫ ·) hκ₂).trans ((pullback.lift_fst_assoc _ _ _ _).trans ?_)
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      exact congrArg (mapSpace.precomp · M) ((Functor.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg (Functor.whiskerLeft forgetLast) capEnds_upper).trans
          (Functor.whiskerLeft_comp _ _ _)))
  have hVR : ∀ z, SSet.π₀.mk (t.app (op ⦋0⦌) z) ∈ SSet.mapπ₀ κ ⁻¹' P := fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ht]
    exact hPmem z
  exact ⟨hVR, isWeakEquivalence_componentsLift_preimage hκ t ht hPwe hVR⟩

/-- A commuting square gives a commuting square of restrictions. -/
theorem precomp_comm {A B B' D : Local.Diagram 2} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ B'}
    {g' : B' ⟶ D} (h : f ≫ g = f' ≫ g') (M : Local.Diagram 2) :
    mapSpace.precomp g M ≫ mapSpace.precomp f M =
      mapSpace.precomp g' M ≫ mapSpace.precomp f' M := by
  rw [← Canon.mapSpace.precomp_comp, h, Canon.mapSpace.precomp_comp]

/-- The restriction of the boundary of the cap to its left sides, in two steps. -/
theorem precomp_cornerLeft_comp (M : Local.Diagram 2) :
    mapSpace.precomp (Sub.homOfLE (Local.part_mono cornerBoundary_le)) M ≫
      mapSpace.precomp (Sub.homOfLE (Local.part_mono cornerSides_le)) M ≫
        mapSpace.precomp (Sub.homOfLE (Local.part_mono cornerLeft_le)) M =
      mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) M := by
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp,
    Sub.homOfLE_comp]

/-- The lift of a map to components depends only on the map. -/
theorem isWeakEquivalence_componentsLift_of_eq {A B : SSet.{0}} {S : Set (SSet.π₀ B)}
    {U : Set (SSet.π₀ A)} {p q : A ⟶ B} (e : q = p)
    {h : ∀ z, SSet.π₀.mk (((componentsSubcomplex A U).ι ≫ p).app (op ⦋0⦌) z) ∈ S}
    (hp : Canon.IsWeakEquivalence (componentsLift S ((componentsSubcomplex A U).ι ≫ p) h))
    (h' : ∀ z, SSet.π₀.mk (((componentsSubcomplex A U).ι ≫ q).app (op ⦋0⦌) z) ∈ S) :
    Canon.IsWeakEquivalence (componentsLift S ((componentsSubcomplex A U).ι ≫ q) h') := by
  subst e
  exact hp

/-- **The pairs of a theory of the bordisms without critical points and a universal cap are the
objects**, given the boundary of the cap in coloured curves, the caps over their left sides and
the pairings on the right short edge. -/
theorem isWeakEquivalence_cornerPairs_of (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (hspine : Local.IsLocal (Sub.homOfLE (Local.part_mono cornerSides_le)))
    {circleSides : (part cornerSides).toDiagram ⟶ colouredFields Directions}
    {lowerSides : (part cornerLeft).toDiagram ⟶ colouredFields lowerDirections}
    (hlower : lowerSides ≫
      Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections)) =
      Sub.homOfLE (Local.part_mono cornerLeft_le) ≫ circleSides)
    (hhom : Canon.IsHomotopic
      (mapSpace.precomp (Sub.homOfLE (Local.part_mono cornerSides_le) ≫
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
      (Sub.homOfLE (Local.part_mono cornerLeft_le)) edge)
    (hright : edge ≫ circleSides = Functor.whiskerLeft forgetLast
      (DimensionOne.dualBase.arrow ≫ capUpperPairing ≫ recolour (partColours upperDirections)))
    (hEnds : Canon.IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) (Local.model C)))
    (hUA : Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)) ''
          capClasses hC)
      ((componentsSubcomplex _ (capClasses hC)).ι ≫ mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C))
      fun z ↦ ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩))
    (hleft : ∀ x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x) ∈
        SSet.mapπ₀ (mapSpace.precomp (Sub.homOfLE (Local.part_mono
          (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)) ''
            capClasses hC)
    {P : Set (SSet.π₀ (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)))}
    (hP : ∃ h, Canon.IsWeakEquivalence (componentsLift P
      (mapSpace.precomp (Functor.whiskerLeft forgetLast capUpperPairing) (Local.model C)) h))
    (hgood : ∀ (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
      (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
      (y : (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌),
      SSet.π₀.mk b ∈ capClasses hC →
      (mapSpace.precomp (Sub.homOfLE (Local.part_mono
          (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
            (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x →
      (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (edge ≫ Sub.homOfLE (Local.part_mono
          (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b →
      (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
          (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach))
          (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast
          (capEnds ≫ recolour (interLeft lowerDirections upperDirections)))
            (Local.model C)).app (op ⦋0⦌) x →
      SSet.π₀.mk y ∈ P) :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (Sites.cornerCapBoundary s) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (Local.part_mono cornerBoundary_le)) (Local.model C))
          (capClasses hC)).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp (elementMap (Framed.labelledPoint fun _ ↦ False)) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  let M := Local.model C
  have hK : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W M) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  have := contractibleSpace_lowerDirections
  -- the boundary is seen on the two short edges
  have := Canon.mapSpace.fibration_precomp
    (Sub.homOfLE (Local.part_mono cornerBoundary_le)) hfib
  have := Canon.mapSpace.fibration_precomp
    (Sub.homOfLE (Local.part_mono cornerSides_le)) hfib
  refine Local.isWeakEquivalence_components_pullback_of_base (hspine.isWeakEquivalence hT) _ _ _ ?_
  rw [← Canon.mapSpace.precomp_comp]
  refine Local.isWeakEquivalence_components_pullback_of_isHomotopic hhom _ _ ?_
  -- theories of coloured curves
  rw [← fieldPointAt_comp_curveMap, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  refine Local.isWeakEquivalence_components_pullback_of_map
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
  refine Local.isWeakEquivalence_components_pullback_of_map hψ _ _ _ ?_
  -- the pairings on the right short edge
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ := exists_pairingComparison hC hη hηwe hEnds hηw
  obtain ⟨hVR, hR⟩ := exists_upperPairingComponents hC hκ hκ₁ hκ₂ hr'.symm hP
  -- over the lower half
  have hpL := (Category.assoc _ _ _).trans (precomp_cornerLeft_comp M)
  rw [← Category.assoc, ← Category.assoc]
  refine Canon.IsWeakEquivalence.comp ?_
    (isWeakEquivalence_precomp_fieldPointAt hC hD _)
  rw [Category.assoc]
  refine Local.isWeakEquivalence_components_pullback_of_split hl' hr' sides Φ
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _) _ _
    (A₀ := SSet.mapπ₀ (mapSpace.precomp (Sub.homOfLE (Local.part_mono
      (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) M) '' capClasses hC)
    (fun b hb ↦ by rw [hpL]; exact ⟨_, hb, SSet.mapπ₀_mk _ _⟩)
    (isWeakEquivalence_componentsLift_of_eq hpL hUA _)
    hleft hVR hR fun x b z hb hx h₁ h₂ ↦ ?_
  rw [Set.mem_preimage, SSet.mapπ₀_mk]
  refine hgood x b _ hb ?_ ?_ ?_
  · rwa [hpL] at hx
  · rw [← NatTrans.comp_app_apply, hκ₁, h₂, Canon.mapSpace.precomp_comp,
      ← Sub.homOfLE_comp (Local.part_mono cornerSides_le) (Local.part_mono cornerBoundary_le),
      Canon.mapSpace.precomp_comp, Category.assoc]
  · rw [← NatTrans.comp_app_apply, hκ₂, NatTrans.comp_app_apply, h₁, ← NatTrans.comp_app_apply]
    exact congrArg (fun α ↦ α.app (op ⦋0⦌) x) ((Canon.mapSpace.precomp_comp _ _ M).symm.trans
      (congrArg (mapSpace.precomp · M) (Functor.whiskerLeft_comp _ _ _).symm))

end CobordismLow.Slices
