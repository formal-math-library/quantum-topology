/-
The splitting at the puncture of two layers in the slit, along the turn.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitQuad

/-!
# Two layers at the puncture, split along the turn

Over a punctured surface, two unions and the marked plane, the splitting of the glued layers at the
puncture is the comparison of the union glued with the unions glued in turn, along the turn.

* `FactorizationHomology.Bridge.outPicks`: the element with its picks.
* `outRingsPath`: the turn of the four of the layers at the puncture is that of three layers.
* `outSplit_move`: the splitting.
-/

universe uA w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem quadRight_fst (β a₁ a₂ : IncreasingMap) (hβ : β.FixesNonpos) (h₁ : ∀ x y, β y < a₁ x)
    (h₂ : ∀ x y, a₁ y < a₂ x) :
    quadRight hr β a₁ a₂ hβ h₁ h₂ ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstThree (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane ≫
        layersOut hr β a₁ a₂ hβ h₁ h₂ := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  fin_cases i
  · exact (comp_member_self _).trans (inr_id_comp _)
  · exact (comp_member_self _).trans (inr_id_comp _)
  · exact (comp_member_self _).trans (inr_id_comp _)
  · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem quadMap_keepFirstThree {U V : Surface.{w + 1} false} (a : U ⟶ Surface.plane false)
    (b : V ⟶ Surface.plane false) {u : U ⟶ puncturedPlane} {v : V ⟶ puncturedPlane}
    (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v) :
    quadMap u v ≫
        keepFirstThree (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
          markedPlane =
      keepFirstThree (unmarked S') (unmarked U) (unmarked V) markedPlane ≫
        planesTriple (unmarked S') a b ≫ slitTriple (unmarked S') := by
  subst hu hv
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (0 : Fin 4))) (by
      simp only [tripleMapComponent]
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
  · exact congrArg (fun f => (Sum.inr ⟨(1 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (1 : Fin 4))) ((Category.comp_id _).trans ((unmarkedFunctor.map_comp _ _).trans
        (Category.id_comp _).symm))
  · exact congrArg (fun f => (Sum.inr ⟨(2 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (2 : Fin 4))) ((Category.comp_id _).trans ((unmarkedFunctor.map_comp _ _).trans
        (Category.id_comp _).symm))
  · rfl

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)
  (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V)
  (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)

/-- The four, over the surface and the two unions. -/
def outPicks : SlitPicks (unmarked S') D.join P x y ((unionPiece h hG D).value x y) where
  pt := slitFour h hG x y P m
  over := keepFirstThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane
  base := fourOuter h hG x y P m ≫ (pairPairing h hG (unmarked S') (unmarked U.1)).proj₁ P x
  left := fourFirst h hG x y P m
  right := fourSecond h hG x y P m
  union := fourUnion h hG x y P m D
  base_eq := (keepTwo_inertTo_zero (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1)
      markedPlane) (0 : Fin 4) (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide)).trans
    (keepFirstThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).1.symm
  left_eq := (fourFirst_base h hG x y P m).trans
    (keepFirstThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).2.1.symm
  right_eq := (fourSecond_base h hG x y P m).trans
    (keepFirstThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).2.2.symm
  union_eq := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.join) (keepOuter U V))).symm
  isIso_base := @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₁ _ _ _)
    (Pairing.isIso_proj₁ _ _ _)
  isIso_left := isIso_fourFirst h hG x y P m
  isIso_right := isIso_fourSecond h hG x y P m
  isIso_union := isIso_fourUnion h hG x y P m D
where
  keepOuter (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}) :
      keepFirstThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane ≫
          keepLastTwo (unmarked S') (unmarked U.1) (unmarked V.1) =
        keepTwo (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4)
          (2 : Fin 4) (show (2 : Fin 4) ≠ 1 by decide) := by
    refine markedHom_ext fun i => ?_
    fin_cases i
    · rfl
    · exact quadInr_congr (Category.id_comp _)
    · exact quadInr_congr (Category.id_comp _)
    · rfl

variable {a : U.1 ⟶ Surface.plane false} {b : V.1 ⟶ Surface.plane false} {u : U.1 ⟶ puncturedPlane}
  {v : V.1 ⟶ puncturedPlane} (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v)

include hu hv in
theorem outTurn_apply (t : I) :
    Hom.base (fourRings h hG x y P m hr u v) ≫ (markedRingLayers h hG hr).rightPath.symm t ≫
        inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane ≫
        planesTriple (unmarked S') a b ≫ (outRoutes hr).turn t := by
  refine (congrArg (quadMap u v ≫ ·) (quadRight_fst hr _ _ _ _
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner (unitInterval.symm t))
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp
      (unitInterval.symm t)))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (quadMap_keepFirstThree a b hu hv)).trans ?_))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  simp only [outRoutes]
  exact (pathPrecomp_apply coveringClass.continuous_comp _ (assocOutPath hr).symm _ _ t).symm

variable {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne MarkedPointSurface.plane.{w + 1}, trivial⟩ =
      PrTensor.PrOp.Fam.single A)

theorem outLeg_eq {W : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (f : W.1 ⟶
    puncturedPlane)
    (z : (surfaceReading 𝔾).obj W) (Q : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩) :
    ((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)).outLeg
        f z Q) =
      ((PathCocone.appIso (roundCoconeIso h hG (unmarked S') (glueOut hr)) W f).app z).app Q := by
  exact congrArg (fun i => ((PathCocone.appIso i W f).app z).app Q) (Iso.refl_trans _)

variable (u v) in
/-- The union glued, its image made the product, is the product of the rings glued. -/
theorem outProduct_eq :
    (((outPicks h hG D x y P m).unionPair h hG ≫
        besideMor h hG (unmarked S') (D.glue u v) P ((unionPiece h hG D).value x y)) ≫
      (pairPairing h hG (unmarked S') (unmarked puncturedPlane)).toAlong
        (V := ⟨markedOne (unmarked S'), trivial⟩) P _ (glueOut hr)) ≫
        lift (((markedOverlap h hG hr).actOut.obj P).map
          ((markedLayerGlue h hG hr D x y).productIso u v).inv) =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outProduct P _ _ m := by
  let π := pairPairing h hG (unmarked S') (unmarked puncturedPlane)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_id_toAlong
    (V := ⟨markedOne (unmarked S'), trivial⟩) (x := P) (glueOut hr) _).symm).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  refine congrArg (· ≫ _) ((π.isPairing _ _).hom_ext ?_ ?_)
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₁ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) (lift_id P)).trans
        (Category.comp_id _))))).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))).trans
          ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))).symm
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (fourRings_proj₁ h hG x y P m hr u v)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₂ _ _)).trans
      (Category.assoc _ _ _).symm)).trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)))))).trans ?_
    exact (fourRings_atProduct h hG x y P m D hr u v).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))).symm

variable (u v) in
/-- The rings glued in turn, back to the legs, are the unions glued in turn. -/
theorem outTwice_eq :
    (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outTwice P _ _ m) ≫
      lift (((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
          (Iso.refl _)).outLeg v y _).inv ≫
        (((roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg V v).obj y).map
          ((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
            (Iso.refl _)).outLeg u x P).inv) =
      (outPicks h hG D x y P m).laterMor h hG (glueOut hr) u v := by
  let w₀ := outPicks h hG D x y P m
  let π := pairPairing h hG (unmarked S') (unmarked puncturedPlane)
  have e : fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outTwice P _ _ m =
      w₀.gluedPair h hG (glueOut hr) u v ≫
        π.toAlong (V := ⟨markedOne (unmarked S'), trivial⟩) _ _ (glueOut hr) := by
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine congrArg (· ≫ _) ((π.isPairing _ _).hom_ext ?_ ?_)
    · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (fourRings_proj₁ h hG x y P m hr u v)).trans
            (Category.assoc _ _ _))))).trans ?_
      refine congrArg (· ≫ _) ?_
      exact ((pairPairing h hG (unmarked S') (unmarked U.1)).isPairing _ _).hom_ext
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)))).trans (fourRings_atInner h hG x y P m hr u v)
  refine (congrArg₂ (fun (o : (((roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg V v).obj
      y).obj _ ≅ _) (o' : (((roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg U u).obj
      x).obj P ≅ _) => (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).outTwice P _ _ m) ≫ lift (o.inv ≫
          (((roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg V v).obj y).map o'.inv))
    (outLeg_eq hr h hG hA v y _) (outLeg_eq hr h hG hA u x P)).trans ?_
  refine (congrArg (fun n => n ≫ lift _) (e.trans
    (w₀.laterPair_glued h hG (glueOut hr) u v).symm)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _)).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
    (Category.comp_id _))
  refine (congrArg lift ?_).trans (lift_id _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _ (Iso.hom_inv_id _)).trans
      (CategoryTheory.Functor.map_id _ _))))

variable (u v) in
/-- The union glued, as the product glued. -/
theorem outUnion_eq :
    (outPicks h hG D x y P m).unionMor h hG (glueOut hr) (D.glue u v) ≫
        lift (((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
            (Iso.refl _)).outLeg (D.glue u v) ((unionPiece h hG D).value x y) P).hom ≫
          ((markedOverlap h hG hr).actOut.obj P).map
            ((markedLayerGlue h hG hr D x y).productIso u v).inv) =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outProduct P _ _ m := by
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    ((congrArg ((outPicks h hG D x y P m).unionPair h hG ≫ ·)
      ((congrArg (fun o => roundLegMor h hG (unmarked S') (glueOut hr) (D.glue u v) P
          ((unionPiece h hG D).value x y) ≫ lift (Iso.hom o))
        (outLeg_eq hr h hG hA _ _ _)).trans
          (roundLegMor_roundCoconeIso h hG (unmarked S') (glueOut hr) P _ _))).trans
            (Category.assoc _ _ _).symm))).trans ?_
  exact outProduct_eq hr h hG D x y P m u v

variable (u v) in
/-- The product glued, turned back, is the rings glued in turn. -/
theorem outTurn_move
    (γ : Path (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outProduct P _ _ m).base
      (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outTwice P _ _ m).base)
    (hγ : ∀ t, γ t = Hom.base (fourRings h hG x y P m hr u v) ≫
      (markedRingLayers h hG hr).rightPath.symm t ≫
        inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2)) :
    move (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outProduct P _ _ m) γ ≫
        lift ((markedRingLayers h hG hr).outTurn P _ _ m).inv =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).outTwice P _ _ m := by
  have := (markedRingLayers h hG hr).isIso_outTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
    (((ringCocone 𝔾).cocone.leg V v).obj y) m
  have := (markedRingLayers h hG hr).isIso_outProduct P (((ringCocone 𝔾).cocone.leg U u).obj x)
    (((ringCocone 𝔾).cocone.leg V v).obj y) m
  refine move_lift_precomp (fourRings h hG x y P m hr u v) γ
    (move_lift_inv (φ := (markedRingLayers h hG hr).outTurn P _ _ m) _
      (move_comp_lift_pathCompare (n := (markedRingLayers h hG hr).outTwice P _ _ m)
        (n' := (markedRingLayers h hG hr).outProduct P _ _ m) _)) fun t => ?_
  exact (hγ t).trans (congrArg (_ ≫ ·)
    (pathPostcomp_apply coveringClass.continuous_comp (markedRingLayers h hG hr).rightPath
      (inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2))
      ((markedRingLayers h hG hr).outTwice_base P (((ringCocone 𝔾).cocone.leg U u).obj x)
        (((ringCocone 𝔾).cocone.leg V v).obj y) m).symm
      ((markedRingLayers h hG hr).outProduct_base P (((ringCocone 𝔾).cocone.leg U u).obj x)
        (((ringCocone 𝔾).cocone.leg V v).obj y) m).symm (unitInterval.symm t)).symm)

include hu hv in
/-- **The splitting of the layers at the puncture goes along the turn.** -/
theorem outSplit_move
    (τ : Path ((outPicks h hG D x y P m).unionMor h hG (glueOut hr) (D.glue u v)).base
      ((outPicks h hG D x y P m).laterMor h hG (glueOut hr) u v).base)
    (hτ : ∀ t, τ t = (outPicks h hG D x y P m).over ≫
      planesTriple (unmarked S') a b ≫ (outRoutes hr).turn t) :
    move ((outPicks h hG D x y P m).unionMor h hG (glueOut hr) (D.glue u v)) τ ≫
        lift ((markedLayerGlue h hG hr D x y).outSplit
          (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m u
            v).hom =
      (outPicks h hG D x y P m).laterMor h hG (glueOut hr) u v := by
  have h₁ := outUnion_eq hr h hG D x y P m u v hA
  have h₃ := outTwice_eq hr h hG D x y P m u v hA
  have s₀ := congrArg Hom.base h₁
  have s₁ := congrArg Hom.base h₃
  let γ : Path (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).outProduct P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base
      (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).outTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base :=
    τ.cast (s₀.symm.trans (Category.comp_id _)) ((Category.comp_id _).symm.trans s₁)
  have h₂ := outTurn_move hr h hG x y P m u v γ fun t =>
    (hτ t).trans (outTurn_apply hr h hG x y P m hu hv t).symm
  let γ' : Path ((outPicks h hG D x y P m).unionMor h hG (glueOut hr) (D.glue u v)).base
      (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).outTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base :=
    τ.cast rfl ((Category.comp_id _).symm.trans s₁)
  have h₁₂ := move_lift_const_comp (δ := γ) γ' h₁ h₂ fun _ => rfl
  refine Eq.trans ?_ (move_lift_comp_const τ h₁₂ h₃ fun _ => rfl)
  refine congrArg (fun x => move _ τ ≫ lift x) ?_
  simp only [RingLayers.LayerGlue.outSplit, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

end FactorizationHomology.Bridge

end
