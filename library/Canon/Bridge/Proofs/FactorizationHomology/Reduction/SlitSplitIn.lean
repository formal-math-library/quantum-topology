/-
The splitting at the marked point of two layers in the slit, along the turn.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitSplitOut

/-!
# Two layers at the marked point, split along the turn

Over a punctured surface, two unions and the marked plane, read from the marked plane outwards, the
splitting of the glued layers at the marked point is the comparison of the union glued with the
unions glued in turn, the inner one first, along the turn.

* `FactorizationHomology.Bridge.keepReversedThree`: the last three of four members, reversed.
* `inPicks`: the element with its picks.
* `inSplit_move`: the splitting.
-/

universe uA w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

/-- The components that keep the last three of four members, reversed. -/
def keepReversedThreeComponent (A B C D : MarkedPointSurface.{w + 1}) :
    ∀ i : Fin 4, Fam.Component (markedQuad A B C D).fam (markedTriple D C B).fam i
  | 0 => Sum.inl PUnit.unit
  | 1 => Sum.inr ⟨(2 : Fin 3), 𝟙 B⟩
  | 2 => Sum.inr ⟨(1 : Fin 3), 𝟙 C⟩
  | 3 => Sum.inr ⟨(0 : Fin 3), 𝟙 D⟩

theorem val_add_of_keepReversedThree {A B C D : MarkedPointSurface.{w + 1}} {i : Fin 4} {j : Fin 3}
    {f} (h : keepReversedThreeComponent A B C D i = Sum.inr ⟨j, f⟩) : i.val + j.val = 3 := by
  revert f
  fin_cases i <;> intro f h
  · exact absurd h Sum.inl_ne_inr
  all_goals (obtain ⟨rfl, -⟩ := Sigma.mk.inj (Sum.inr.inj h); rfl)

/-- Keeping the last three of four members, in reversed order. -/
def keepReversedThree (A B C D : MarkedPointSurface.{w + 1}) :
    markedQuad A B C D ⟶ markedTriple D C B :=
  ⟨⟨keepReversedThreeComponent A B C D, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext (Nat.add_right_cancel
        ((val_add_of_keepReversedThree h).trans (val_add_of_keepReversedThree h').symm))) hne⟩,
    fun j q hq => by
      fin_cases j
      exacts [⟨(3 : Fin 4), 𝟙 D, rfl, hits_id D q hq⟩, ⟨(2 : Fin 4), 𝟙 C, rfl, hits_id C q hq⟩,
        ⟨(1 : Fin 4), 𝟙 B, rfl, hits_id B q hq⟩]⟩

theorem keepReversedThree_inertTo (A B C D : MarkedPointSurface.{w + 1}) :
    keepReversedThree A B C D ≫ inertTo (markedTriple D C B) (0 : Fin 3) =
        inertTo (markedQuad A B C D) (3 : Fin 4) ∧
      keepReversedThree A B C D ≫ inertTo (markedTriple D C B) (1 : Fin 3) =
        inertTo (markedQuad A B C D) (2 : Fin 4) ∧
      keepReversedThree A B C D ≫ inertTo (markedTriple D C B) (2 : Fin 3) =
        inertTo (markedQuad A B C D) (1 : Fin 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine markedHom_ext fun i => ?_ <;>
    rw [comp_inertTo_apply, inertTo_val] <;> fin_cases i
  exacts [rfl, comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _,
    comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _, comp_member_self _,
    rfl, comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _, comp_member_self _,
    comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _,
    rfl, comp_member_self _, comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
    comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _]

theorem quadLeft_snd (S' : Surface.{w + 1} false) (b a₁ a₂ : IncreasingMap)
    (hb : ExtendsToOrigin b) (h₁ : ∀ x y, a₂ y < b x) (h₂ : ∀ x y, a₁ y < a₂ x) :
    quadLeft S' b a₁ a₂ hb h₁ h₂ ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      keepReversedThree (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
          markedPlane ≫
        layersIn b a₂ a₁ hb h₁ h₂ := by
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  fin_cases i
  · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
  · exact (comp_member_self _).trans (inr_id_comp _)
  · exact (comp_member_self _).trans (inr_id_comp _)
  · exact (comp_member_self _).trans (inr_id_comp _)

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem quadMap_keepReversedThree {U V : Surface.{w + 1} false} (a : U ⟶ Surface.plane false)
    (b : V ⟶ Surface.plane false) {u : U ⟶ puncturedPlane} {v : V ⟶ puncturedPlane}
    (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v) :
    quadMap u v ≫
        keepReversedThree (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
          markedPlane =
      keepReversedThree (unmarked S') (unmarked U) (unmarked V) markedPlane ≫
        planesTriple markedPlane b a ≫ slitTriple markedPlane := by
  subst hu hv
  refine markedHom_ext fun i => ?_
  fin_cases i
  · rfl
  · exact congrArg (fun f => (Sum.inr ⟨(2 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple markedPlane (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (1 : Fin 4))) ((Category.comp_id _).trans ((unmarkedFunctor.map_comp _ _).trans
        (Category.id_comp _).symm))
  · exact congrArg (fun f => (Sum.inr ⟨(1 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple markedPlane (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (2 : Fin 4))) ((Category.comp_id _).trans ((unmarkedFunctor.map_comp _ _).trans
        (Category.id_comp _).symm))
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 3), f⟩ : Fam.Component
      (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane).fam
      (markedTriple markedPlane (unmarked puncturedPlane) (unmarked puncturedPlane)).fam
      (3 : Fin 4))) (by
        simp only [tripleMapComponent]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)
  (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V)
  (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)

/-- The four, over the marked plane and the two unions, the inner one first. -/
def inPicks : SlitPicks markedPlane (crossHom (unmarked V.1) (unmarked U.1) ≫ D.join) m y x
    ((unionPiece h hG D).value x y) where
  pt := slitFour h hG x y P m
  over := keepReversedThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane
  base := fourInner h hG x y P m ≫ (pairPairing h hG markedPlane (unmarked V.1)).proj₁ m y
  left := fourSecond h hG x y P m
  right := fourFirst h hG x y P m
  union := fourUnion h hG x y P m D
  base_eq := (keepTwo_inertTo_zero (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1)
      markedPlane) (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide)).trans
    (keepReversedThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).1.symm
  left_eq := (fourSecond_base h hG x y P m).trans
    (keepReversedThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).2.1.symm
  right_eq := (fourFirst_base h hG x y P m).trans
    (keepReversedThree_inertTo (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).2.2.symm
  union_eq := ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.join) (keepCrossed U V)))).symm
  isIso_base := @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₂ _ _ _)
    (Pairing.isIso_proj₁ _ _ _)
  isIso_left := isIso_fourSecond h hG x y P m
  isIso_right := isIso_fourFirst h hG x y P m
  isIso_union := isIso_fourUnion h hG x y P m D
where
  keepCrossed (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}) :
      keepReversedThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane ≫
          keepLastTwo markedPlane (unmarked V.1) (unmarked U.1) ≫
            crossHom (unmarked V.1) (unmarked U.1) =
        keepTwo (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4)
          (2 : Fin 4) (show (2 : Fin 4) ≠ 1 by decide) := by
    refine markedHom_ext fun i => ?_
    fin_cases i
    · rfl
    · exact quadInr_congr ((Category.id_comp _).trans (Category.id_comp _))
    · exact quadInr_congr ((Category.id_comp _).trans (Category.id_comp _))
    · rfl

variable {a : U.1 ⟶ Surface.plane false} {b : V.1 ⟶ Surface.plane false} {u : U.1 ⟶ puncturedPlane}
  {v : V.1 ⟶ puncturedPlane} (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v)

include hu hv in
theorem inTurn_apply (t : I) :
    Hom.base (fourRings h hG x y P m hr u v) ≫ (markedRingLayers h hG hr).leftPath.symm t ≫
        inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      keepReversedThree (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane ≫
        planesTriple markedPlane b a ≫ inRoutes.turn t := by
  refine (congrArg (quadMap u v ≫ ·) (quadLeft_snd S' _ _ _
    (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial |>.mix
      extendsToOrigin_innerRadial (unitInterval.symm t))
    (mix_lt_mix squeeze_comp_inner_lt_inner_comp inner_comp_squeeze_lt_innerRadial
      (unitInterval.symm t))
    (mix_lt_mix squeeze_lt_squeeze_comp_inner squeeze_comp_lt_inner_comp
      (unitInterval.symm t)))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (quadMap_keepReversedThree a b hu hv)).trans ?_))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  simp only [inRoutes]
  exact (pathPrecomp_apply coveringClass.continuous_comp _ assocInPath.symm _ _ t).symm

variable (u v) in
/-- The union glued, its image made the product, is the product of the rings glued. -/
theorem inProduct_eq :
    (((inPicks h hG D x y P m).unionPair h hG ≫
        besideMor h hG markedPlane (D.glue u v) m ((unionPiece h hG D).value x y)) ≫
      (pairPairing h hG markedPlane (unmarked puncturedPlane)).toAlong
        (V := ⟨markedOne markedPlane, trivial⟩) m _ glueIn) ≫
        lift (((markedOverlap h hG hr).actIn.obj m).map
          ((markedLayerGlue h hG hr D x y).productIso u v).inv) =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inProduct P _ _ m := by
  let π := pairPairing h hG markedPlane (unmarked puncturedPlane)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_id_toAlong
    (V := ⟨markedOne markedPlane, trivial⟩) (x := m) glueIn _).symm).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  refine congrArg (· ≫ _) ((π.isPairing _ _).hom_ext ?_ ?_)
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₁ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) (lift_id m)).trans
        (Category.comp_id _))))).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))).symm
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (fourRings_proj₂ h hG x y P m hr u v)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₂ _ _)).trans
      (Category.assoc _ _ _).symm)).trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)))))).trans ?_
    exact (fourRings_atProduct h hG x y P m D hr u v).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))).symm

variable {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne MarkedPointSurface.plane.{w + 1}, trivial⟩ =
    PrTensor.PrOp.Fam.single A)

theorem inLeg_eq {W : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (f : W.1 ⟶ puncturedPlane) (z : (surfaceReading 𝔾).obj W)
    (Q : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :
    ((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)).inLeg
        f z Q) =
      ((PathCocone.appIso (roundCoconeIso h hG markedPlane glueIn) W f).app z).app Q :=
  congrArg (fun i => ((PathCocone.appIso i W f).app z).app Q) (Iso.refl_trans _)

variable (u v) in
/-- The rings glued in turn, back to the legs, are the unions glued in turn. -/
theorem inTwice_eq :
    (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inTwice P _ _ m) ≫
      lift (((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
          (Iso.refl _)).inLeg u x _).inv ≫
        (((roundCocone markedPlane h hG glueIn).cocone.leg U u).obj x).map
          ((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
            (Iso.refl _)).inLeg v y m).inv) =
      (inPicks h hG D x y P m).laterMor h hG glueIn v u := by
  let w₀ := inPicks h hG D x y P m
  let π := pairPairing h hG markedPlane (unmarked puncturedPlane)
  have e : fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inTwice P _ _ m =
      w₀.gluedPair h hG glueIn v u ≫
        π.toAlong (V := ⟨markedOne markedPlane, trivial⟩) _ _ glueIn := by
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine congrArg (· ≫ _) ((π.isPairing _ _).hom_ext ?_ ?_)
    · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (fourRings_proj₂ h hG x y P m hr u v)).trans
            (Category.assoc _ _ _))))).trans ?_
      refine congrArg (· ≫ _) ?_
      exact ((pairPairing h hG markedPlane (unmarked V.1)).isPairing _ _).hom_ext
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)))).trans (fourRings_atOuter h hG x y P m hr u v)
  refine (congrArg₂ (fun (o : (((roundCocone markedPlane h hG glueIn).cocone.leg U u).obj
      x).obj _ ≅ _) (o' : (((roundCocone markedPlane h hG glueIn).cocone.leg V v).obj
      y).obj m ≅ _) => (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).inTwice P _ _ m) ≫ lift (o.inv ≫
          (((roundCocone markedPlane h hG glueIn).cocone.leg U u).obj x).map o'.inv))
    (inLeg_eq hr h hG hA u x _) (inLeg_eq hr h hG hA v y m)).trans ?_
  refine (congrArg (fun n => n ≫ lift _) (e.trans
    (w₀.laterPair_glued h hG glueIn v u).symm)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _)).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
    (Category.comp_id _))
  refine (congrArg lift ?_).trans (lift_id _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _ (Iso.hom_inv_id _)).trans
      (CategoryTheory.Functor.map_id _ _))))

variable (u v) in
/-- The union glued, as the product glued. -/
theorem inUnion_eq :
    (inPicks h hG D x y P m).unionMor h hG glueIn (D.glue u v) ≫
        lift (((ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _)
            (Iso.refl _)).inLeg (D.glue u v) ((unionPiece h hG D).value x y) m).hom ≫
          ((markedOverlap h hG hr).actIn.obj m).map
            ((markedLayerGlue h hG hr D x y).productIso u v).inv) =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inProduct P _ _ m := by
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    ((congrArg ((inPicks h hG D x y P m).unionPair h hG ≫ ·)
      ((congrArg (fun o => roundLegMor h hG markedPlane glueIn (D.glue u v) m
          ((unionPiece h hG D).value x y) ≫ lift (Iso.hom o))
        (inLeg_eq hr h hG hA _ _ _)).trans
          (roundLegMor_roundCoconeIso h hG markedPlane glueIn m _ _))).trans
            (Category.assoc _ _ _).symm))).trans ?_
  exact inProduct_eq hr h hG D x y P m u v

variable (u v) in
/-- The product glued, turned back, is the rings glued in turn. -/
theorem inTurn_move
    (γ : Path (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inProduct P _ _ m).base
      (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inTwice P _ _ m).base)
    (hγ : ∀ t, γ t = Hom.base (fourRings h hG x y P m hr u v) ≫
      (markedRingLayers h hG hr).leftPath.symm t ≫
        inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2)) :
    move (fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inProduct P _ _ m) γ ≫
        lift ((markedRingLayers h hG hr).inTurn P _ _ m).inv =
      fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).inTwice P _ _ m := by
  have := (markedRingLayers h hG hr).isIso_inTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
    (((ringCocone 𝔾).cocone.leg V v).obj y) m
  have := (markedRingLayers h hG hr).isIso_inProduct P (((ringCocone 𝔾).cocone.leg U u).obj x)
    (((ringCocone 𝔾).cocone.leg V v).obj y) m
  refine move_lift_precomp (fourRings h hG x y P m hr u v) γ
    (move_lift_inv (φ := (markedRingLayers h hG hr).inTurn P _ _ m) _
      (move_comp_lift_pathCompare (n := (markedRingLayers h hG hr).inTwice P _ _ m)
        (n' := (markedRingLayers h hG hr).inProduct P _ _ m) _)) fun t => ?_
  exact (hγ t).trans (congrArg (_ ≫ ·)
    (pathPostcomp_apply coveringClass.continuous_comp (markedRingLayers h hG hr).leftPath
      (inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2))
      ((markedRingLayers h hG hr).inTwice_base P (((ringCocone 𝔾).cocone.leg U u).obj x)
        (((ringCocone 𝔾).cocone.leg V v).obj y) m).symm
      ((markedRingLayers h hG hr).inProduct_base P (((ringCocone 𝔾).cocone.leg U u).obj x)
        (((ringCocone 𝔾).cocone.leg V v).obj y) m).symm (unitInterval.symm t)).symm)

include hu hv in
/-- **The splitting of the layers at the marked point goes along the turn.** -/
theorem inSplit_move
    (τ : Path ((inPicks h hG D x y P m).unionMor h hG glueIn (D.glue u v)).base
      ((inPicks h hG D x y P m).laterMor h hG glueIn v u).base)
    (hτ : ∀ t, τ t = (inPicks h hG D x y P m).over ≫
      planesTriple markedPlane b a ≫ inRoutes.turn t) :
    move ((inPicks h hG D x y P m).unionMor h hG glueIn (D.glue u v)) τ ≫
        lift ((markedLayerGlue h hG hr D x y).intoSplit
          (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m u
            v).hom =
      (inPicks h hG D x y P m).laterMor h hG glueIn v u := by
  have h₁ := inUnion_eq hr h hG D x y P m u v hA
  have h₃ := inTwice_eq hr h hG D x y P m u v hA
  have s₀ := congrArg Hom.base h₁
  have s₁ := congrArg Hom.base h₃
  let γ : Path (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).inProduct P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base
      (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).inTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base :=
    τ.cast (s₀.symm.trans (Category.comp_id _)) ((Category.comp_id _).symm.trans s₁)
  have h₂ := inTurn_move hr h hG x y P m u v γ fun t =>
    (hτ t).trans (inTurn_apply hr h hG x y P m hu hv t).symm
  let γ' : Path ((inPicks h hG D x y P m).unionMor h hG glueIn (D.glue u v)).base
      (fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).inTwice P (((ringCocone 𝔾).cocone.leg U u).obj x)
          (((ringCocone 𝔾).cocone.leg V v).obj y) m).base :=
    τ.cast rfl ((Category.comp_id _).symm.trans s₁)
  have h₁₂ := move_lift_const_comp (δ := γ) γ' h₁ h₂ fun _ => rfl
  refine Eq.trans ?_ (move_lift_comp_const τ h₁₂ h₃ fun _ => rfl)
  refine congrArg (fun x => move _ τ ≫ lift x) ?_
  simp only [RingLayers.LayerGlue.intoSplit, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

end FactorizationHomology.Bridge

end
