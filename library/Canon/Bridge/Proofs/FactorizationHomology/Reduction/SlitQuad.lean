/-
The element of a surface, two unions of discs and the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementMoves
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterQuad
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RoundElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitPlanes

/-!
# Two unions between a punctured surface and the marked plane

A pair of objects on each side gives an element over the family of four. It maps to the pair of the
two unions, to their union and, along two morphisms to the plane without its origin, to the four of
the standard layers, whose picks are then those of the carried pairs.

* `FactorizationHomology.Bridge.quadMap`: the morphism of families of four.
* `slitFour`: the element; `fourPairs`, `fourUnion`: to the pair and the union.
* `fourRings`: to the four of the layers; `fourRings_atProduct`: its product is the union carried.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {S' : Surface.{w + 1} false}

/-- Two unions mapped to two punctured planes, between a surface and the marked plane. -/
def quadMap {U V : Surface.{w + 1} false} (u : U ⟶ puncturedPlane) (v : V ⟶ puncturedPlane) :
    markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane ⟶ standardQuad S' :=
  quadHom (Y := standardQuad S') ![0, 1, 2, 3] (𝟙 _) (unmarkedFunctor.map u) (unmarkedFunctor.map v)
    (𝟙 _)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 4) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 4) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 4) ≠ 3 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 4) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 4) ≠ 3 by decide),
      quadValue_disjoint _ _ (show (2 : Fin 4) ≠ 3 by decide)⟩
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact absurd hq (Finset.notMem_empty _)
      · exact absurd hq (Finset.notMem_empty _)
      · exact Or.inr ⟨q, congrArg (Sigma.mk _)
          (MarkedPointSurface.forget.map_id_apply markedPlane q)⟩

theorem quadMap_keepOuter {U V : Surface.{w + 1} false} (u : U ⟶ puncturedPlane)
    (v : V ⟶ puncturedPlane) :
    quadMap u v ≫ keepTwo (standardQuad S') (0 : Fin 4) (1 : Fin 4)
        (show (1 : Fin 4) ≠ 0 by decide) =
      keepTwo (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane) (0 : Fin 4)
          (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide) ≫ besideArrow (unmarked S') u := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact quadInr_congr rfl
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rfl
  · rfl

theorem quadMap_keepInner {U V : Surface.{w + 1} false} (u : U ⟶ puncturedPlane)
    (v : V ⟶ puncturedPlane) :
    quadMap u v ≫ keepTwo (standardQuad S') (3 : Fin 4) (2 : Fin 4)
        (show (2 : Fin 4) ≠ 3 by decide) =
      keepTwo (markedQuad (unmarked S') (unmarked U) (unmarked V) markedPlane) (3 : Fin 4)
          (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide) ≫ besideArrow markedPlane v := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact quadInr_congr rfl

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V)
  (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)

/-- A surface, two unions and the marked plane with objects. -/
abbrev slitFour : (markedReading 𝔾).Elements :=
  (quadPairing h hG (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).pt
    ((pairPairing h hG (unmarked S') (unmarked U.1)).value.obj (P, x))
    ((pairPairing h hG markedPlane (unmarked V.1)).value.obj (m, y))

/-- The surface and the first union. -/
abbrev fourOuter : slitFour h hG x y P m ⟶ (pairPairing h hG (unmarked S') (unmarked U.1)).pt P x :=
  (quadPairing h hG (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).proj₁ _ _

/-- The marked plane and the second union. -/
abbrev fourInner : slitFour h hG x y P m ⟶ (pairPairing h hG markedPlane (unmarked V.1)).pt m y :=
  (quadPairing h hG (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane).proj₂ _ _

/-- The first union. -/
def fourFirst : slitFour h hG x y P m ⟶ ⟨⟨markedOne (unmarked U.1), trivial⟩, x⟩ :=
  fourOuter h hG x y P m ≫ (pairPairing h hG (unmarked S') (unmarked U.1)).proj₂ P x

/-- The second union. -/
def fourSecond : slitFour h hG x y P m ⟶ ⟨⟨markedOne (unmarked V.1), trivial⟩, y⟩ :=
  fourInner h hG x y P m ≫ (pairPairing h hG markedPlane (unmarked V.1)).proj₂ m y

theorem fourFirst_base : Hom.base (fourFirst h hG x y P m) =
    inertTo (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4) :=
  keepTwo_inertTo_one (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane)
    (0 : Fin 4) (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide)

theorem fourSecond_base : Hom.base (fourSecond h hG x y P m) =
    inertTo (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (2 : Fin 4) :=
  keepTwo_inertTo_one (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane)
    (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide)

instance isIso_fourFirst : IsIso (Hom.fibre (fourFirst h hG x y P m)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₁ _ _ _) (Pairing.isIso_proj₂ _ _ _)

instance isIso_fourSecond : IsIso (Hom.fibre (fourSecond h hG x y P m)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₂ _ _ _) (Pairing.isIso_proj₂ _ _ _)

/-- The two unions alone. -/
def fourPairs : slitFour h hG x y P m ⟶ (pairPairing h hG (unmarked U.1) (unmarked V.1)).pt x y :=
  (pairPairing h hG (unmarked U.1) (unmarked V.1)).toPair x y (fourFirst h hG x y P m)
    (fourSecond h hG x y P m)
    (keepTwo (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4)
      (2 : Fin 4) (show (2 : Fin 4) ≠ 1 by decide))
    ((keepTwo_inertTo_zero
      (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4) (2 : Fin 4)
          (show (2 : Fin 4) ≠ 1 by decide)).trans
      (fourFirst_base h hG x y P m).symm)
    ((keepTwo_inertTo_one
      (markedQuad (unmarked S') (unmarked U.1) (unmarked V.1) markedPlane) (1 : Fin 4) (2 : Fin 4)
          (show (2 : Fin 4) ≠ 1 by decide)).trans
      (fourSecond_base h hG x y P m).symm)

instance isIso_fourPairs : IsIso (Hom.fibre (fourPairs h hG x y P m)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

variable (D : DiscSum U V)

/-- The union of the two. -/
def fourUnion : slitFour h hG x y P m ⟶
    ⟨⟨markedOne (unmarked D.union.1), trivial⟩, (unionPiece h hG D).value x y⟩ :=
  fourPairs h hG x y P m ≫
    (pairPairing h hG (unmarked U.1) (unmarked V.1)).toAlong
      (V := ⟨markedOne (unmarked D.union.1), trivial⟩) x y D.join

instance isIso_fourUnion : IsIso (Hom.fibre (fourUnion h hG x y P m D)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (isIso_fourPairs h hG x y P m)
    (Pairing.isIso_toAlong _ _)

variable {S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  (u : U.1 ⟶ puncturedPlane) (v : V.1 ⟶ puncturedPlane)

/-- The two unions carried to the four of the standard layers. -/
def fourRings : slitFour h hG x y P m ⟶ (markedRingLayers h hG hr).fourPt P
    (((ringCocone 𝔾).cocone.leg U u).obj x) (((ringCocone 𝔾).cocone.leg V v).obj y) m :=
  (markedRingLayers h hG hr).pairFour.toPair _ _
    (fourOuter h hG x y P m ≫ besideMor h hG (unmarked S') u P x)
    (fourInner h hG x y P m ≫ besideMor h hG markedPlane v m y)
    (quadMap u v) (quadMap_keepOuter u v) (quadMap_keepInner u v)

theorem fourRings_proj₁ :
    fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).pairFour.proj₁ _ _ =
      fourOuter h hG x y P m ≫ besideMor h hG (unmarked S') u P x :=
  Pairing.toPair_proj₁ _ _ _ _ _ _ _ _

theorem fourRings_proj₂ :
    fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).pairFour.proj₂ _ _ =
      fourInner h hG x y P m ≫ besideMor h hG markedPlane v m y :=
  Pairing.toPair_proj₂ _ _ _ _ _ _ _ _

theorem fourRings_atInner :
    fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).atInner P _ _ m =
      fourSecond h hG x y P m ≫ carry (F := markedReading 𝔾)
        (X := ⟨markedOne (unmarked V.1), trivial⟩)
        (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map v) y :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (fourRings_proj₂ h hG x y P m hr u v)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans (Category.assoc _ _
          _).symm)))

theorem fourRings_atOuter :
    fourRings h hG x y P m hr u v ≫ (markedRingLayers h hG hr).atOuter P _ _ m =
      fourFirst h hG x y P m ≫ carry (F := markedReading 𝔾)
        (X := ⟨markedOne (unmarked U.1), trivial⟩)
        (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map u) x :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (fourRings_proj₁ h hG x y P m hr u v)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans (Category.assoc _ _
          _).symm)))

/-- The union carried, through the comparison, is the product. -/
theorem toUnion_productIso_inv :
    RingLayers.UnionPiece.toUnion (G := markedOverlap h hG hr) (unionPiece h hG D)
        (unmarkedOne.map (D.glue u v)) x y ≫
      lift ((markedLayerGlue h hG hr D x y).productIso u v).inv =
      RingLayers.UnionPiece.toProduct (markedRingLayers h hG hr) (unionPiece h hG D)
        (DiscSum.pairMor u v) (pairMor_fst u v) (pairMor_snd u v) x y := by
  have := RingLayers.UnionPiece.isIso_toProduct (markedRingLayers h hG hr) (unionPiece h hG D)
    (DiscSum.pairMor u v) (pairMor_fst u v) (pairMor_snd u v) x y
  have := RingLayers.UnionPiece.isIso_toUnion (G := markedOverlap h hG hr) (unionPiece h hG D)
    (unmarkedOne.map (D.glue u v)) x y
  refine (congrArg (· ≫ _) (move_eq_self _ _ fun _ => ?_).symm).trans
    (move_lift_inv (φ := (markedLayerGlue h hG hr D x y).productIso u v) _
      (move_comp_lift_pathCompare (n := RingLayers.UnionPiece.toProduct (markedRingLayers h hG hr)
        (unionPiece h hG D) (DiscSum.pairMor u v) (pairMor_fst u v) (pairMor_snd u v) x y)
        (n' := RingLayers.UnionPiece.toUnion (G := markedOverlap h hG hr) (unionPiece h hG D)
          (unmarkedOne.map (D.glue u v)) x y) _))
  exact (D.join_glue u v).symm

/-- **The product of the carried unions is their union carried.** -/
theorem fourRings_atProduct :
    (fourUnion h hG x y P m D ≫ carry (F := markedReading 𝔾)
        (X := ⟨markedOne (unmarked D.union.1), trivial⟩)
        (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map (D.glue u v))
        ((unionPiece h hG D).value x y)) ≫
        lift ((markedLayerGlue h hG hr D x y).productIso u v).inv =
      fourRings h hG x y P m hr u v ≫
        (markedRingLayers h hG hr).atProduct P _ _ m := by
  let L := markedRingLayers h hG hr
  have e := toUnion_productIso_inv h hG x y D hr u v
  refine (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (fourPairs h hG x y P m ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      (Eq.trans ?_ (Category.assoc _ _ _)))))
  refine congrArg (· ≫ _) ((L.pairRings.isPairing _ _).hom_ext ?_ ?_)
  · refine Eq.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))))) ?_
    exact (fourRings_atOuter h hG x y P m hr u v).symm.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))).symm
  · refine Eq.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))) ?_
    exact (fourRings_atInner h hG x y P m hr u v).symm.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))).symm

end FactorizationHomology.Bridge

end
