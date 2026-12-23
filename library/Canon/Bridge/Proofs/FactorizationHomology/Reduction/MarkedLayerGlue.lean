/-
Unions of discs of the punctured plane glued in two layers, in the standard overlap.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRingValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingSplit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingUnion
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# Two layers of discs in the punctured plane

Any two unions of discs have a union, and embedded in the two standard layers of the punctured
plane it carries a pair of objects to the product of their images.

* `FactorizationHomology.Bridge.DiscSum`: a union of two unions of discs; `exists_discSum`.
* `DiscSum.glue`: the union in two layers; `DiscSum.continuous_glue`.
* `markedLayerGlue`: the layers glued in the standard overlap.
-/

universe uA w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor IncreasingMap

/-- A union of two unions of discs. -/
structure DiscSum (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}) where
  /-- The union. -/
  union : {D : Surface.{w + 1} false // D.IsDiskUnion false}
  /-- The first part. -/
  inl : U.1 ⟶ union.1
  /-- The second part. -/
  inr : V.1 ⟶ union.1
  isUnion : IsBinaryDisjointUnion (Surface.forget false) U.1 V.1 union.1 inl inr

theorem exists_discSum (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}) :
    Nonempty (DiscSum U V) := by
  obtain ⟨K, inl, inr, hK, h⟩ := Surface.exists_sum_of_isDiskUnion U.1 V.1 U.2 V.2
  exact ⟨⟨⟨K, hK⟩, inl, inr, h⟩⟩

namespace DiscSum

variable {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)
  (u : U.1 ⟶ puncturedPlane.{w + 1}) (v : V.1 ⟶ puncturedPlane.{w + 1})

include D in
theorem exists_layers : ∃ g : D.union.1 ⟶ puncturedPlane.{w + 1},
    D.inl ≫ g = u ≫ radialPunctured IncreasingMap.squeeze ∧
      D.inr ≫ g = v ≫ radialPunctured innerRadial :=
  D.isUnion.2.2.2.2 _ _ _
    (Surface.Hom.injective (u ≫ radialPunctured IncreasingMap.squeeze))
    (Surface.Hom.injective (v ≫ radialPunctured innerRadial))
    (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      radialPunctured_ne squeeze_lt_innerRadial (Surface.Hom.toContinuousMap u x)
        (Surface.Hom.toContinuousMap v y)
        ((forget_map_comp_apply u (radialPunctured IncreasingMap.squeeze) x).symm.trans
          (hx.trans (hy.symm.trans (forget_map_comp_apply v (radialPunctured innerRadial) y)))))

/-- The union in the two layers. -/
def glue : D.union.1 ⟶ puncturedPlane :=
  (D.exists_layers u v).choose

theorem inl_glue : D.inl ≫ D.glue u v = u ≫ radialPunctured IncreasingMap.squeeze :=
  (D.exists_layers u v).choose_spec.1

theorem inr_glue : D.inr ≫ D.glue u v = v ≫ radialPunctured innerRadial :=
  (D.exists_layers u v).choose_spec.2

theorem continuous_glue :
    Continuous fun q : (U.1 ⟶ puncturedPlane.{w + 1}) × (V.1 ⟶ puncturedPlane.{w + 1}) =>
      D.glue q.1 q.2 := by
  refine (D.isUnion.2.2.2.1 puncturedPlane).continuous_iff.2 ?_
  simp only [Function.comp_def, inl_glue, inr_glue]
  exact ((Surface.continuous_comp false _ _ _).comp (continuous_fst.prodMk continuous_const)).prodMk
    ((Surface.continuous_comp false _ _ _).comp (continuous_snd.prodMk continuous_const))

/-- The union as a pair glued. -/
def join : markedPair (unmarked U.1) (unmarked V.1) ⟶ markedOne (unmarked D.union.1) :=
  pairTo (unmarkedFunctor.map D.inl) (unmarkedFunctor.map D.inr) D.isUnion.2.1
    fun _ hq => absurd hq (Finset.notMem_empty _)

/-- The pair of two morphisms to the punctured plane. -/
abbrev pairMor : markedPair (unmarked U.1) (unmarked V.1) ⟶
    markedPair (unmarked puncturedPlane) (unmarked puncturedPlane) :=
  pairMap (unmarkedFunctor.map u) (unmarkedFunctor.map v) (hits_unmarked _) (hits_unmarked _)

theorem join_glue : D.join ≫ unmarkedOne.map (D.glue u v) = pairMor u v ≫ glueR :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by
    fin_cases i
    · exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1))
        (((unmarkedFunctor.map_comp _ _).symm.trans
          (congrArg unmarkedFunctor.map (D.inl_glue u v))).trans (unmarkedFunctor.map_comp _ _)))
    · exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1))
        (((unmarkedFunctor.map_comp _ _).symm.trans
          (congrArg unmarkedFunctor.map (D.inr_glue u v))).trans (unmarkedFunctor.map_comp _ _)))))

end DiscSum

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)

/-- The isotopies act on the cocone at the punctured plane by the reading. -/
theorem ringCocone_move {W₀ : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {f f' : W₀.1 ⟶ puncturedPlane.{w + 1}} (γ : Path f f') (z : (surfaceReading 𝔾).obj W₀) :
    ((ringCocone 𝔾).action.move W₀ γ).app z =
      (((markedReading 𝔾).map ⟨markedOne (unmarked W₀.1), trivial⟩
        ⟨markedOne (unmarked puncturedPlane), trivial⟩).map (X := ⟨unmarkedOne.map f⟩)
          (Y := ⟨unmarkedOne.map f'⟩)
            (Path.Homotopic.Quotient.mk (γ.map (continuous_unmarkedOne _ _)))).app z :=
  rfl

/-- The pair of the two unions, glued. -/
abbrev unionPiece : RingLayers.UnionPiece (F := markedReading 𝔾)
    (U := ⟨markedOne (unmarked U.1), trivial⟩) (V := ⟨markedOne (unmarked V.1), trivial⟩) where
  both := ⟨markedPair (unmarked U.1) (unmarked V.1), trivial⟩
  pairing := pairPairing h hG (unmarked U.1) (unmarked V.1)
  union := ⟨markedOne (unmarked D.union.1), trivial⟩
  join := D.join

theorem pairMor_fst (u : U.1 ⟶ puncturedPlane.{w + 1}) (v : V.1 ⟶ puncturedPlane.{w + 1}) :
    DiscSum.pairMor u v ≫
        inertTo (markedPair (unmarked puncturedPlane) (unmarked puncturedPlane)) (0 : Fin 2) =
      inertTo (markedPair (unmarked U.1) (unmarked V.1)) (0 : Fin 2) ≫ unmarkedOne.map u :=
  (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).1

theorem pairMor_snd (u : U.1 ⟶ puncturedPlane.{w + 1}) (v : V.1 ⟶ puncturedPlane.{w + 1}) :
    DiscSum.pairMor u v ≫
        inertTo (markedPair (unmarked puncturedPlane) (unmarked puncturedPlane)) (1 : Fin 2) =
      inertTo (markedPair (unmarked U.1) (unmarked V.1)) (1 : Fin 2) ≫ unmarkedOne.map v :=
  (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).2

theorem continuous_pairMor :
    Continuous fun q : (U.1 ⟶ puncturedPlane.{w + 1}) × (V.1 ⟶ puncturedPlane.{w + 1}) =>
      DiscSum.pairMor q.1 q.2 :=
  continuous_pairMap (fun q : (U.1 ⟶ puncturedPlane.{w + 1}) × (V.1 ⟶ puncturedPlane.{w + 1}) =>
      unmarkedFunctor.map q.1) (fun q => unmarkedFunctor.map q.2)
    ((continuous_unmarkedFunctor_map _ _).comp continuous_fst)
    ((continuous_unmarkedFunctor_map _ _).comp continuous_snd) (fun _ => hits_unmarked _)
    fun _ => hits_unmarked _

/-- **Unions glued in two layers of the standard overlap.** -/
def markedLayerGlue (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V) :
    (markedRingLayers h hG hr).LayerGlue (ringCocone 𝔾) x y where
  union := D.union
  value := (unionPiece h hG D).value x y
  glue := D.glue
  continuous_glue := D.continuous_glue
  productIso u v := RingLayers.UnionPiece.productIso (markedRingLayers h hG hr) (unionPiece h hG D)
    (DiscSum.pairMor u v) (pairMor_fst u v) (pairMor_snd u v)
    (unmarkedOne.map (D.glue u v)) x y (D.join_glue u v)
  product_move {u u' v v'} γ δ := by
    have key := RingLayers.UnionPiece.product_move (markedRingLayers h hG hr) (unionPiece h hG D)
      (DiscSum.pairMor u v) (pairMor_fst u v) (pairMor_snd u v) (unmarkedOne.map (D.glue u v)) x y
      (pairMor_fst u' v') (pairMor_snd u' v') (γ.map (continuous_unmarkedOne _ _))
      (δ.map (continuous_unmarkedOne _ _))
      (((γ.prod δ).map D.continuous_glue).map (continuous_unmarkedOne _ _))
      ((γ.prod δ).map continuous_pairMor) (fun t => pairMor_fst (γ t) (δ t))
      (fun t => pairMor_snd (γ t) (δ t)) (D.join_glue u v) (D.join_glue u' v')
      fun t => D.join_glue (γ t) (δ t)
    rw [ringCocone_move γ x, ringCocone_move δ y]
    exact (congrArg (· ≫ _) (ringCocone_move ((γ.prod δ).map D.continuous_glue)
      ((unionPiece h hG D).value x y))).trans key

variable {A : Type uA} [Category.{w} A]
  {d : AttachmentPair A ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
    ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)}
  {R : RoundAttachments d (surfaceReading 𝔾)}
  (iOut : R.out ≅ roundCocone (unmarked S') h hG (glueOut hr))
  (iIn : R.into ≅ roundCocone markedPlane h hG glueIn)

/-- The turns at the legs match the attachments, where the layers in the slit split as products. -/
theorem turnsMatch_ringFilling
    (hslit : ∀ {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V) x y P m,
      (markedLayerGlue h hG hr D x y).IsSlitProduct (ringFilling h hG hr iOut iIn) P m)
    (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
    (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)
    (U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (u : U.1 ⟶ puncturedPlane)
    (x : (surfaceReading 𝔾).obj U) (v : V.1 ⟶ puncturedPlane) (y : (surfaceReading 𝔾).obj V) :
    (markedRingLayers h hG hr).TurnsMatch (ringFilling h hG hr iOut iIn) P m u x v y :=
  let D := (exists_discSum U V).some
  (markedLayerGlue h hG hr D x y).turnsMatch (ringFilling h hG hr iOut iIn) P m u v
    (hslit D x y P m)

end FactorizationHomology.Bridge

end
