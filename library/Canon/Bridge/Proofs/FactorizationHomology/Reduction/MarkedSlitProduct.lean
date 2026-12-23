/-
Two layers of the standard overlap split in the slit as their product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSplit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitInHomotopy
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitOutHomotopy
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductCompare
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitRouteSplit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitSplitIn

/-!
# Layers in the slit split as products

At the puncture and at the marked point the way round the turn and the way through the product are
homotopic, so the splitting of two layers in the slit is associativity of attaching their product.

* `outAssoc_move`, `inAssoc_move`: associativity at the element of the picks.
* `outSplit_slit`, `inSplit_slit`: the splittings at the two sites.
* `outSplit_product`, `inSplit_product`: the same, read in the category of the plane.
* `isSlitProduct_markedLayerGlue`: the layers split as products.
-/

universe v u w vC uC

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {W W' : F.Elements}
  {X : {D : C // P D}} {a b : F.obj X} {n : W ⟶ ⟨X, a⟩} {n' : W ⟶ ⟨X, b⟩} {φ : a ⟶ b}

/-- A comparison holds for morphisms through another. -/
theorem move_lift_through (l : W' ⟶ W) {m : W' ⟶ ⟨X, a⟩} {m' : W' ⟶ ⟨X, b⟩}
    {δ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')}
    (h : move n δ ≫ lift φ = n') (e : m = l ≫ n) (e' : m' = l ≫ n')
    (γ : Path (Hom.base (Y := ⟨X, a⟩) m) (Hom.base (Y := ⟨X, b⟩) m'))
    (ht : ∀ t, γ t = Hom.base l ≫ δ t) : move m γ ≫ lift φ = m' := by
  subst e e'
  exact move_lift_precomp l γ h ht

end DiskFunctor.Elements

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

namespace SlitPicks

variable {X : MarkedPointSurface.{w + 1}} {A B K : {D : Surface.{w + 1} false // D.IsDiskUnion
    false}}
  {join : markedPair (unmarked A.1) (unmarked B.1) ⟶ markedOne (unmarked K.1)}
  {P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩} {xA : (surfaceReading 𝔾).obj A}
  {xB : (surfaceReading 𝔾).obj B} {xK : (surfaceReading 𝔾).obj K}
  (w₀ : SlitPicks X join P xA xB xK) (a : A.1 ⟶ Surface.plane false)
  (b : B.1 ⟶ Surface.plane false)

theorem twicePick_proj₁ : w₀.twicePick h hG a b ≫
    (triplePairing h hG X MarkedPointSurface.plane MarkedPointSurface.plane).proj₁ _ _ =
      w₀.firstPair h hG ≫ besideMor h hG X a P xA :=
  Pairing.toPair_proj₁ _ _ _ _ _ _ _ _

theorem twicePick_proj₂ : w₀.twicePick h hG a b ≫
    (triplePairing h hG X MarkedPointSurface.plane MarkedPointSurface.plane).proj₂ _ _ =
      w₀.rightCarried b :=
  Pairing.toPair_proj₂ _ _ _ _ _ _ _ _

section Site

variable {β : Path planesMulHom.{w + 1}
    (crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom)}
  (f : X ⟶ X) (g : MarkedPointSurface.plane ⟶ X)
  (hd : Disjoint (range (MarkedPointSurface.forget.map f))
    (range (MarkedPointSurface.forget.map g)))
  (hc : ∀ q ∈ X.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
    q ∈ range (MarkedPointSurface.forget.map g))
  (α : Path (markedAttachBesideHom X f g hd hc ≫ pairTo f g hd hc)
    (besideMulHom X ≫ pairTo f g hd hc))
  (υ : Path (addEmpty X (Surface.plane false) ≫ pairTo f g hd hc) (𝟙 (markedOne X)))
  (l : Path (pairTo f g hd hc) (pairTo f g hd hc))

/-- At a site the element of the picks gives the first union attached. -/
theorem twice_firstMor_proj₁ :
    (w₀.twicePick h hG a b ≫ (markedSite h hG β X f g hd hc α υ l).firstMor P
        ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) ≫
        (markedSite h hG β X f g hd hc α υ l).pair.proj₁ _ _ =
      w₀.firstPair h hG ≫ attachedDiscMor h hG a P xA (pairTo f g hd hc) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (w₀.twicePick_proj₁ h hG a b)).trans
      (Category.assoc _ _ _))))

theorem twice_firstMor_proj₂ :
    (w₀.twicePick h hG a b ≫ (markedSite h hG β X f g hd hc α υ l).firstMor P
        ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) ≫
        (markedSite h hG β X f g hd hc α υ l).pair.proj₂ _ _ =
      w₀.rightCarried b :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans
    (w₀.twicePick_proj₂ h hG a b))

theorem twice_discsMor :
    w₀.twicePick h hG a b ≫ (markedSite h hG β X f g hd hc α υ l).discsMor P
        ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) = w₀.discsPair h hG a b := by
  refine ((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).isPairing
    _ _).hom_ext ?_ ?_
  · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (w₀.twicePick_proj₁ h hG a b)).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))
  · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans (w₀.twicePick_proj₂ h hG a b))

/-- At a site the element of the picks gives the product beside the surface. -/
theorem twice_productMor :
    w₀.twicePick h hG a b ≫ (markedSite h hG β X f g hd hc α υ l).productMor P
        ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) = w₀.mulPair h hG a b := by
  refine ((pairPairing h hG X MarkedPointSurface.plane).isPairing _ _).hom_ext ?_ ?_
  · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (w₀.twicePick_proj₁ h hG a b)).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))
  · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (twice_discsMor h hG w₀ a b f g hd hc α υ l))))

end Site

end SlitPicks

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)
  (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V)
  (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)
  (a : U.1 ⟶ Surface.plane false) (b : V.1 ⟶ Surface.plane false)

/-- The value of the union of the two. -/
abbrev slitUnionValue : (surfaceReading 𝔾).obj D.union :=
  (unionPiece h hG D).value x y

theorem fourPairs_pairPlanes :
    fourPairs h hG x y P m ≫ pairPlanes a b h hG x y =
      (outPicks h hG D x y P m).discsPair h hG a b := by
  refine ((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).isPairing
    _ _).hom_ext ?_ ?_
  · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))))
  · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))

theorem outCarried_eq : (outPicks h hG D x y P m).unionCarried (D.layered a b) =
    fourPairs h hG x y P m ≫ pairUnion D a b h hG x y :=
  Category.assoc _ _ _

theorem outMul_eq : (outPicks h hG D x y P m).mulPick h hG a b =
    fourPairs h hG x y P m ≫ pairProduct a b h hG x y :=
  ((congrArg (· ≫ _) (fourPairs_pairPlanes h hG D x y P m a b)).symm.trans (Category.assoc _ _ _))

theorem outLayer_apply (t : I) :
    Hom.base (fourPairs h hG x y P m) ≫ pairLayerPath D a b h hG x y t =
      ((outPicks h hG D x y P m).over ≫
        keepLastTwo (unmarked S') (unmarked U.1) (unmarked V.1) ≫ planesPairMap a b) ≫
          (outRoutes hr).product t :=
  (congrArg (_ ≫ ·) (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ layerPlanesPath t)
      ((congrArg (· ≫ planesPairMap a b) (outPicks.keepOuter U V)).symm.trans
        (Category.assoc _ _ _))))

/-- The layers carried are, along their isotopy, the product. -/
theorem outLayer_move
    (π : Path ((outPicks h hG D x y P m).unionCarried (D.layered a b)).base
      ((outPicks h hG D x y P m).mulPick h hG a b).base)
    (hπ : ∀ t, π t = ((outPicks h hG D x y P m).over ≫
      keepLastTwo (unmarked S') (unmarked U.1) (unmarked V.1) ≫ planesPairMap a b) ≫
        (outRoutes hr).product t) :
    move ((outPicks h hG D x y P m).unionCarried (D.layered a b)) π ≫
        lift (layerCompare D a b h hG x y).hom =
      (outPicks h hG D x y P m).mulPick h hG a b :=
  move_lift_through (fourPairs h hG x y P m)
    (move_comp_lift_pathCompare (n := pairUnion D a b h hG x y)
      (n' := pairProduct a b h hG x y) (pairLayerPath D a b h hG x y))
    (outCarried_eq h hG D x y P m a b) (outMul_eq h hG D x y P m a b) π
    fun t => (hπ t).trans (outLayer_apply h hG hr D x y P m a b t).symm

/-- At the puncture associativity goes along its path. -/
theorem outAssoc_move
    (δ : Path ((outPicks h hG D x y P m).mulAttached h hG (outRoutes hr) a b).base
      ((outPicks h hG D x y P m).attachedMor h hG (outRoutes hr) a b).base)
    (hδ : ∀ t, δ t = ((outPicks h hG D x y P m).over ≫ planesTriple (unmarked S') a b) ≫
      (outRoutes hr).assoc.symm t) :
    move ((outPicks h hG D x y P m).mulAttached h hG (outRoutes hr) a b) δ ≫
        lift ((punctureSite h hG hr).assoc P
          ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)
          ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)).inv =
      (outPicks h hG D x y P m).attachedMor h hG (outRoutes hr) a b := by
  let w₀ := outPicks h hG D x y P m
  let O := punctureSite h hG hr
  refine AttachSite.move_assoc O (w₀.twicePick h hG a b) ?_ ?_ δ hδ
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((pairPairing h hG (unmarked S') MarkedPointSurface.plane).isPairing _ _).hom_ext
        ((SlitPicks.twice_firstMor_proj₁ h hG w₀ a b _ _ _ _ _ _ _).trans
          (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm)
        ((SlitPicks.twice_firstMor_proj₂ h hG w₀ a b _ _ _ _ _ _ _).trans
          (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (SlitPicks.twice_productMor h hG w₀ a b _ _ _ _ _ _ _))

theorem inCarried_eq : (inPicks h hG D x y P m).unionCarried (D.layered a b) =
    fourPairs h hG x y P m ≫ pairUnion D a b h hG x y :=
  Category.assoc _ _ _

theorem fourPairs_pairPlanes_swap :
    fourPairs h hG x y P m ≫ pairPlanes a b h hG x y ≫
        (planeOperations h hG planesBraidPath).swapMor _ _ =
      (inPicks h hG D x y P m).discsPair h hG b a := by
  let π := pairPairing h hG MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane
  refine (π.isPairing _ _).hom_ext ?_ ?_
  · refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans
        (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)))).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))
  · refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans
        (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)))).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))))

theorem inMul_eq : (inPicks h hG D x y P m).mulPick h hG b a =
    fourPairs h hG x y P m ≫ pairSwapped a b h hG x y :=
  (congrArg (· ≫ _) (fourPairs_pairPlanes_swap h hG D x y P m a b)).symm.trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

theorem inLayer_apply (t : I) :
    Hom.base (fourPairs h hG x y P m) ≫ pairCrossedPath D a b h hG x y t =
      ((inPicks h hG D x y P m).over ≫
        keepLastTwo markedPlane (unmarked V.1) (unmarked U.1) ≫ planesPairMap b a) ≫
          inRoutes.product t := by
  refine (congrArg (_ ≫ ·) (pairCrossedPath_apply D a b h hG x y t)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (planesPairMap b a ≫ innerFirstPath t)) ?_).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ innerFirstPath t) (Category.assoc _ _ _)))
  refine (congrArg (· ≫ crossHom (unmarked U.1) (unmarked V.1))
    (inPicks.keepCrossed U V).symm).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (crossHom_crossHom _ _)).trans (Category.comp_id _))

/-- The layers carried are, along their isotopy, the product in the other order. -/
theorem inLayer_move
    (π : Path ((inPicks h hG D x y P m).unionCarried (D.layered a b)).base
      ((inPicks h hG D x y P m).mulPick h hG b a).base)
    (hπ : ∀ t, π t = ((inPicks h hG D x y P m).over ≫
      keepLastTwo markedPlane (unmarked V.1) (unmarked U.1) ≫ planesPairMap b a) ≫
        inRoutes.product t) :
    move ((inPicks h hG D x y P m).unionCarried (D.layered a b)) π ≫
        lift ((layerCompare D a b h hG x y).hom ≫
          ((planeOperations h hG planesBraidPath).braid _ _).hom) =
      (inPicks h hG D x y P m).mulPick h hG b a :=
  move_lift_through (fourPairs h hG x y P m) (layerCompare_braid_move D a b h hG x y)
    (inCarried_eq h hG D x y P m a b) (inMul_eq h hG D x y P m a b) π
    fun t => (hπ t).trans (inLayer_apply h hG D x y P m a b t).symm

/-- At the marked point associativity goes along its path. -/
theorem inAssoc_move
    (δ : Path ((inPicks h hG D x y P m).mulAttached h hG inRoutes b a).base
      ((inPicks h hG D x y P m).attachedMor h hG inRoutes b a).base)
    (hδ : ∀ t, δ t = ((inPicks h hG D x y P m).over ≫ planesTriple markedPlane b a) ≫
      inRoutes.assoc.symm t) :
    move ((inPicks h hG D x y P m).mulAttached h hG inRoutes b a) δ ≫
        lift ((pointSite h hG).assoc m
          ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)
          ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)).inv =
      (inPicks h hG D x y P m).attachedMor h hG inRoutes b a := by
  let w₀ := inPicks h hG D x y P m
  refine AttachSite.move_assoc (pointSite h hG) (w₀.twicePick h hG b a) ?_ ?_ δ hδ
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((pairPairing h hG markedPlane MarkedPointSurface.plane).isPairing _ _).hom_ext
        ((SlitPicks.twice_firstMor_proj₁ h hG w₀ b a _ _ _ _ _ _ _).trans
          (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm)
        ((SlitPicks.twice_firstMor_proj₂ h hG w₀ b a _ _ _ _ _ _ _).trans
          (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (SlitPicks.twice_productMor h hG w₀ b a _ _ _ _ _ _ _))

variable {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne MarkedPointSurface.plane.{w + 1}, trivial⟩ =
    PrTensor.PrOp.Fam.single A)
  {u : U.1 ⟶ puncturedPlane} {v : V.1 ⟶ puncturedPlane}
  (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v)

set_option maxHeartbeats 1600000 in
/-- **At the puncture the layers split as their product attached.** -/
theorem outSplit_slit :
    ((markedLayerGlue h hG hr D x y).outSplit
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m u
          v).hom ≫
      (pathCompare (roundLegMor h hG (unmarked S') (glueOut hr) v
          ((((roundCocone (unmarked S') h hG (glueOut hr)).cocone.leg U u).obj x).obj P) y)
        (attachedDiscMor h hG b _ y (insHom hr)) (slitDiscPath (outSlitPath hr) b hv)).hom ≫
      ((punctureSite h hG hr).act.obj ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)).map
        (pathCompare (roundLegMor h hG (unmarked S') (glueOut hr) u P x)
          (attachedDiscMor h hG a P x (insHom hr)) (slitDiscPath (outSlitPath hr) a hu)).hom =
      (pathCompare (roundLegMor h hG (unmarked S') (glueOut hr) (D.glue u v) P
          (slitUnionValue h hG D x y))
        (attachedDiscMor h hG (D.layered a b) P (slitUnionValue h hG D x y) (insHom hr))
        (slitDiscPath (outSlitPath hr) (D.layered a b) (D.layered_slit a b hu hv))).hom ≫
      ((punctureSite h hG hr).act.map (layerCompare D a b h hG x y).hom).app P ≫
        ((punctureSite h hG hr).assoc P _ _).inv := by
  let w₀ := outPicks h hG D x y P m
  let c := w₀.over ≫ keepLastTwo (unmarked S') (unmarked U.1) (unmarked V.1) ≫ planesPairMap a b
  let π : Path (w₀.unionCarried (D.layered a b)).base (w₀.mulPick h hG a b).base :=
    (pathPrecomp coveringClass.continuous_comp (Hom.base (fourPairs h hG x y P m))
      (pairLayerPath D a b h hG x y) rfl rfl).cast
      (congrArg Hom.base (outCarried_eq h hG D x y P m a b))
      (congrArg Hom.base (outMul_eq h hG D x y P m a b))
  have hπ : ∀ t, π t = c ≫ (outRoutes hr).product t := fun t =>
    (pathPrecomp_apply coveringClass.continuous_comp _ (pairLayerPath D a b h hG x y) rfl rfl
      t).trans (outLayer_apply h hG hr D x y P m a b t)
  exact SlitPicks.routes_eq h hG w₀ (outRoutes hr) a b (D.layered a b) hu hv
    (D.layered_slit a b hu hv) (D.join_layered a b) π hπ
    (outLayer_move h hG hr D x y P m a b π hπ) (outTurn_homotopic hr)
    (fun τ hτ => outSplit_move hr h hG D x y P m hu hv hA τ hτ)
    (fun δ hδ => outAssoc_move h hG hr D x y P m a b δ hδ)

set_option maxHeartbeats 1600000 in
/-- **At the marked point the layers split as their product attached, the inner first.** -/
theorem inSplit_slit :
    ((markedLayerGlue h hG hr D x y).intoSplit
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m u
          v).hom ≫
      (pathCompare (roundLegMor h hG markedPlane glueIn u
          ((((roundCocone markedPlane h hG glueIn).cocone.leg V v).obj y).obj m) x)
        (attachedDiscMor h hG a _ x dotHom) (slitDiscPath inSlitPath a hu)).hom ≫
      ((pointSite h hG).act.obj ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)).map
        (pathCompare (roundLegMor h hG markedPlane glueIn v m y)
          (attachedDiscMor h hG b m y dotHom) (slitDiscPath inSlitPath b hv)).hom =
      (pathCompare (roundLegMor h hG markedPlane glueIn (D.glue u v) m (slitUnionValue h hG D x y))
        (attachedDiscMor h hG (D.layered a b) m (slitUnionValue h hG D x y) dotHom)
        (slitDiscPath inSlitPath (D.layered a b) (D.layered_slit a b hu hv))).hom ≫
      ((pointSite h hG).act.map ((layerCompare D a b h hG x y).hom ≫
          ((planeOperations h hG planesBraidPath).braid _ _).hom)).app m ≫
        ((pointSite h hG).assoc m _ _).inv := by
  let w₀ := inPicks h hG D x y P m
  let c := w₀.over ≫ keepLastTwo markedPlane (unmarked V.1) (unmarked U.1) ≫ planesPairMap b a
  let π : Path (w₀.unionCarried (D.layered a b)).base (w₀.mulPick h hG b a).base :=
    (pathPrecomp coveringClass.continuous_comp (Hom.base (fourPairs h hG x y P m))
      (pairCrossedPath D a b h hG x y) rfl rfl).cast
      (congrArg Hom.base (inCarried_eq h hG D x y P m a b))
      (congrArg Hom.base (inMul_eq h hG D x y P m a b))
  have hπ : ∀ t, π t = c ≫ inRoutes.product t := fun t =>
    (pathPrecomp_apply coveringClass.continuous_comp _ (pairCrossedPath D a b h hG x y) rfl rfl
      t).trans (inLayer_apply h hG D x y P m a b t)
  exact SlitPicks.routes_eq h hG w₀ inRoutes b a (D.layered a b) hv hu
    (D.layered_slit a b hu hv) (D.crossHom_join_layered a b) π hπ
    (inLayer_move h hG D x y P m a b π hπ) inTurn_homotopic
    (fun τ hτ => inSplit_move hr h hG D x y P m hu hv hA τ hτ)
    (fun δ hδ => inAssoc_move h hG D x y P m a b δ hδ)

/-- The comparison of the layers, the two values identified with labelled discs. -/
def labelCompare :
    (((surfaceReading 𝔾).map D.union planeDisks).obj ⟨D.layered a b⟩).obj
        ((unionPiece h hG D).value x y) ≅
      (((planeOperations h hG planesBraidPath).mul).obj
        ((oneIncl hA).obj ((oneEval hA).obj
          ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)))).obj
        ((oneIncl hA).obj ((oneEval hA).obj
          ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y))) :=
  layerCompare D a b h hG x y ≪≫
    ((planeOperations h hG planesBraidPath).mul.mapIso
        ((eqToIso (oneEval_comp_oneIncl hA)).app _).symm).app _ ≪≫
      ((planeOperations h hG planesBraidPath).mul.obj _).mapIso
        ((eqToIso (oneEval_comp_oneIncl hA)).app _).symm

/-- The comparison of the layers, in the category of the plane. -/
def slitProductIso :
    (oneEval hA).obj ((((surfaceReading 𝔾).map D.union planeDisks).obj ⟨D.layered a b⟩).obj
        ((unionPiece h hG D).value x y)) ≅
      ((punctureAttachments h hG hr hA).mul.obj
        ((oneEval hA).obj ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x))).obj
          ((oneEval hA).obj ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)) :=
  (oneEval hA).mapIso (labelCompare h hG D x y a b hA)

omit hr in
variable {X : MarkedPointSurface.{w + 1}}
  {g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X}
  {att : markedPair X MarkedPointSurface.plane ⟶ markedOne X} in
theorem cell_legAttach (Γ : Path (besideArrow X (slitHom.{w + 1} 0) ≫ g) att)
    {W : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (c : W.1 ⟶ Surface.plane false)
    {f : W.1 ⟶ puncturedPlane} (hc : c ≫ slitHom 0 = f) (z : (surfaceReading 𝔾).obj W)
    (Q : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩)
    {T : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩}
    (k : ((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) att).obj
      ((pairPairing h hG X MarkedPointSurface.plane).value.obj
        (Q, (((surfaceReading 𝔾).map W planeDisks).obj ⟨c⟩).obj z)) ⟶ T) :
    (((roundCocone X h hG g).cocone.cell (D' := planeDisks) c (slitHom 0) f hc).hom.app z).app Q ≫
        ((legAttachIso h hG Γ).hom.app
          ((((surfaceReading 𝔾).map W planeDisks).obj ⟨c⟩).obj z)).app Q ≫ k =
      (pathCompare (roundLegMor h hG X g f Q z) (attachedDiscMor h hG c Q z att)
        (slitDiscPath Γ c hc)).hom ≫ k :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ k) (cell_trans_legAttachIso h hG Γ c hc Q z))

/-- The category of the plane identified with the values there. -/
abbrev planeEvalIso : oneEval hA ⋙ oneIncl hA ≅
    𝟭 ((markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc) :=
  eqToIso (oneEval_comp_oneIncl hA)

theorem labelCompare_hom :
    (labelCompare h hG D x y a b hA).hom = (layerCompare D a b h hG x y).hom ≫
      DiscOperations.mulMap₂
        ((planeEvalIso h hG hA).inv.app ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x))
        ((planeEvalIso h hG hA).inv.app ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)) :=
  rfl

/-- Discs in the slit attached at the puncture, as a comparison. -/
theorem discOut_eq {W : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (c : W.1 ⟶ Surface.plane false) {f : W.1 ⟶ puncturedPlane} (hc : c ≫ slitHom 0 = f)
    (z : (surfaceReading 𝔾).obj W)
    (Q : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩) :
    (discOutIso (punctureAttachments h hG hr hA) hc (roundAttachments h hG hr hA).disc z
        (roundAttachments h hG hr hA).out (roundAttachments h hG hr hA).outIso Q).hom =
      (pathCompare (roundLegMor h hG (unmarked S') (glueOut hr) f Q z)
          (attachedDiscMor h hG c Q z (insHom hr)) (slitDiscPath (outSlitPath hr) c hc)).hom ≫
        ((punctureSite h hG hr).act.map ((planeEvalIso h hG hA).inv.app
          ((((surfaceReading 𝔾).map W planeDisks).obj ⟨c⟩).obj z))).app Q :=
  cell_legAttach h hG (outSlitPath hr) c hc z Q _

/-- A product attached at the puncture, read in the category of the plane. -/
theorem splitOut_eq {X Y Z : (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc}
    (η : Z ≅ ((planeOperations h hG planesBraidPath).mul.obj ((oneIncl hA).obj ((oneEval hA).obj
        X))).obj
      ((oneIncl hA).obj ((oneEval hA).obj Y)))
    (Q : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩) :
    (((punctureAttachments h hG hr hA).out.mapIso ((oneEval hA).mapIso η)).app Q).hom ≫
        ((punctureAttachments h hG hr hA).assocOut Q ((oneEval hA).obj X)
          ((oneEval hA).obj Y)).symm.hom =
      ((punctureSite h hG hr).act.map ((oneIncl hA).map ((oneEval hA).map η.hom))).app Q ≫
        ((punctureSite h hG hr).assoc Q ((oneIncl hA).obj ((oneEval hA).obj X))
            ((oneIncl hA).obj ((oneEval hA).obj Y)) ≪≫
          ((punctureSite h hG hr).act.mapIso ((planeEvalIso h hG hA).app
            (((planeOperations h hG planesBraidPath).mul.obj
              ((oneIncl hA).obj ((oneEval hA).obj X))).obj
                ((oneIncl hA).obj ((oneEval hA).obj Y)))).symm).app Q).inv :=
  rfl

theorem labelCompare_braid_hom :
    (labelCompare h hG D x y a b hA).hom ≫
        ((planeOperations h hG planesBraidPath).braid _ _).hom =
      ((layerCompare D a b h hG x y).hom ≫ ((planeOperations h hG planesBraidPath).braid _ _).hom) ≫
        DiscOperations.mulMap₂
          ((planeEvalIso h hG hA).inv.app ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y))
          ((planeEvalIso h hG hA).inv.app
            ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)) :=
  ((congrArg (· ≫ _) (labelCompare_hom h hG D x y a b hA)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (DiscOperations.braid_natural _ _)))).trans
      (Category.assoc _ _ _).symm

/-- Discs in the slit attached at the marked point, as a comparison. -/
theorem discInto_eq {W : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (c : W.1 ⟶ Surface.plane false) {f : W.1 ⟶ puncturedPlane} (hc : c ≫ slitHom 0 = f)
    (z : (surfaceReading 𝔾).obj W)
    (n : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :
    (discIntoIso (punctureAttachments h hG hr hA) hc (roundAttachments h hG hr hA).disc z
        (roundAttachments h hG hr hA).into (roundAttachments h hG hr hA).intoIso n).hom =
      (pathCompare (roundLegMor h hG markedPlane glueIn f n z)
          (attachedDiscMor h hG c n z dotHom) (slitDiscPath inSlitPath c hc)).hom ≫
        ((pointSite h hG).act.map ((planeEvalIso h hG hA).inv.app
          ((((surfaceReading 𝔾).map W planeDisks).obj ⟨c⟩).obj z))).app n :=
  cell_legAttach h hG inSlitPath c hc z n _

/-- A product attached at the marked point, read in the category of the plane. -/
theorem splitInto_eq {X Y Z : (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc}
    (η : Z ≅ ((planeOperations h hG planesBraidPath).mul.obj
      ((oneIncl hA).obj ((oneEval hA).obj X))).obj ((oneIncl hA).obj ((oneEval hA).obj Y)))
    {θ : Z ⟶ ((planeOperations h hG planesBraidPath).mul.obj
      ((oneIncl hA).obj ((oneEval hA).obj Y))).obj ((oneIncl hA).obj ((oneEval hA).obj X))}
    (hθ : θ = η.hom ≫ ((planeOperations h hG planesBraidPath).braid _ _).hom)
    (n : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :
    (((punctureAttachments h hG hr hA).into.mapIso ((oneEval hA).mapIso η ≪≫
          (punctureAttachments h hG hr hA).braid ((oneEval hA).obj X)
            ((oneEval hA).obj Y))).app n).hom ≫
        ((punctureAttachments h hG hr hA).assocIn n ((oneEval hA).obj Y)
          ((oneEval hA).obj X)).symm.hom =
      ((pointSite h hG).act.map ((oneIncl hA).map ((oneEval hA).map θ))).app n ≫
        ((pointSite h hG).assoc n ((oneIncl hA).obj ((oneEval hA).obj Y))
            ((oneIncl hA).obj ((oneEval hA).obj X)) ≪≫
          ((pointSite h hG).act.mapIso ((planeEvalIso h hG hA).app
            (((planeOperations h hG planesBraidPath).mul.obj
              ((oneIncl hA).obj ((oneEval hA).obj Y))).obj
                ((oneIncl hA).obj ((oneEval hA).obj X)))).symm).app n).inv :=
  hθ ▸ (congrArg (fun t => (((punctureAttachments h hG hr hA).into.mapIso t).app n).hom ≫ _)
    ((oneEval hA).mapIso_trans η ((planeOperations h hG planesBraidPath).braid _ _)).symm).trans
      rfl

/-- A splitting at a site, read in the category of the plane. -/
theorem split_plane (O : AttachSite (planeOperations h hG planesBraidPath))
    {Q : (markedReading 𝔾).obj O.base}
    {X Y Z : (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc}
    {K T R : (markedReading 𝔾).obj O.base} {S₀ : K ⟶ T} {cV : T ⟶ (O.act.obj Y).obj R}
    {cU : R ⟶ (O.act.obj X).obj Q} {cf : K ⟶ (O.act.obj Z).obj Q}
    {ζ : Z ⟶ ((planeOperations h hG planesBraidPath).mul.obj X).obj Y}
    {η : Z ⟶ ((planeOperations h hG planesBraidPath).mul.obj
      ((oneIncl hA).obj ((oneEval hA).obj X))).obj ((oneIncl hA).obj ((oneEval hA).obj Y))}
    (hη : η = ζ ≫ DiscOperations.mulMap₂ ((planeEvalIso h hG hA).inv.app X)
      ((planeEvalIso h hG hA).inv.app Y))
    (core : S₀ ≫ cV ≫ (O.act.obj Y).map cU = cf ≫ (O.act.map ζ).app Q ≫ (O.assoc Q X Y).inv) :
    S₀ ≫ (cV ≫ (O.act.map ((planeEvalIso h hG hA).inv.app Y)).app R) ≫
        (O.act.obj ((oneIncl hA).obj ((oneEval hA).obj Y))).map
          (cU ≫ (O.act.map ((planeEvalIso h hG hA).inv.app X)).app Q) =
      (cf ≫ (O.act.map ((planeEvalIso h hG hA).inv.app Z)).app Q) ≫
        (O.act.map ((oneIncl hA).map ((oneEval hA).map η))).app Q ≫
          (O.assoc Q ((oneIncl hA).obj ((oneEval hA).obj X))
              ((oneIncl hA).obj ((oneEval hA).obj Y)) ≪≫
            (O.act.mapIso ((planeEvalIso h hG hA).app
              (((planeOperations h hG planesBraidPath).mul.obj
                ((oneIncl hA).obj ((oneEval hA).obj X))).obj
                  ((oneIncl hA).obj ((oneEval hA).obj Y)))).symm).app Q).inv :=
  hη ▸ O.split_reindex (planeEvalIso h hG hA) ζ core

set_option maxHeartbeats 1600000 in
/-- In the slit the splitting at the puncture is that of the product. -/
theorem outSplit_product :
    ((markedLayerGlue h hG hr D x y).outSplit
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m
          (a ≫ slitHom 0) (b ≫ slitHom 0)).hom ≫
      (discOutIso (punctureAttachments h hG hr hA) (u := b) rfl (roundAttachments h hG hr hA).disc y
        (roundAttachments h hG hr hA).out (roundAttachments h hG hr hA).outIso _).hom ≫
        ((punctureAttachments h hG hr hA).out.obj _).map
          (discOutIso (punctureAttachments h hG hr hA) (u := a) rfl
            (roundAttachments h hG hr hA).disc x (roundAttachments h hG hr hA).out
            (roundAttachments h hG hr hA).outIso P).hom =
      (splitOutIso (punctureAttachments h hG hr hA) (D.layered_slit a b rfl rfl)
        (roundAttachments h hG hr hA).disc ((unionPiece h hG D).value x y)
        (slitProductIso h hG hr D x y a b hA) (roundAttachments h hG hr hA).out
        (roundAttachments h hG hr hA).outIso P).hom := by
  have core := outSplit_slit h hG hr D x y P m a b hA rfl rfl
  have key := split_plane h hG hA (punctureSite h hG hr)
    (labelCompare_hom h hG D x y a b hA) core
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) ?_ (congrArg _ ?_))
    · exact discOut_eq h hG hr hA b rfl y _
    · exact discOut_eq h hG hr hA a rfl x P
  · simp only [splitOutIso, Iso.trans_hom, slitProductIso]
    refine congrArg₂ (fun p q => p ≫ q) ?_ ?_
    · exact (discOut_eq h hG hr hA (D.layered a b) _ _ P).symm
    · exact (splitOut_eq h hG hr hA (labelCompare h hG D x y a b hA) P).symm

set_option maxHeartbeats 1600000 in
/-- In the slit the splitting at the marked point is that of the product, the inner first. -/
theorem inSplit_product :
    ((markedLayerGlue h hG hr D x y).intoSplit
        (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m
          (a ≫ slitHom 0) (b ≫ slitHom 0)).hom ≫
      (discIntoIso (punctureAttachments h hG hr hA) (u := a) rfl (roundAttachments h hG hr
          hA).disc x
        (roundAttachments h hG hr hA).into (roundAttachments h hG hr hA).intoIso _).hom ≫
        ((punctureAttachments h hG hr hA).into.obj _).map
          (discIntoIso (punctureAttachments h hG hr hA) (u := b) rfl
            (roundAttachments h hG hr hA).disc y (roundAttachments h hG hr hA).into
            (roundAttachments h hG hr hA).intoIso m).hom =
      (splitIntoIso (punctureAttachments h hG hr hA) (D.layered_slit a b rfl rfl)
        (roundAttachments h hG hr hA).disc ((unionPiece h hG D).value x y)
        (slitProductIso h hG hr D x y a b hA) (roundAttachments h hG hr hA).into
        (roundAttachments h hG hr hA).intoIso m).hom := by
  have core := inSplit_slit h hG hr D x y P m a b hA rfl rfl
  have key := split_plane h hG hA (pointSite h hG)
    (labelCompare_braid_hom h hG D x y a b hA) core
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) ?_ (congrArg _ ?_))
    · exact discInto_eq h hG hr hA a rfl x _
    · exact discInto_eq h hG hr hA b rfl y m
  · simp only [splitIntoIso, Iso.trans_hom, slitProductIso]
    refine congrArg₂ (fun p q => p ≫ q) ?_ ?_
    · exact (discInto_eq h hG hr hA (D.layered a b) _ _ m).symm
    · exact (splitInto_eq h hG hr hA (labelCompare h hG D x y a b hA) rfl m).symm

/-- **Two layers in the slit split as products.** -/
theorem isSlitProduct_markedLayerGlue :
    (markedLayerGlue h hG hr D x y).IsSlitProduct
      (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) P m := by
  intro a b
  refine ⟨D.layered a b, D.layered_slit a b rfl rfl, slitProductIso h hG hr D x y a b hA,
    fun Q => ?_, fun n => ?_⟩
  · exact outSplit_product h hG hr D x y Q m a b hA
  · exact inSplit_product h hG hr D x y P n a b hA

end FactorizationHomology.Bridge

end
